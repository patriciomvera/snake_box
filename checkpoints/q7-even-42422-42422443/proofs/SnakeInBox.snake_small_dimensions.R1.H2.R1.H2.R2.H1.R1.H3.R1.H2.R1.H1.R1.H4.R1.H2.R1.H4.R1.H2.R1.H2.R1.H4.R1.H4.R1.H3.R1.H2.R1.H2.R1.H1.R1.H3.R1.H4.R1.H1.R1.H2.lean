import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s35341 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1139548161054572732) (lf 8560136024794692288562) (lf 57349)) (node (lf 6936696433977169445004) (lf 1008913529384468508) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 11806492703664705601592) (lf 1008919572671742004) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 876647) (lf 107759388057668) (lf 876647) (lf 876647))) (node (node (lf 9731907717) (lf 3227913) (lf 9731907717) (lf 9731907717)) (node (lf 100617059360903) (lf 1117005970372755534) (lf 100617059360903) (lf 100617059360903)) (node (lf 14832722061) (lf 9298122896727891165262) (lf 14832722061) (lf 14832722061)) (node (lf 1117024664621465828) (lf 118756383326216) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 44531361882121) (lf 3359035) (lf 44531361882121) (lf 44531361882121)) (node (lf 92487031301390908245950482) (lf 9297933718055750565916) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14564352149) (lf 1004393986301149204) (lf 14564352149) (lf 14564352149)) (node (lf 7852679251) (lf 8560136008302017871892) (lf 7852679251) (lf 7852679251))) (node (node (lf 12416376981) (lf 3539297) (lf 12416376981) (lf 12416376981)) (node (lf 67624059232299) (lf 102266124582956) (lf 67624059232299) (lf 67624059232299)) (node (lf 104576584825608357357895706) (lf 13154902084) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 66528306077753) (lf 120958627840056) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 1204359) (lf 2056415) (lf 909828287046959160) (lf 1204359)) (node (lf 1564833) (lf 548916) (lf 1564833) (lf 1564833)) (node (lf 1614019) (lf 9150593966940080570422) (lf 1614019) (lf 1614019)) (node (lf 1089999768121016514) (lf 990902975072010314) (lf 1089999768121016514) (lf 1089999768121016514))) (node (node (lf 13624369291) (lf 3227925) (lf 13624369291) (lf 13624369291)) (node (lf 90068884478223274941366282) (lf 6862891436130552741904) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 100948774286038799349235726) (lf 9298240000213807661152) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 68727060930667) (lf 91268860657676) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1543675923) (lf 3260741) (lf 1543675923) (lf 1543675923)) (node (lf 64324987412501) (lf 1134992876326256668) (lf 64324987412501) (lf 64324987412501)) (node (lf 16443285653) (lf 1004421474092253204) (lf 16443285653) (lf 16443285653)) (node (lf 2007157) (lf 118758396592166) (lf 2007157) (lf 2007157))) (node (node (lf 972878684649324680) (lf 3309933) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 9224227823600260169882) (lf 837765192095268910) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101305051) (lf 14967046232) (lf 15101305051) (lf 15101305051)) (node (lf 9445854497302812360920) (lf 114362363281476) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 13221568645) (lf 8658034753) (lf 8117477222917199183932) (lf 13221568645)) (node (lf 4362346513) (lf 1135014320695902262) (lf 4362346513) (lf 4362346513)) (node (lf 12027736546106338197510) (lf 123158187999296) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7986815079) (lf 115455969452114) (lf 7986815079) (lf 7986815079))) (node (node (lf 11610988683) (lf 3522847) (lf 11610988683) (lf 11610988683)) (node (lf 33538124898317) (lf 1080943082922737680) (lf 33538124898317) (lf 33538124898317)) (node (lf 1712209) (lf 860290892048072712) (lf 1712209) (lf 1712209)) (node (lf 7449960495) (lf 7453313345080875483148) (lf 7449960495) (lf 7449960495))) (node (node (lf 7748434236364146507923) (lf 3490127) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730989123407855638) (lf 123155772080156) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038939215151126) (lf 1004418176765280294) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980582645) (lf 115460130095146) (lf 16980582645) (lf 16980582645))) (node (node (lf 14698111123) (lf 3375481) (lf 14698111123) (lf 14698111123)) (node (lf 68723839311917) (lf 136351119769646) (lf 68723839311917) (lf 68723839311917)) (node (lf 16980353181) (lf 1004406082942500914) (lf 16980353181) (lf 16980353181)) (node (lf 16980599003) (lf 115462277578826) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 13355786375) (lf 3187075) (lf 7748542345840383574084) (lf 13355786375)) (node (lf 1417349) (lf 15033172003) (lf 1417349) (lf 1417349)) (node (lf 12175328519691862294538) (lf 123159664394326) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 9076870068535266164902) (lf 8117197971152999383048) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 5301985295) (lf 3162419) (lf 5301985295) (lf 5301985295)) (node (lf 96218744414351) (lf 138548129792016) (lf 96218744414351) (lf 96218744414351)) (node (lf 12470512453668972421186) (lf 14966423564) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 70926084186217) (lf 107762072190996) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 3691175955) (lf 3391835) (lf 3691175955) (lf 3691175955)) (node (lf 1405189058262908980) (lf 6862972516317008347180) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 189124053827673) (lf 909820589593149482) (lf 189124053827673) (lf 189124053827673)) (node (lf 16577880279) (lf 107764085456946) (lf 16577880279) (lf 16577880279))) (node (node (lf 85837127537679366701088780) (lf 3473791) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 864795044787617948) (lf 864793387331960884) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 106389051217826615441096736) (lf 1004411581171810364) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 68726792364093) (lf 134154512400466) (lf 68726792364093) (lf 68726792364093))))) (node (node (node (node (lf 548869) (lf 1056879) (lf 9002947954557074407474) (lf 548869)) (node (lf 8117414155484147122316) (lf 1135014318951071772) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115557171361) (lf 1080987063388209204) (lf 106115557171361) (lf 106115557171361)) (node (lf 942115) (lf 1004417079401119814) (lf 942115) (lf 942115))) (node (node (lf 2885787659) (lf 3178765) (lf 2885787659) (lf 2885787659)) (node (lf 1908903) (lf 1117010368419266646) (lf 1908903) (lf 1908903)) (node (lf 14832672909) (lf 9150666037728258162766) (lf 14832672909) (lf 14832672909)) (node (lf 7315742795) (lf 134149546344456) (lf 7315742795) (lf 7315742795))) (node (node (lf 10035389081661512728584) (lf 3522875) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 133602945163411) (lf 8264925057125391384604) (lf 133602945163411) (lf 133602945163411)) (node (lf 16443400389) (lf 14966489108) (lf 16443400389) (lf 16443400389)) (node (lf 8255332435) (lf 8560199058696801173524) (lf 8255332435) (lf 8255332435))) (node (node (lf 10805747849) (lf 3260771) (lf 10805747849) (lf 10805747849)) (node (lf 103916399648939) (lf 9298023798844391161900) (lf 103916399648939) (lf 103916399648939)) (node (lf 8191345281055680184474) (lf 14966898758) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 66527500640313) (lf 107764756545596) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 1597587) (lf 2023615) (lf 936849884811231288) (lf 1597587)) (node (lf 1564827) (lf 119859854393396) (lf 1564827) (lf 1564827)) (node (lf 1613893) (lf 8855301948771138011194) (lf 1613893) (lf 1613893)) (node (lf 7047258181) (lf 945870277333106768) (lf 7047258181) (lf 7047258181))) (node (node (lf 15944059559947) (lf 3326231) (lf 15944059559947) (lf 15944059559947)) (node (lf 96218878664843) (lf 8264843985735028801552) (lf 96218878664843) (lf 96218878664843)) (node (lf 131405666967755) (lf 122606687084582) (lf 131405666967755) (lf 131405666967755)) (node (lf 68727060930605) (lf 103363488743436) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 5570224147) (lf 3211591) (lf 5570224147) (lf 5570224147)) (node (lf 64325524299797) (lf 8264979100320919928860) (lf 64325524299797) (lf 64325524299797)) (node (lf 1098997070428668052) (lf 81371108990996) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 68727597867109) (lf 134151559610406) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1946378259) (lf 3408241) (lf 1946378259) (lf 1946378259)) (node (lf 35738222026781) (lf 7084369475098456277038) (lf 35738222026781) (lf 35738222026781)) (node (lf 1810651) (lf 15570108479) (lf 1810651) (lf 1810651)) (node (lf 9445854497302006923448) (lf 127556503011396) (lf 9445854497302006923448) (lf 9445854497302006923448)))) (node (node (node (lf 1220741) (lf 17249050873) (lf 936852083834486844) (lf 1220741)) (node (lf 10805813393) (lf 981891933633462330) (lf 10805813393) (lf 10805813393)) (node (lf 118211393151111) (lf 8855446067257749012544) (lf 118211393151111) (lf 118211393151111)) (node (lf 7986798631) (lf 118754504335448) (lf 7986798631) (lf 7986798631))) (node (node (lf 95118293049477) (lf 3309863) (lf 95118293049477) (lf 95118293049477)) (node (lf 1351139265865949196) (lf 7896026197850478526480) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 62128917192721) (lf 1004418174752014344) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175194347) (lf 7674692288364302270476) (lf 16175194347) (lf 16175194347))) (node (node (lf 1243022086335799314) (lf 3195219) (lf 1243022086335799314) (lf 1243022086335799314)) (node (lf 100617327796375) (lf 7896134290838605381660) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804116066455) (lf 1044957720237375526) (lf 135804116066455) (lf 135804116066455)) (node (lf 2023543) (lf 11409391658) (lf 2023543) (lf 2023543))) (node (node (lf 8043618171440365453450) (lf 3539321) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723570810909) (lf 9150566940944269787182) (lf 68723570810909) (lf 68723570810909)) (node (lf 778331) (lf 909824987639660594) (lf 778331) (lf 778331)) (node (lf 16846250203) (lf 13556875338) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 13355901063) (lf 3252619) (lf 9002947964452679057476) (lf 13355901063)) (node (lf 1368103) (lf 16107044931) (lf 1368103) (lf 1368103)) (node (lf 13893197963) (lf 123159932829786) (lf 13893197963) (lf 13893197963)) (node (lf 13282196226605860044900) (lf 91268592222216) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 13892722831) (lf 3326259) (lf 13892722831) (lf 13892722831)) (node (lf 1071961176664260774) (lf 8265123208911926280208) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14698602707) (lf 882782499154460684) (lf 14698602707) (lf 14698602707)) (node (lf 13577380161132323209296) (lf 115458653700116) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 5838921751) (lf 3195229) (lf 5838921751) (lf 5838921751)) (node (lf 136902151184567) (lf 819749693805723692) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101272279) (lf 1004421475568648234) (lf 15101272279) (lf 15101272279)) (node (lf 16577650871) (lf 118759201898546) (lf 16577650871) (lf 16577650871))) (node (node (lf 86322065875085) (lf 13087408144) (lf 86322065875085) (lf 86322065875085)) (node (lf 1135012671898615964) (lf 1135009369000722484) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 123709890961617) (lf 1004411581708681284) (lf 123709890961617) (lf 123709890961617)) (node (lf 114852675792889672121417788) (lf 134154915053656) (lf 114852675792889672121417788) (lf 114852675792889672121417788))))) (node (node (node (node (lf 155659) (lf 115457138689183988937637950) (lf 7674692312553558081592) (lf 155659)) (node (lf 221199) (lf 11677319203) (lf 221199) (lf 221199)) (node (lf 9445602264933595545760) (lf 105565330604086) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1990885) (lf 1004423676470984774) (lf 1990885) (lf 1990885))) (node (node (lf 5033517067) (lf 3293453) (lf 5033517067) (lf 5033517067)) (node (lf 1908921) (lf 1135026965952036954) (lf 1908921) (lf 1908921)) (node (lf 120959836651660) (lf 9298167937122211463254) (lf 120959836651660) (lf 120959836651660)) (node (lf 8255266859) (lf 8117459179931387346952) (lf 8255266859) (lf 8255266859))) (node (node (lf 114908697059465) (lf 3440961) (lf 114908697059465) (lf 114908697059465)) (node (lf 133053122240658) (lf 837755296490618908) (lf 133053122240658) (lf 133053122240658)) (node (lf 16443482329) (lf 891794096455729172) (lf 16443482329) (lf 16443482329)) (node (lf 16443662547) (lf 93469628776486) (lf 16443662547) (lf 16443662547))) (node (node (lf 14563844233) (lf 3178857) (lf 14563844233) (lf 14563844233)) (node (lf 138001394393259) (lf 131952938975276) (lf 138001394393259) (lf 138001394393259)) (node (lf 1810525) (lf 13959299135) (lf 1810525) (lf 1810525)) (node (lf 113643491687329514818043960) (lf 115461338054716) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 1409359877) (lf 9445859000902036996286) (lf 990893080339775544) (lf 1409359877)) (node (lf 1826967) (lf 878304194132918326) (lf 1826967) (lf 1826967)) (node (lf 1459221259480481796) (lf 136351925076026) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16443580645) (lf 990906273606893648) (lf 16443580645) (lf 16443580645))) (node (node (lf 9887580933094851559428) (lf 3473693) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 129204227498123) (lf 9297933711458680799248) (lf 129204227498123) (lf 129204227498123)) (node (lf 131405666967695) (lf 630578720997998600) (lf 131405666967695) (lf 131405666967695)) (node (lf 13429788193594314407980) (lf 114358605185036) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 10403094675) (lf 3162443) (lf 10403094675) (lf 10403094675)) (node (lf 11363716799950764785684) (lf 105563585773596) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 48934106587207) (lf 12819152934) (lf 48934106587207) (lf 48934106587207)) (node (lf 13724936103172250681396) (lf 8560172046994641551398) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 3959644179) (lf 3539313) (lf 3959644179) (lf 3959644179)) (node (lf 68723570860085) (lf 8043645202929371578414) (lf 68723570860085) (lf 68723570860085)) (node (lf 14832853149) (lf 884799) (lf 14832853149) (lf 14832853149)) (node (lf 8389615723) (lf 114362497499206) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 1006706695) (lf 17249018097) (lf 8560262131081817030716) (lf 1006706695)) (node (lf 1581217) (lf 1135014320964337722) (lf 1581217) (lf 1581217)) (node (lf 1035941177349128326) (lf 9298276011418640646208) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16577798375) (lf 1099000919389798492) (lf 16577798375) (lf 16577798375))) (node (node (lf 1171471) (lf 3244331) (lf 1171471) (lf 1171471)) (node (lf 12684992653) (lf 9150449830861283524624) (lf 12684992653) (lf 12684992653)) (node (lf 14027448465) (lf 1099000913752653832) (lf 14027448465) (lf 14027448465)) (node (lf 16040943823) (lf 9002893890470824935436) (lf 16040943823) (lf 16040943823))) (node (node (lf 10537312403) (lf 3342675) (lf 10537312403) (lf 10537312403)) (node (lf 9076653869361651925142) (lf 9150566931048665137180) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798002144061472918) (lf 12819185706) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8121147447) (lf 828755797172748330) (lf 8121147447) (lf 8121147447))) (node (node (lf 51129237069837) (lf 3391869) (lf 51129237069837) (lf 51129237069837)) (node (lf 139101174472891) (lf 9298276001523035996206) (lf 139101174472891) (lf 139101174472891)) (node (lf 1827035) (lf 1004406083345154104) (lf 1827035) (lf 1827035)) (node (lf 2072701) (lf 120960238452816) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1188959098322862084) (lf 3326211) (lf 8117504250012521594950) (lf 1188959098322862084)) (node (lf 10847144907794593103878) (lf 16644595832) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 120410416439435) (lf 131956428636256) (lf 120410416439435) (lf 120410416439435)) (node (lf 1621361844068098150) (lf 97865662087176) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 13892706439) (lf 3359031) (lf 13892706439) (lf 13892706439)) (node (lf 1466419) (lf 9150666003643397701648) (lf 1466419) (lf 1466419)) (node (lf 14698569875) (lf 1004417075508805644) (lf 14698569875) (lf 14698569875)) (node (lf 1153054011731804368) (lf 9932996628) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 1499287) (lf 3342685) (lf 1499287) (lf 1499287)) (node (lf 1581241) (lf 1008900880973856812) (lf 1581241) (lf 1581241)) (node (lf 2040025) (lf 12819251250) (lf 2040025) (lf 2040025)) (node (lf 66528440393785) (lf 134152364916786) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 88521223348365) (lf 85766403686428) (lf 88521223348365) (lf 88521223348365)) (node (lf 516151) (lf 1135012667535654964) (lf 516151) (lf 516151)) (node (lf 9445746397716005191888) (lf 945863680263340100) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 139105067049149) (lf 15570141288) (lf 139105067049149) (lf 139105067049149))))) (node (node (node (node (lf 1138821) (lf 2105567) (lf 8560136028093227171896) (lf 1138821)) (node (lf 86441664369572614215221262) (lf 100060054863924) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 565315) (lf 131953610063926) (lf 565315) (lf 565315)) (node (lf 1892547) (lf 936859779543466058) (lf 1892547) (lf 1892547))) (node (node (lf 13624254603) (lf 3490065) (lf 13624254603) (lf 13624254603)) (node (lf 1400875) (lf 1135039060579942512) (lf 1400875) (lf 1400875)) (node (lf 61028331806791) (lf 9150666044325327929434) (lf 61028331806791) (lf 61028331806791)) (node (lf 16846250187) (lf 81373255860236) (lf 16846250187) (lf 16846250187))) (node (node (lf 936836693155233932) (lf 3547567) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 31339638579221) (lf 963856087936040988) (lf 31339638579221) (lf 31339638579221)) (node (lf 16443449493) (lf 936830092729516052) (lf 16443449493) (lf 16443449493)) (node (lf 16846315731) (lf 107763280150566) (lf 16846315731) (lf 16846315731))) (node (node (lf 14564139145) (lf 3178861) (lf 14564139145) (lf 14564139145)) (node (lf 7010609527555859234970) (lf 9298140892434703007788) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 68725987057693) (lf 14094426194) (lf 68725987057693) (lf 68725987057693)) (node (lf 141303956283625) (lf 12617351228) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 4630683653) (lf 8658067553) (lf 8117450201319434911804) (lf 4630683653)) (node (lf 1318945) (lf 981891933365026870) (lf 1318945) (lf 1318945)) (node (lf 1630279) (lf 9298276008120105762874) (lf 1630279) (lf 1630279)) (node (lf 2007269) (lf 1099000918584492112) (lf 2007269) (lf 2007269))) (node (node (lf 9887652997286160605188) (lf 3408159) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 1053937981860438154) (lf 864770297587728400) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 8191291231262545068174) (lf 1004396184519131144) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7584211047) (lf 127552744914956) (lf 7584211047) (lf 7584211047))) (node (node (lf 14161207443) (lf 3293515) (lf 14161207443) (lf 14161207443)) (node (lf 31339772698647) (lf 9298023790048298139676) (lf 31339772698647) (lf 31339772698647)) (node (lf 48934106488855) (lf 1004410480183771174) (lf 48934106488855) (lf 48934106488855)) (node (lf 139104933028083) (lf 107763548586026) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10537361547) (lf 3277173) (lf 10537361547) (lf 10537361547)) (node (lf 35738221977645) (lf 117659421818926) (lf 35738221977645) (lf 35738221977645)) (node (lf 15101304989) (lf 16376127604) (lf 15101304989) (lf 15101304989)) (node (lf 8255332411) (lf 127556637229126) (lf 8255332411) (lf 8255332411)))) (node (node (node (lf 4764917767) (lf 17248952513) (lf 9003002003250161090620) (lf 4764917767)) (node (lf 15101075617) (lf 13826023502) (lf 15101075617) (lf 15101075617)) (node (lf 58829979639883) (lf 131955220676686) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040911015) (lf 134155384815724) (lf 16040911015) (lf 16040911015))) (node (node (lf 5301739535) (lf 3359023) (lf 5301739535) (lf 5301739535)) (node (lf 61026049810471) (lf 119856431841296) (lf 61026049810471) (lf 61026049810471)) (node (lf 16174948497) (lf 860280996711710732) (lf 16174948497) (lf 16174948497)) (node (lf 16040714415) (lf 93468420816916) (lf 16040714415) (lf 16040714415))) (node (node (lf 1286293) (lf 3178841) (lf 1286293) (lf 1286293)) (node (lf 35737953558581) (lf 9150666010240467468316) (lf 35737953558581) (lf 35737953558581)) (node (lf 1549304248956297302) (lf 882810541734133802) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 16712130803) (lf 7674755355251759988778) (lf 16712130803) (lf 16712130803))) (node (node (lf 51129237020685) (lf 3539325) (lf 51129237020685) (lf 51129237020685)) (node (lf 106115557073053) (lf 981884780365135924) (lf 106115557073053) (lf 106115557073053)) (node (lf 53332555800657) (lf 1004421476508172344) (lf 53332555800657) (lf 53332555800657)) (node (lf 70926889492573) (lf 118761349382226) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 145136608681990) (lf 3482023) (lf 9002983999846767853648) (lf 145136608681990)) (node (lf 15503581351) (lf 963883583041880142) (lf 15503581351) (lf 15503581351)) (node (lf 14832771275) (lf 138554572243056) (lf 14832771275) (lf 14832771275)) (node (lf 16712016103) (lf 108860778528776) (lf 16712016103) (lf 16712016103))) (node (node (lf 9346855575561) (lf 3178809) (lf 9346855575561) (lf 9346855575561)) (node (lf 32439150206995) (lf 7084324429206577840156) (lf 32439150206995) (lf 32439150206995)) (node (lf 8929206034056095482002) (lf 1044940126306500620) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1153054011731804368) (lf 7674674278363839266836) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 12282159239) (lf 3440993) (lf 12282159239) (lf 12282159239)) (node (lf 1531963) (lf 100067101294636) (lf 1531963) (lf 1531963)) (node (lf 67626206978123) (lf 14966784056) (lf 67626206978123) (lf 67626206978123)) (node (lf 70926621122665) (lf 111063023042616) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 103914386137229) (lf 13087506460) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564855) (lf 15033172020) (lf 1564855) (lf 1564855)) (node (lf 9445746397715736690848) (lf 990899676537126980) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 1153060609606975708) (lf 7674674294856513683506) (lf 1153060609606975708) (lf 1153060609606975708)))))) (node (node (node (node (node (lf 90117) (lf 1153060609204125884) (lf 7748515314347014651954) (lf 90117)) (node (lf 8117288054694580748428) (lf 1080971123422527516) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 96718788228421268288241696) (lf 1080977167783411764) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 942183) (lf 122608700719172) (lf 942183) (lf 942183))) (node (node (lf 1122437) (lf 3260681) (lf 1122437) (lf 1122437)) (node (lf 1035927981531652230) (lf 1135020368882270286) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14832771269) (lf 8265123242996786741326) (lf 14832771269) (lf 14832771269)) (node (lf 1925227) (lf 120955406614536) (lf 1925227) (lf 1925227))) (node (node (lf 44532435656713) (lf 3391803) (lf 44532435656713) (lf 44532435656713)) (node (lf 92487031319405306755432466) (lf 783712100559470620) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 14832787653) (lf 9932627988) (lf 14832787653) (lf 14832787653)) (node (lf 7852679219) (lf 7453367392674450538516) (lf 7852679219) (lf 7852679219))) (node (node (lf 14563860629) (lf 3162467) (lf 14563860629) (lf 14563860629)) (node (lf 67623924949035) (lf 9297996777246626889772) (lf 67623924949035) (lf 67623924949035)) (node (lf 104576584825607806998102042) (lf 13154115652) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 66528305946681) (lf 127555697705016) (lf 66528305946681) (lf 66528305946681)))) (node (node (node (lf 1597575) (lf 2056383) (lf 7748569360841078079544) (lf 1597575)) (node (lf 1826977) (lf 1597492) (lf 1826977) (lf 1826977)) (node (lf 1630403) (lf 9150666024534118629430) (lf 1630403) (lf 1630403)) (node (lf 1876069) (lf 1044946171204460618) (lf 1876069) (lf 1876069))) (node (node (lf 13624500363) (lf 3277077) (lf 13624500363) (lf 13624500363)) (node (lf 90068884532266470469812234) (lf 7084252365015470014480) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 100949364644900102929465358) (lf 9298276029010826690656) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129722712109) (lf 93467883945996) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 1812111379) (lf 3293509) (lf 1812111379) (lf 1812111379)) (node (lf 33538930286613) (lf 7084369465202851627036) (lf 33538930286613) (lf 33538930286613)) (node (lf 1098999269854691524) (lf 990873288258060308) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 68727597867123) (lf 120957419880486) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 972878685320429704) (lf 3342701) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 1548349) (lf 864786790262145070) (lf 1548349) (lf 1548349)) (node (lf 15101305051) (lf 14765514844) (lf 15101305051) (lf 15101305051)) (node (lf 9445854497302812360888) (lf 115461874925636) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 10000375941) (lf 8657969249) (lf 8560199080687033729084) (lf 10000375941)) (node (lf 6509830161) (lf 13087752250) (lf 6509830161) (lf 6509830161)) (node (lf 12027736550504384708614) (lf 131954281152576) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7047274567) (lf 1099000918718709842) (lf 7047274567) (lf 7047274567))) (node (node (lf 9731940485) (lf 3162407) (lf 9731940485) (lf 9731940485)) (node (lf 59927477723179) (lf 1134986279256490000) (lf 59927477723179) (lf 59927477723179)) (node (lf 62128917192783) (lf 1004406080123928584) (lf 62128917192783) (lf 62128917192783)) (node (lf 7449927759) (lf 7674674273965792755724) (lf 7449927759) (lf 7449927759))) (node (node (lf 1220629) (lf 3539279) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407757334) (lf 131951865233436) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 103367511432038939215052822) (lf 1004421475300212774) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16712114405) (lf 118758665027626) (lf 16712114405) (lf 16712114405))) (node (node (lf 12550627467) (lf 3424633) (lf 12550627467) (lf 12550627467)) (node (lf 68723839311901) (lf 138550143057966) (lf 68723839311901) (lf 68723839311901)) (node (lf 16980353181) (lf 882810542271004722) (lf 16980353181) (lf 16980353181)) (node (lf 16980598971) (lf 118760812511306) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 11208351879) (lf 3195139) (lf 7969903274725300846660) (lf 11208351879)) (node (lf 1876141) (lf 15033172035) (lf 1876141) (lf 1876141)) (node (lf 99740291233317385788735498) (lf 131955757547606) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1908841) (lf 81372987424776) (lf 1908841) (lf 1908841))) (node (node (lf 9731956875) (lf 3195187) (lf 9731956875) (lf 9731956875)) (node (lf 131403384971431) (lf 8265069165716397735952) (lf 131403384971431) (lf 131403384971431)) (node (lf 12470404365078690807826) (lf 1004400582834143244) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 62129722695761) (lf 108861583835156) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5838659603) (lf 3490139) (lf 5838659603) (lf 5838659603)) (node (lf 1405189058732695606) (lf 95669054717996) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 15101272279) (lf 1004417077522071594) (lf 15101272279) (lf 15101272279)) (node (lf 16577880247) (lf 111062620389426) (lf 16577880247) (lf 16577880247))) (node (node (lf 85837127663781805736280084) (lf 3506559) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1135012671898730668) (lf 12482723892) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 106390194929471084095537184) (lf 909830485197799484) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 114852675792889672658419804) (lf 120960775323736) (lf 114852675792889672658419804) (lf 114852675792889672658419804))))) (node (node (node (node (lf 90119) (lf 1007735) (lf 7231970454783723536440) (lf 90119)) (node (lf 8117414157133615890572) (lf 11543085091) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 141300197728441) (lf 1135030259721961524) (lf 141300197728441) (lf 141300197728441)) (node (lf 106994141370981130044981282) (lf 1004418178912763974) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 5033271307) (lf 3195149) (lf 5033271307) (lf 5033271307)) (node (lf 15637880999) (lf 1135024766928781398) (lf 15637880999) (lf 15637880999)) (node (lf 120960239354052) (lf 9298239990318203011150) (lf 120960239354052) (lf 120960239354052)) (node (lf 7315742763) (lf 6936804508817045258248) (lf 7315742763) (lf 7315742763))) (node (node (lf 10035389081661512712200) (lf 3350935) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 133603213598867) (lf 9150368772665060474908) (lf 133603213598867) (lf 133603213598867)) (node (lf 14161584277) (lf 1004400583371014164) (lf 14161584277) (lf 14161584277)) (node (lf 7718199347) (lf 8117504222524730900500) (lf 7718199347) (lf 7718199347))) (node (node (lf 12416458901) (lf 3309923) (lf 12416458901) (lf 12416458901)) (node (lf 103916399648923) (lf 117659287601196) (lf 103916399648923) (lf 103916399648923)) (node (lf 9224371956933029675162) (lf 13557555274) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 113643749955258445950943320) (lf 108864268189756) (lf 113643749955258445950943320) (lf 113643749955258445950943320)))) (node (node (node (lf 873778601320824964) (lf 1958111) (lf 9002947957855609290808) (lf 873778601320824964)) (node (lf 1826971) (lf 123158389325876) (lf 1826971) (lf 1826971)) (node (lf 178127595151426) (lf 9298023806540972556346) (lf 178127595151426) (lf 178127595151426)) (node (lf 7852630117) (lf 1004418179583852624) (lf 7852630117) (lf 7852630117))) (node (node (lf 15944059559941) (lf 3375389) (lf 15944059559941) (lf 15944059559941)) (node (lf 129204361732267) (lf 9150287701274697891856) (lf 129204361732267) (lf 129204361732267)) (node (lf 114912858300559) (lf 1564767) (lf 114912858300559) (lf 114912858300559)) (node (lf 68726792429613) (lf 107761535320076) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 5570256915) (lf 3260743) (lf 5570256915) (lf 5570256915)) (node (lf 11363464596172608782356) (lf 8855274910680699322396) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 1098999269451923604) (lf 122605479493652) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 68727597867061) (lf 828753598149492774) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1946378251) (lf 3457393) (lf 1946378251) (lf 1946378251)) (node (lf 68723839311931) (lf 9150404811357684154414) (lf 68723839311931) (lf 68723839311931)) (node (lf 16980353243) (lf 15570821224) (lf 16980353243) (lf 16980353243)) (node (lf 9445854496202495295672) (lf 13154222148) (lf 9445854496202495295672) (lf 9445854496202495295672)))) (node (node (node (lf 13221666949) (lf 17249050865) (lf 9002947960054632546364) (lf 13221666949)) (node (lf 12953329821) (lf 1008913531397734458) (lf 12953329821) (lf 12953329821)) (node (lf 127007486173319) (lf 9150593972437638709312) (lf 127007486173319) (lf 127007486173319)) (node (lf 6912794663) (lf 122610042896472) (lf 6912794663) (lf 6912794663))) (node (node (lf 10537246853) (lf 3326247) (lf 10537246853) (lf 10537246853)) (node (lf 12684992683) (lf 9150404794865009737744) (lf 12684992683) (lf 12684992683)) (node (lf 1513271053890756624) (lf 990866691188293640) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 16175194343) (lf 8117414146134136815628) (lf 16175194343) (lf 16175194343))) (node (node (lf 1243022085866012676) (lf 3227987) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 135801968418983) (lf 8265069172313467502620) (lf 135801968418983) (lf 135801968418983)) (node (lf 9076798002144061571270) (lf 91266713640998) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8121147507) (lf 134151828045866) (lf 8121147507) (lf 8121147507))) (node (node (lf 1286173) (lf 3187075) (lf 1286173) (lf 1286173)) (node (lf 68723570745373) (lf 9150593962542034059310) (lf 68723570745373) (lf 68723570745373)) (node (lf 778327) (lf 1004418177570586674) (lf 778327) (lf 778327)) (node (lf 16846250171) (lf 134153975529546) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 13356032135) (lf 3285391) (lf 1044942872938086468) (lf 13356032135)) (node (lf 30239724199943) (lf 16107724912) (lf 30239724199943) (lf 30239724199943)) (node (lf 15772377291) (lf 131956025983066) (lf 15772377291) (lf 15772377291)) (node (lf 13282196226605860044900) (lf 8117315064743311228936) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 11745222795) (lf 3375413) (lf 11745222795) (lf 11745222795)) (node (lf 1071961176664260750) (lf 9298140877041540218896) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16309215443) (lf 891789698409218060) (lf 16309215443) (lf 16309215443)) (node (lf 13577380161132188991568) (lf 118757188632596) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 10256777044238822162438) (lf 3244381) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1515703) (lf 837764092583641132) (lf 1515703) (lf 1515703)) (node (lf 16711885015) (lf 1004423674591936554) (lf 16711885015) (lf 16711885015)) (node (lf 9150697582724241866934) (lf 120958225186866) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 103914386186389) (lf 981891930814890000) (lf 103914386186389) (lf 103914386186389)) (node (lf 1564735) (lf 12885426228) (lf 1564735) (lf 1564735)) (node (lf 141302345474257) (lf 909834883244310596) (lf 141302345474257) (lf 141302345474257)) (node (lf 114852675792886373586534460) (lf 127558113624156) (lf 114852675792886373586534460) (lf 114852675792886373586534460))))) (node (node (node (node (lf 286739) (lf 2105595) (lf 7748479288848530505784) (lf 286739)) (node (lf 188431) (lf 11677491246) (lf 188431) (lf 188431)) (node (lf 1153027620231151776) (lf 8855301946572114755638) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1876163) (lf 108858899685446) (lf 1876163) (lf 1876163))) (node (node (lf 9597722763) (lf 3326221) (lf 9597722763) (lf 9597722763)) (node (lf 1908873) (lf 1080987068958376032) (lf 1908873) (lf 1908873)) (node (lf 120960239304844) (lf 8855446081551400173658) (lf 120960239304844) (lf 120960239304844)) (node (lf 7181262891) (lf 8117477194329896861704) (lf 7181262891) (lf 7181262891))) (node (node (lf 88520417976457) (lf 3473729) (lf 88520417976457) (lf 88520417976457)) (node (lf 133053390676114) (lf 864776894657495068) (lf 133053390676114) (lf 133053390676114)) (node (lf 14832836757) (lf 1004411578487455764) (lf 14832836757) (lf 14832836757)) (node (lf 16443662515) (lf 97867675353126) (lf 16443662515) (lf 16443662515))) (node (node (lf 14564139157) (lf 3211625) (lf 14564139157) (lf 14564139157)) (node (lf 102816351084699) (lf 136350985551916) (lf 102816351084699) (lf 102816351084699)) (node (lf 68725987057755) (lf 13960208464) (lf 68725987057755) (lf 68725987057755)) (node (lf 113643749955258445145505848) (lf 118759872987196) (lf 113643749955258445145505848) (lf 113643749955258445145505848)))) (node (node (node (lf 4630585349) (lf 2105473) (lf 9003002001051137835064) (lf 4630585349)) (node (lf 1564815) (lf 13087719478) (lf 1564815) (lf 1564815)) (node (lf 1459221259480481796) (lf 138550948364346) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15638241477) (lf 1044949469739343952) (lf 15638241477) (lf 15638241477))) (node (node (lf 9887652990688889487364) (lf 3490077) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 102816082649227) (lf 95667175669776) (lf 102816082649227) (lf 102816082649227)) (node (lf 113813078204559) (lf 1004379691844468744) (lf 113813078204559) (lf 113813078204559)) (node (lf 13429788191944845590572) (lf 115458116829196) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 12013707411) (lf 3195211) (lf 12013707411) (lf 12013707411)) (node (lf 11363716799950966136852) (lf 8265006121918684200988) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 65426915254355) (lf 14966636582) (lf 65426915254355) (lf 65426915254355)) (node (lf 13724918087124272316468) (lf 97867943788586) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 6107127827) (lf 3178869) (lf 6107127827) (lf 6107127827)) (node (lf 33539064438813) (lf 9150449847353957941294) (lf 33539064438813) (lf 33539064438813)) (node (lf 1843421) (lf 1564780) (lf 1843421) (lf 1843421)) (node (lf 8389615707) (lf 115462009143366) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 1543577607) (lf 17249018081) (lf 9002983988851651575868) (lf 1543577607)) (node (lf 1843361) (lf 12885426211) (lf 1843361) (lf 1843361)) (node (lf 1035945575395639430) (lf 117661569302606) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638257863) (lf 127556167499880) (lf 15638257863) (lf 15638257863))) (node (node (lf 1140973579) (lf 3309867) (lf 1140973579) (lf 1140973579)) (node (lf 103365704237196) (lf 9298023783451228373008) (lf 103365704237196) (lf 103365704237196)) (node (lf 132506252353743) (lf 666609717040283660) (lf 132506252353743) (lf 132506252353743)) (node (lf 16040943791) (lf 8117504218126684389388) (lf 16040943791) (lf 16040943791))) (node (node (lf 1220755) (lf 3359063) (lf 1220755) (lf 1220755)) (node (lf 9076653869361651826838) (lf 8855446047466539712540) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798001593970114710) (lf 14966669354) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986896951) (lf 7453331375972059414570) (lf 7986896951) (lf 7986896951))) (node (node (lf 18143888187405) (lf 3416479) (lf 18143888187405) (lf 18143888187405)) (node (lf 103916399599773) (lf 837769590141796404) (lf 103916399599773) (lf 103916399599773)) (node (lf 1827031) (lf 1004411580903374904) (lf 1827031) (lf 1827031)) (node (lf 68727732084845) (lf 127557308317776) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 1188959098322862084) (lf 3350935) (lf 8117513262709334491216) (lf 1188959098322862084)) (node (lf 10847144912192639614982) (lf 16912449571) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 129206509461643) (lf 136354475212896) (lf 129206509461643) (lf 129206509461643)) (node (lf 1621361844068098148) (lf 101164197019656) (lf 1621361844068098148) (lf 1621361844068098148))) (node (node (lf 13892968591) (lf 3424567) (lf 13892968591) (lf 13892968591)) (node (lf 32439284441139) (lf 9298239956233342550032) (lf 32439284441139) (lf 32439284441139)) (node (lf 16309182611) (lf 945832893937762316) (lf 16309182611) (lf 16309182611)) (node (lf 140753663541480) (lf 134150351650836) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1761431) (lf 3318163) (lf 1761431) (lf 1761431)) (node (lf 16711688377) (lf 1135001672419278892) (lf 16711688377) (lf 16711688377)) (node (lf 16711950553) (lf 14966734898) (lf 16711950553) (lf 16711950553)) (node (lf 66528440295513) (lf 103366441533496) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 103914654638229) (lf 107212853116956) (lf 103914654638229) (lf 103914654638229)) (node (lf 516143) (lf 13825065012) (lf 516143) (lf 516143)) (node (lf 8302034753247350751392) (lf 1004418178778546244) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 141304224719037) (lf 134155988795496) (lf 141304224719037) (lf 141304224719037))))) (node (node (node (node (lf 1204357) (lf 2105535) (lf 846777892263657528) (lf 1204357)) (node (lf 1319067) (lf 107214597963828) (lf 1319067) (lf 1319067)) (node (lf 581699) (lf 136351656640566) (lf 581699) (lf 581699)) (node (lf 1990891) (lf 945866978798223434) (lf 1990891) (lf 1990891))) (node (node (lf 11476787339) (lf 3522833) (lf 11476787339) (lf 11476787339)) (node (lf 32438747504683) (lf 1135043453861691459) (lf 32438747504683) (lf 32438747504683)) (node (lf 44535523106831) (lf 9298239996915272777818) (lf 44535523106831) (lf 44535523106831)) (node (lf 16846250155) (lf 6789068428839538032652) (lf 16846250155) (lf 16846250155))) (node (node (lf 936836693155233928) (lf 3178821) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 64325255864371) (lf 981870486713958428) (lf 64325255864371) (lf 64325255864371)) (node (lf 16443482309) (lf 1004417076045676564) (lf 16443482309) (lf 16443482309)) (node (lf 16846315699) (lf 108862791794726) (lf 16846315699) (lf 16846315699))) (node (node (lf 828750302433935496) (lf 3195245) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 9224227824150620029098) (lf 9150593961442522431532) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1567320846489067610) (lf 14966997074) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 136905641238745) (lf 134153036005436) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 9463472261) (lf 8658067521) (lf 7453376421863937851452) (lf 9463472261)) (node (lf 2214830097) (lf 1008913531129298998) (lf 2214830097) (lf 2214830097)) (node (lf 47834057990151) (lf 113262583201856) (lf 47834057990151) (lf 47834057990151)) (node (lf 1876165) (lf 1004421478253002834) (lf 1876165) (lf 1876165))) (node (node (lf 9731940491) (lf 3440927) (lf 9731940491) (lf 9731940491)) (node (lf 1053944578930204810) (lf 9664102416) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 8781650092566125297806) (lf 12818907144) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7584211023) (lf 9396125708) (lf 7584211023) (lf 7584211023))) (node (node (lf 12013756563) (lf 3342667) (lf 12013756563) (lf 12013756563)) (node (lf 65424767508519) (lf 113260167282716) (lf 65424767508519) (lf 65424767508519)) (node (lf 65426781003847) (lf 1004411579695415334) (lf 65426781003847) (lf 65426781003847)) (node (lf 16712114419) (lf 108863060230186) (lf 16712114419) (lf 16712114419))) (node (node (lf 12550643867) (lf 3309941) (lf 12550643867) (lf 12550643867)) (node (lf 35738221977629) (lf 119858445107246) (lf 35738221977629) (lf 35738221977629)) (node (lf 139103322218653) (lf 16375513183) (lf 139103322218653) (lf 139103322218653)) (node (lf 8255135803) (lf 13288439878) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 4765048839) (lf 17248821441) (lf 1044938474891575356) (lf 4765048839)) (node (lf 319523) (lf 14362001443) (lf 319523) (lf 319523)) (node (lf 12175328519692063694914) (lf 136353267253326) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16577781959) (lf 76974940848136) (lf 16577781959) (lf 16577781959))) (node (node (lf 3154239499) (lf 3457327) (lf 3154239499) (lf 3154239499)) (node (lf 11142112669538808283150) (lf 123154966773776) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1080987069898670224) (lf 9395757068) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 8855513644349823500462) (lf 97866467393556) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1220741) (lf 3211609) (lf 1220741) (lf 1220741)) (node (lf 66524279136309) (lf 9298239962830412316700) (lf 66524279136309) (lf 66524279136309)) (node (lf 189122443157590) (lf 882798991828877354) (lf 189122443157590) (lf 189122443157590)) (node (lf 16712130791) (lf 936842188229836842) (lf 16712130791) (lf 16712130791))) (node (node (lf 51131384569877) (lf 3359103) (lf 51131384569877) (lf 51131384569877)) (node (lf 139101174472877) (lf 1008906378532012084) (lf 139101174472877) (lf 139101174472877)) (node (lf 70925010313305) (lf 101162318291000) (lf 70925010313305) (lf 70925010313305)) (node (lf 68727329366109) (lf 120960372670546) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 145136608681988) (lf 3383707) (lf 9003056057440805912656) (lf 145136608681988)) (node (lf 12282290311) (lf 1008919579315667022) (lf 12282290311) (lf 12282290311)) (node (lf 14027415693) (lf 138555109113976) (lf 14027415693) (lf 14027415693)) (node (lf 16175145189) (lf 111059801817096) (lf 16175145189) (lf 16175145189))) (node (node (lf 44531361898509) (lf 3211577) (lf 44531361898509) (lf 44531361898509)) (node (lf 63225878454323) (lf 94568469331996) (lf 63225878454323) (lf 63225878454323)) (node (lf 14832836819) (lf 1044912086343999500) (lf 14832836819) (lf 14832836819)) (node (lf 140753663492304) (lf 8117396136133673811988) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 14429642887) (lf 3473761) (lf 14429642887) (lf 14429642887)) (node (lf 33539064487979) (lf 8264961094718503436332) (lf 33539064487979) (lf 33539064487979)) (node (lf 51133398212635) (lf 12819333180) (lf 51133398212635) (lf 51133398212635)) (node (lf 70926621122649) (lf 114361557975096) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 121506572181645) (lf 927848736091652124) (lf 121506572181645) (lf 121506572181645)) (node (lf 1564847) (lf 16107044916) (lf 1564847) (lf 1564847)) (node (lf 843877) (lf 1004423676336767044) (lf 843877) (lf 843877)) (node (lf 1153060609606975676) (lf 8560118010396182773810) (lf 1153060609606975676) (lf 1153060609606975676)))))) (node (node (node (node (node (lf 155653) (lf 1056891) (lf 8560172053591711318066) (lf 155653)) (node (lf 8117414157133615939732) (lf 1116978477548199964) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 11806492703664705601568) (lf 1008926169741606964) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 942187) (lf 1098986074036666436) (lf 942187) (lf 942187))) (node (node (lf 1187977) (lf 3293449) (lf 1187977) (lf 1187977)) (node (lf 1515687) (lf 981902379597906006) (lf 1515687) (lf 1515687)) (node (lf 14027366541) (lf 9150593980134220103758) (lf 14027366541) (lf 14027366541)) (node (lf 7449976939) (lf 127552476479496) (lf 7449976939) (lf 7449976939))) (node (node (lf 10035389073414974177288) (lf 3440955) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 102816619585683) (lf 7084333436405832597532) (lf 102816619585683) (lf 102816619585683)) (node (lf 16443482323) (lf 12819005460) (lf 16443482323) (lf 16443482323)) (node (lf 7986896979) (lf 8560172037099036901396) (lf 7986896979) (lf 7986896979))) (node (node (lf 14563860617) (lf 3195235) (lf 14563860617) (lf 14563860617)) (node (lf 94905178124558541550665754) (lf 105564659515436) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 120410684874907) (lf 14966882372) (lf 120410684874907) (lf 120410684874907)) (node (lf 70926621024345) (lf 12348915768) (lf 70926621024345) (lf 70926621024345)))) (node (node (node (lf 1204363) (lf 2023663) (lf 7969930289725995352120) (lf 1204363)) (node (lf 1269911) (lf 113262784528436) (lf 1269911) (lf 1269911)) (node (lf 1663171) (lf 105565599039546) (lf 1663171) (lf 1663171)) (node (lf 7315726437) (lf 111057922941002) (lf 7315726437) (lf 7315726437))) (node (node (lf 7453250302387237781643) (lf 3293461) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 90068884532267569981440010) (lf 85771570872336) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 100949364644900102929432590) (lf 9298276037806919712880) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68726792478765) (lf 97865930522636) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 3422724115) (lf 3342661) (lf 3422724115) (lf 3422724115)) (node (lf 64325524332597) (lf 7084387479601361141788) (lf 64325524332597) (lf 64325524332597)) (node (lf 990910679371776148) (lf 1004423673115541524) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 66528306159669) (lf 127554489745446) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 972878685320413320) (lf 3285391) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 35738222026805) (lf 11677368366) (lf 35738222026805) (lf 35738222026805)) (node (lf 139103322218715) (lf 14764728412) (lf 139103322218715) (lf 139103322218715)) (node (lf 9445854497302812229816) (lf 118760409858116) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 1155205) (lf 8657969217) (lf 7748569363040101335100) (lf 1155205)) (node (lf 6510092321) (lf 927848738104918074) (lf 6510092321) (lf 6510092321)) (node (lf 98531217821735768159698950) (lf 136352327729216) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7047274535) (lf 990910671653404760) (lf 7047274535) (lf 7047274535))) (node (node (lf 10537279629) (lf 3211559) (lf 10537279629) (lf 10537279629)) (node (lf 59926403964941) (lf 7084369458605781860368) (lf 59926403964941) (lf 59926403964941)) (node (lf 53331750412305) (lf 1004410478170505224) (lf 53331750412305) (lf 53331750412305)) (node (lf 7449927727) (lf 8117396131735627300876) (lf 7449927727) (lf 7449927727))) (node (node (lf 29139004465171) (lf 3244369) (lf 29139004465171) (lf 29139004465171)) (node (lf 101717107957927) (lf 136349911810076) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311441748167) (lf 990883183862710310) (lf 119311441748167) (lf 119311441748167)) (node (lf 16980549861) (lf 120957688315946) (lf 16980549861) (lf 16980549861))) (node (node (lf 14698111115) (lf 3449251) (lf 14698111115) (lf 14698111115)) (node (lf 33538661785629) (lf 9150512897748741242926) (lf 33538661785629) (lf 33538661785629)) (node (lf 1826911) (lf 1004410480989077554) (lf 1826911) (lf 1826911)) (node (lf 16846315739) (lf 120959835799626) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 13355835527) (lf 3219847) (lf 8560199085085080240196) (lf 13355835527)) (node (lf 1876101) (lf 15033983072) (lf 1876101) (lf 1876101)) (node (lf 14698537163) (lf 136353804124246) (lf 14698537163) (lf 14698537163)) (node (lf 66528037642343) (lf 6936642379230459625480) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 9731956871) (lf 3227955) (lf 9731956871) (lf 9731956871)) (node (lf 131403384971407) (lf 9150512881256066826256) (lf 131403384971407) (lf 131403384971407)) (node (lf 12470512451469747699730) (lf 860288693293219852) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 13577312605488510992464) (lf 111060607123476) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 3691175943) (lf 3539291) (lf 3691175943) (lf 3691175943)) (node (lf 12953526455) (lf 7895990184446622285868) (lf 12953526455) (lf 12953526455)) (node (lf 16711885015) (lf 945860936517435434) (lf 16711885015) (lf 16711885015)) (node (lf 16577781975) (lf 114361155321906) (lf 16577781975) (lf 16577781975))) (node (node (lf 85837127663781805736280076) (lf 3539327) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1135012671898730652) (lf 1008908577555300404) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 106390194929471084095471648) (lf 1004417078730031164) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 114852675792889672658419772) (lf 127557845188696) (lf 114852675792889672658419772) (lf 114852675792889672658419772))))) (node (node (node (node (lf 155655) (lf 1007727) (lf 7305757431078695960632) (lf 155655)) (node (lf 270351) (lf 11543273516) (lf 270351) (lf 270351)) (node (lf 869299194305118368) (lf 1135039055815114804) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1892581) (lf 1004421477447696454) (lf 1892581) (lf 1892581))) (node (node (lf 5033287691) (lf 3244301) (lf 5033287691) (lf 5033287691)) (node (lf 15637733513) (lf 1008926176385433690) (lf 15637733513) (lf 15637733513)) (node (lf 114362766885004) (lf 8265123247394833252438) (lf 114362766885004) (lf 114362766885004)) (node (lf 7449960523) (lf 7453313342881852227592) (lf 7449960523) (lf 7449960523))) (node (node (lf 79724190736521) (lf 3375425) (lf 79724190736521) (lf 79724190736521)) (node (lf 102266796662930) (lf 9297942725255005323292) (lf 102266796662930) (lf 102266796662930)) (node (lf 16443400341) (lf 882786897200971796) (lf 16443400341) (lf 16443400341)) (node (lf 16577896691) (lf 8560226080294565445652) (lf 16577896691) (lf 16577896691))) (node (node (lf 14563942549) (lf 3342691) (lf 14563942549) (lf 14563942549)) (node (lf 138001394393267) (lf 119858310889516) (lf 138001394393267) (lf 138001394393267)) (node (lf 9224371956933029609626) (lf 13556768842) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 113643749955258445950943288) (lf 111063291478076) (lf 113643749955258445950943288) (lf 113643749955258445950943288)))) (node (node (node (lf 1089541) (lf 1958079) (lf 945857084065988664) (lf 1089541)) (node (lf 1237135) (lf 138546787147828) (lf 1237135) (lf 1237135)) (node (lf 178125514752004) (lf 123157785346106) (lf 178125514752004) (lf 178125514752004)) (node (lf 7315693637) (lf 972891875097378896) (lf 7315693637) (lf 7315693637))) (node (node (lf 24740957921293) (lf 3391773) (lf 24740957921293) (lf 24740957921293)) (node (lf 102815948431499) (lf 9297861653864642740240) (lf 102815948431499) (lf 102815948431499)) (node (lf 131405666967751) (lf 122610042732607) (lf 131405666967751) (lf 131405666967751)) (node (lf 13429788193594314408036) (lf 108861046964236) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 5570453523) (lf 3293511) (lf 5570453523) (lf 5570453523)) (node (lf 11363716799950966136882) (lf 9150422815860589019164) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1098999269854576788) (lf 1099000914557960212) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 13724936103172250681444) (lf 8117414160427787976742) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 3959660571) (lf 3482023) (lf 3959660571) (lf 3959660571)) (node (lf 33539064504365) (lf 102266258800686) (lf 33539064504365) (lf 33539064504365)) (node (lf 14832853149) (lf 15570108511) (lf 14832853149) (lf 14832853149)) (node (lf 2056315) (lf 134153572876356) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1613957) (lf 17249050849) (lf 8117513251714218213436) (lf 1613957)) (node (lf 15100813469) (lf 1080971125435793466) (lf 15100813469) (lf 15100813469)) (node (lf 1035945575865442498) (lf 9150666030031676768320) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 108203214782563847118569510) (lf 1099000919121363032) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 11611119757) (lf 3162411) (lf 11611119757) (lf 11611119757)) (node (lf 11611234445) (lf 105562780467216) (lf 11611234445) (lf 11611234445)) (node (lf 15101206735) (lf 74774039224328) (lf 15101206735) (lf 15101206735)) (node (lf 16175194319) (lf 8560136003903971360780) (lf 16175194319) (lf 16175194319))) (node (node (lf 10182836931262867980292) (lf 3277139) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 7010591510958326464662) (lf 8855401011470265925660) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8191327264458147414166) (lf 122606687453222) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8121147495) (lf 6936804527508742930474) (lf 8121147495) (lf 8121147495))) (node (node (lf 15944730714125) (lf 3219847) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115557187757) (lf 9298167915131978907694) (lf 106115557187757) (lf 106115557187757)) (node (lf 778319) (lf 1099000916571226162) (lf 778319) (lf 778319)) (node (lf 16846119099) (lf 115462680232016) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 7305658333200028598407) (lf 3293443) (lf 9003056050843736145988) (lf 7305658333200028598407)) (node (lf 56628540203047) (lf 16643981347) (lf 56628540203047) (lf 56628540203047)) (node (lf 14698504331) (lf 136354072559706) (lf 14698504331) (lf 14698504331)) (node (lf 1621357445551800420) (lf 93467615510536) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 13892706443) (lf 3424565) (lf 13892706443) (lf 13892706443)) (node (lf 1071961176664227982) (lf 9150593946049359642640) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14430134419) (lf 1004411577950584844) (lf 14430134419) (lf 14430134419)) (node (lf 132507192074449) (lf 120956211920916) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1237139) (lf 3277149) (lf 1237139) (lf 1237139)) (node (lf 16711622839) (lf 864785690750517292) (lf 16711622839) (lf 16711622839)) (node (lf 16711950553) (lf 93465736896554) (lf 16711950553) (lf 16711950553)) (node (lf 2039929) (lf 127555295051826) (lf 2039929) (lf 2039929))) (node (node (lf 103914386186381) (lf 1008913528579162128) (lf 103914386186381) (lf 103914386186381)) (node (lf 532543) (lf 1008911876090232884) (lf 532543) (lf 532543)) (node (lf 141302345441489) (lf 936856487451033668) (lf 141302345441489) (lf 141302345441489)) (node (lf 139105067245789) (lf 14764834908) (lf 139105067245789) (lf 139105067245789))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2105591) (lf 7969840217733447778360) (lf 77978150488493595035746308)) (node (lf 516111) (lf 13087653934) (lf 516111) (lf 516111)) (node (lf 1153027620231119008) (lf 113261912113206) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1925351) (lf 122608834936902) (lf 1925351) (lf 1925351))) (node (node (lf 10403029131) (lf 3375377) (lf 10403029131) (lf 10403029131)) (node (lf 15637880969) (lf 1117015865977405536) (lf 15637880969) (lf 15637880969)) (node (lf 1695823) (lf 9150593986731289870426) (lf 1695823) (lf 1695823)) (node (lf 16040943819) (lf 8117513223126915891208) (lf 16040943819) (lf 16040943819))) (node (node (lf 720655664502898824) (lf 3506497) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1089973376620322962) (lf 10469408796) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 16443449541) (lf 909808494965243924) (lf 16443449541) (lf 16443449541)) (node (lf 16577880275) (lf 101166210285606) (lf 16577880275) (lf 16577880275))) (node (node (lf 14563942537) (lf 3260777) (lf 14563942537) (lf 14563942537)) (node (lf 138001260109995) (lf 138550008840236) (lf 138001260109995) (lf 138001260109995)) (node (lf 53332555816989) (lf 13959422032) (lf 53332555816989) (lf 53332555816989)) (node (lf 113643749955257345633878072) (lf 120958896275516) (lf 113643749955257345633878072) (lf 113643749955257345633878072)))) (node (node (node (lf 1409392645) (lf 8658067577) (lf 1044936275868319800) (lf 1409392645)) (node (lf 1826959) (lf 927848737836482614) (lf 1826959) (lf 1826959)) (node (lf 1876165) (lf 8265069188806141919290) (lf 1876165) (lf 1876165)) (node (lf 1908965) (lf 114356457824336) (lf 1908965) (lf 1908965))) (node (node (lf 9887652997286160605194) (lf 3522845) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 837765199746654346) (lf 9150368766067990708240) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 131405532684431) (lf 666607518017028104) (lf 131405532684431) (lf 131405532684431)) (node (lf 13429788193594314358828) (lf 118756651761676) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 14161191059) (lf 3244363) (lf 14161191059) (lf 14161191059)) (node (lf 1499191) (lf 8855301932278463594524) (lf 1499191) (lf 1499191)) (node (lf 48934106587159) (lf 1004400584578973734) (lf 48934106587159) (lf 48934106587159)) (node (lf 13724936101522781798452) (lf 101166478721066) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 6107389979) (lf 3195253) (lf 6107389979) (lf 6107389979)) (node (lf 68723570860077) (lf 9298023799943902789678) (lf 68723570860077) (lf 68723570860077)) (node (lf 16980386013) (lf 884831) (lf 16980386013) (lf 16980386013)) (node (lf 8389615675) (lf 118760544075846) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 2617319431) (lf 17249018049) (lf 8560280145480326545468) (lf 2617319431)) (node (lf 12953329809) (lf 12885450816) (lf 12953329809) (lf 12953329809)) (node (lf 8486466157489704943750) (lf 119860592590926) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15638257831) (lf 127550597431391) (lf 15638257831) (lf 15638257831))) (node (node (lf 1140973575) (lf 3326251) (lf 1140973575) (lf 1140973575)) (node (lf 1433647) (lf 113259361976336) (lf 1433647) (lf 1433647)) (node (lf 16175079633) (lf 747674510333100044) (lf 16175079633) (lf 16175079633)) (node (lf 16040911055) (lf 91269397528596) (lf 16040911055) (lf 16040911055))) (node (node (lf 10537312403) (lf 3424599) (lf 10537312403) (lf 10537312403)) (node (lf 9076653868811560468630) (lf 9150593952646429409308) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1777753) (lf 1004403883382341674) (lf 1777753) (lf 1777753)) (node (lf 7986798647) (lf 7453367404769078444074) (lf 7986798647) (lf 7986798647))) (node (node (lf 51129505521685) (lf 3441021) (lf 51129505521685) (lf 51129505521685)) (node (lf 139100906021037) (lf 864791188308672564) (lf 139100906021037) (lf 139100906021037)) (node (lf 1827023) (lf 909828286174543928) (lf 1827023) (lf 1827023)) (node (lf 68727732019293) (lf 13959528528) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 1188959098322862084) (lf 3416479) (lf 8560262142076933308496) (lf 1188959098322862084)) (node (lf 12282355879) (lf 16912449603) (lf 12282355879) (lf 12282355879)) (node (lf 8634058124478159274122) (lf 138553498501216) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 136905372803303) (lf 103363220307976) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 7600842263877932630150) (lf 3506487) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 30240126951443) (lf 9298275985030361579536) (lf 30240126951443) (lf 30240126951443)) (node (lf 133605361377491) (lf 972854491702034444) (lf 133605361377491) (lf 133605361377491)) (node (lf 132507124957392) (lf 8560090972305744085012) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 12282159251) (lf 3375457) (lf 12282159251) (lf 12282159251)) (node (lf 16711688377) (lf 6863008545114027376684) (lf 16711688377) (lf 16711688377)) (node (lf 1794139) (lf 12348547128) (lf 1794139) (lf 1794139)) (node (lf 66528440295481) (lf 107764488110136) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 103914654638221) (lf 878301993364799516) (lf 103914654638221) (lf 103914654638221)) (node (lf 1581247) (lf 14362001460) (lf 1581247) (lf 1581247)) (node (lf 9445746397716005191840) (lf 972885278027612228) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 141304224522429) (lf 16375513196) (lf 141304224522429) (lf 141304224522429))))) (node (node (node (node (lf 1597573) (lf 2056439) (lf 9002857885863061717048) (lf 1597573)) (node (lf 1319063) (lf 107214866432052) (lf 1319063) (lf 1319063)) (node (lf 614467) (lf 138550679928886) (lf 614467) (lf 614467)) (node (lf 1925315) (lf 972888576562495562) (lf 1925315) (lf 1925315))) (node (node (lf 13624270987) (lf 3178773) (lf 13624270987) (lf 13624270987)) (node (lf 58827831877675) (lf 1135043458626453624) (lf 58827831877675) (lf 58827831877675)) (node (lf 61028197556295) (lf 9298276025712291807322) (lf 61028197556295) (lf 61028197556295)) (node (lf 15772246187) (lf 7674512144379207122956) (lf 15772246187) (lf 15772246187))) (node (node (lf 936836693155217544) (lf 3195205) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 33538661834773) (lf 1008892084880834588) (lf 33538661834773) (lf 33538661834773)) (node (lf 14832672917) (lf 945837291984273428) (lf 14832672917) (lf 14832672917)) (node (lf 16309182643) (lf 114360350015526) (lf 16309182643) (lf 16309182643))) (node (node (lf 972865490509791368) (lf 3244397) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 9224227824150620029082) (lf 9298167914032467279916) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1567305453124927516) (lf 14496235583) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 136905641107641) (lf 108864805060676) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 10000343173) (lf 8658034801) (lf 8117459208518689669180) (lf 10000343173)) (node (lf 4362346525) (lf 1080971125167358006) (lf 4362346525) (lf 4362346525)) (node (lf 12027736550504854511682) (lf 117660629778496) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1892455) (lf 990907373118521426) (lf 1892455) (lf 1892455))) (node (node (lf 95118293049483) (lf 3473695) (lf 95118293049483) (lf 95118293049483)) (node (lf 1053944579064422538) (lf 927820693310439440) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 8781650092566125265038) (lf 14966390792) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7584210991) (lf 134149814779916) (lf 7584210991) (lf 7584210991))) (node (node (lf 14161240211) (lf 3359055) (lf 14161240211) (lf 14161240211)) (node (lf 65424767508503) (lf 117658213859356) (lf 65424767508503) (lf 65424767508503)) (node (lf 47834326425623) (lf 1004413778718703654) (lf 47834326425623) (lf 47834326425623)) (node (lf 16980549875) (lf 111062083518506) (lf 16980549875) (lf 16980549875))) (node (node (lf 14698127515) (lf 3342709) (lf 14698127515) (lf 14698127515)) (node (lf 68723839311925) (lf 123156980039726) (lf 68723839311925) (lf 68723839311925)) (node (lf 2072797) (lf 16376389748) (lf 2072797) (lf 2072797)) (node (lf 16980599027) (lf 134153707094086) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 9597689991) (lf 9482761497348356702400) (lf 9003056046445689634876) (lf 9597689991)) (node (lf 352291) (lf 14362894422) (lf 352291) (lf 352291)) (node (lf 12175256455500754599946) (lf 138552290541646) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16577781927) (lf 6936606350433440595976) (lf 16577781927) (lf 16577781927))) (node (node (lf 5301723147) (lf 3506479) (lf 5301723147) (lf 5301723147)) (node (lf 11142328850567594852366) (lf 131951059927056) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1728595) (lf 12818939916) (lf 1728595) (lf 1728595)) (node (lf 1974385) (lf 101165002326036) (lf 1974385) (lf 1974385))) (node (node (lf 10537312389) (lf 3277145) (lf 10537312389) (lf 10537312389)) (node (lf 66524816023607) (lf 9298275991627431346204) (lf 66524816023607) (lf 66524816023607)) (node (lf 1549304248956297302) (lf 1004410480452206634) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 16712130775) (lf 101167015591986) (lf 16712130775) (lf 16712130775))) (node (node (lf 51131384569869) (lf 3383707) (lf 51131384569869) (lf 51131384569869)) (node (lf 139101174472861) (lf 1080963973643681844) (lf 139101174472861) (lf 139101174472861)) (node (lf 53332555800609) (lf 1099000916973879352) (lf 53332555800609) (lf 53332555800609)) (node (lf 68727329366077) (lf 127557442535506) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 9731907719) (lf 3178761) (lf 1044953868054364248) (lf 9731907719)) (node (lf 15503646887) (lf 1080977167783411747) (lf 15503646887) (lf 15503646887)) (node (lf 14832722117) (lf 8043744299713359953998) (lf 14832722117) (lf 14832722117)) (node (lf 16712016101) (lf 114358336749576) (lf 16712016101) (lf 16712016101))) (node (node (lf 44531361898505) (lf 3309881) (lf 44531361898505) (lf 44531361898505)) (node (lf 63225878470707) (lf 8043555121041219354652) (lf 63225878470707) (lf 63225878470707)) (node (lf 14564352197) (lf 76973062479884) (lf 14564352197) (lf 14564352197)) (node (lf 1990771) (lf 828743702544842772) (lf 1990771) (lf 1990771))) (node (node (lf 14429905047) (lf 3490145) (lf 14429905047) (lf 14429905047)) (node (lf 67624059232307) (lf 9150404810258172526636) (lf 67624059232307) (lf 67624059232307)) (node (lf 50033349713947) (lf 14966816828) (lf 50033349713947) (lf 50033349713947)) (node (lf 70926621122617) (lf 115461069619256) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 121508719730837) (lf 963877533110681628) (lf 121508719730837) (lf 121508719730837)) (node (lf 1581121) (lf 16643981364) (lf 1581121) (lf 1581121)) (node (lf 876645) (lf 1044942878508122180) (lf 876645) (lf 876645)) (node (lf 9445872513900345000124) (lf 828760195219259442) (lf 9445872513900345000124) (lf 9445872513900345000124)))))) (node (node (node (node (node (lf 286725) (lf 1056887) (lf 8560226096787239862322) (lf 286725)) (node (lf 8117414157133615939724) (lf 1116999920441557020) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 11806492703664705568800) (lf 1080983764853276724) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 942147) (lf 1099000917779185732) (lf 942147) (lf 942147))) (node (node (lf 1138699) (lf 3326217) (lf 1138699) (lf 1138699)) (node (lf 1368201) (lf 1008923977362178134) (lf 1368201) (lf 1368201)) (node (lf 14832771213) (lf 9298167932724164952142) (lf 14832771213) (lf 14832771213)) (node (lf 8255283307) (lf 9127690248) (lf 8255283307) (lf 8255283307))) (node (node (lf 10035389081661512728588) (lf 3506491) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 133603213631667) (lf 95667980976156) (lf 133603213631667) (lf 133603213631667)) (node (lf 14832787605) (lf 9932890132) (lf 14832787605) (lf 14832787605)) (node (lf 7986896947) (lf 8560181044298291658772) (lf 7986896947) (lf 7986896947))) (node (node (lf 14564139159) (lf 3228003) (lf 14564139159) (lf 14564139159)) (node (lf 94905178124558541550600218) (lf 9150449846254446313516) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9224371956933029675210) (lf 13289119814) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 70926620893241) (lf 134152767569976) (lf 70926620893241) (lf 70926620893241)))) (node (node (node (lf 1597579) (lf 2023647) (lf 8560226100085774745656) (lf 1597579)) (node (lf 1269903) (lf 117660831105076) (lf 1269903) (lf 1269903)) (node (lf 1728707) (lf 8265006138411358617658) (lf 1728707) (lf 1728707)) (node (lf 7852597349) (lf 1099000918181838922) (lf 7852597349) (lf 7852597349))) (node (node (lf 1155085) (lf 3326229) (lf 1155085) (lf 1155085)) (node (lf 102816082665643) (lf 8043483056850111528976) (lf 102816082665643) (lf 102816082665643)) (node (lf 114912858300615) (lf 122605479125012) (lf 114912858300615) (lf 114912858300615)) (node (lf 68727060930661) (lf 101164465455116) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 5570207763) (lf 3162439) (lf 5570207763) (lf 5570207763)) (node (lf 64325255864341) (lf 102265050841116) (lf 64325255864341) (lf 64325255864341)) (node (lf 1098999269854691476) (lf 1044916484390510612) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 68727329415221) (lf 11140956198) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1269787) (lf 3375473) (lf 1269787) (lf 1269787)) (node (lf 35738222026797) (lf 1135002771930906670) (lf 35738222026797) (lf 35738222026797)) (node (lf 123709890977949) (lf 14967079004) (lf 123709890977949) (lf 123709890977949)) (node (lf 9187586568371679461560) (lf 120959433146436) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 13221601413) (lf 8657838145) (lf 8117504244514963456060) (lf 13221601413)) (node (lf 1319069) (lf 963877535123947578) (lf 1319069) (lf 1319069)) (node (lf 127008023109831) (lf 138551351017536) (lf 127008023109831) (lf 127008023109831)) (node (lf 7449927719) (lf 1004423677678944344) (lf 7449927719) (lf 7449927719))) (node (node (lf 11611021453) (lf 3227943) (lf 11611021453) (lf 11611021453)) (node (lf 59927477723149) (lf 100065222246416) (lf 59927477723149) (lf 59927477723149)) (node (lf 62127843434513) (lf 1004411577682149384) (lf 62127843434513) (lf 62127843434513)) (node (lf 7449731119) (lf 828739304498331660) (lf 7449731119) (lf 7449731119))) (node (node (lf 1243008891726479364) (lf 3162451) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 135802102669491) (lf 138548935098396) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804250415303) (lf 1004423674323501094) (lf 135804250415303) (lf 135804250415303)) (node (lf 1135043461982863588) (lf 127554758180906) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 14698373275) (lf 3506553) (lf 14698373275) (lf 14698373275)) (node (lf 68723570810925) (lf 8265123225404600696878) (lf 68723570810925) (lf 68723570810925)) (node (lf 794719) (lf 1004411580500721714) (lf 794719) (lf 794719)) (node (lf 16846315707) (lf 127556905664586) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 11208417415) (lf 3227907) (lf 8560226106682844512324) (lf 11208417415)) (node (lf 15302230148) (lf 16107044899) (lf 15302230148) (lf 15302230148)) (node (lf 15772278987) (lf 138552827412566) (lf 15772278987) (lf 15772278987)) (node (lf 66528037642341) (lf 8117233999950018412552) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 11745239183) (lf 3309875) (lf 11745239183) (lf 11745239183)) (node (lf 855780147877691534) (lf 9298086833846011674640) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12470512453668770955282) (lf 1004403881369075724) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 13577380161132323242064) (lf 114359142055956) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 5838659591) (lf 3178845) (lf 5838659591) (lf 5838659591)) (node (lf 12953526455) (lf 9150368781461153497132) (lf 12953526455) (lf 12953526455)) (node (lf 1777879) (lf 1004418177033715754) (lf 1777879) (lf 1777879)) (node (lf 16577781943) (lf 115460666966066) (lf 16577781943) (lf 16577781943))) (node (node (lf 85837127663781805736230924) (lf 878287698908119056) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1135011022429847708) (lf 1080966172666970164) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 106390194929471083827036192) (lf 1044940129527726140) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 114852675792889672658288700) (lf 14496399448) (lf 114852675792889672658288700) (lf 114852675792889672658288700))))) (node (node (node (node (lf 286727) (lf 974959) (lf 7453331383668640809016) (lf 286727)) (node (lf 221207) (lf 13087637548) (lf 221207) (lf 221207)) (node (lf 1153027620231151800) (lf 7084387493895012302902) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925349) (lf 990900776048754758) (lf 1925349) (lf 1925349))) (node (node (lf 5033385995) (lf 3260685) (lf 5033385995) (lf 5033385995)) (node (lf 1515657) (lf 1080983770423492698) (lf 1515657) (lf 1515657)) (node (lf 120960239353996) (lf 9298140915524447191126) (lf 120960239353996) (lf 120960239353996)) (node (lf 7449960491) (lf 8117414143935113560072) (lf 7449960491) (lf 7449960491))) (node (node (lf 114908697059469) (lf 3408193) (lf 114908697059469) (lf 114908697059469)) (node (lf 133053390700723) (lf 819740897712701468) (lf 133053390700723) (lf 133053390700723)) (node (lf 14832836805) (lf 1004410478975811604) (lf 14832836805) (lf 14832836805)) (node (lf 16846332147) (lf 1044916484659019796) (lf 16846332147) (lf 16846332147))) (node (node (lf 12416360585) (lf 3506535) (lf 12416360585) (lf 12416360585)) (node (lf 103916399583387) (lf 123156845821996) (lf 103916399583387) (lf 103916399583387)) (node (lf 9224371956382669815962) (lf 14966931530) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 113643749955258445950812216) (lf 114361826410556) (lf 113643749955258445950812216) (lf 113643749955258445950812216)))) (node (node (node (lf 872488965) (lf 1827007) (lf 972878681830260792) (lf 872488965)) (node (lf 1564823) (lf 138551552344116) (lf 1564823) (lf 1564823)) (node (lf 1459221259480481796) (lf 131953878499386) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7852564549) (lf 1004421478118785104) (lf 7852564549) (lf 7852564549))) (node (node (lf 80999653353768227677749252) (lf 3440925) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 129205167038635) (lf 94567664025616) (lf 129205167038635) (lf 129205167038635)) (node (lf 114912858267791) (lf 860264503768612872) (lf 114912858267791) (lf 114912858267791)) (node (lf 13429734148749317144620) (lf 111060070252556) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 10134659219) (lf 3342663) (lf 10134659219) (lf 10134659219)) (node (lf 93091568025198314593337364) (lf 9297996768450533867548) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1761367) (lf 1004396186532397094) (lf 1761367) (lf 1761367)) (node (lf 112434676557187077582389300) (lf 8560136018197622521894) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 6107144219) (lf 3506545) (lf 6107144219) (lf 6107144219)) (node (lf 33539064504349) (lf 105564793733166) (lf 33539064504349) (lf 33539064504349)) (node (lf 16980353243) (lf 15571083368) (lf 16980353243) (lf 16980353243)) (node (lf 8389615731) (lf 111063962566726) (lf 8389615731) (lf 8389615731)))) (node (node (node (lf 1105927) (lf 17249050817) (lf 8117540273311982485564) (lf 1105927)) (node (lf 1319057) (lf 1116999922454822970) (lf 1319057) (lf 1319057)) (node (lf 963883583311200390) (lf 9298239982621621616704) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16040927463) (lf 120953527591004) (lf 16040927463) (lf 16040927463))) (node (node (lf 6346382602072256233604) (lf 3195179) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 103915460059277) (lf 8265006115321614434320) (lf 103915460059277) (lf 103915460059277)) (node (lf 16174948559) (lf 122604674187272) (lf 16174948559) (lf 16174948559)) (node (lf 16175194287) (lf 8560172032700990390284) (lf 16175194287) (lf 16175194287))) (node (node (lf 1243022086335799300) (lf 3293523) (lf 1243022086335799300) (lf 1243022086335799300)) (node (lf 9076653869361651925158) (lf 8855419025868775440412) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798002144061571222) (lf 1099000915765919782) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8121147479) (lf 7453313361573549899818) (lf 8121147479) (lf 8121147479))) (node (node (lf 51129237069845) (lf 3375485) (lf 51129237069845) (lf 51129237069845)) (node (lf 106115557187741) (lf 9150666020136072118318) (lf 106115557187741) (lf 106115557187741)) (node (lf 1843423) (lf 860290895269298232) (lf 1843423) (lf 1843423)) (node (lf 9298289549712696230074) (lf 118761215164496) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 1122313) (lf 3318163) (lf 1098986069003436100) (lf 1122313)) (node (lf 10846928735012479320070) (lf 16643981379) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 15772246155) (lf 138553095848026) (lf 15772246155) (lf 15772246155)) (node (lf 1621361843598311524) (lf 6789167505832317108232) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 11745222791) (lf 3506485) (lf 11745222791) (lf 11745222791)) (node (lf 8781505959233624260750) (lf 9298167898639304491024) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16309248211) (lf 909804096918732812) (lf 16309248211) (lf 16309248211)) (node (lf 141303419314385) (lf 127553281785876) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1237127) (lf 3293533) (lf 1237127) (lf 1237127)) (node (lf 16711622839) (lf 11543150636) (lf 16711622839) (lf 16711622839)) (node (lf 1843417) (lf 1099000916034355242) (lf 1843417) (lf 1843417)) (node (lf 66528440393833) (lf 11946262578) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 121506572230797) (lf 1134986279256612880) (lf 121506572230797) (lf 121506572230797)) (node (lf 516155) (lf 1080969471201902644) (lf 516155) (lf 516155)) (node (lf 123709622460577) (lf 1004417079266902084) (lf 123709622460577) (lf 123709622460577)) (node (lf 139105067245757) (lf 134155183489116) (lf 139105067245757) (lf 139105067245757))))) (node (node (node (node (lf 1106053) (lf 2105583) (lf 8117414170323392626744) (lf 1106053)) (node (lf 778255) (lf 1008913530592428078) (lf 778255) (lf 778255)) (node (lf 1597507) (lf 123157516910646) (lf 1597507) (lf 1597507)) (node (lf 1990887) (lf 1099000917913403462) (lf 1990887) (lf 1990887))) (node (node (lf 11476770955) (lf 3457297) (lf 11476770955) (lf 11476770955)) (node (lf 127555698213000) (lf 1135030264486920288) (lf 127555698213000) (lf 127555698213000)) (node (lf 44535523139655) (lf 9298167939321234718810) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040943787) (lf 9003001974662858768392) (lf 16040943787) (lf 16040943787))) (node (node (lf 936828446616682632) (lf 3522881) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 33538930286643) (lf 927827290380206108) (lf 33538930286643) (lf 33538930286643)) (node (lf 14564237461) (lf 1004413777510744084) (lf 14564237461) (lf 14564237461)) (node (lf 16577880243) (lf 103365233573926) (lf 16577880243) (lf 16577880243))) (node (node (lf 14564139169) (lf 3309929) (lf 14564139169) (lf 14564139169)) (node (lf 138001260109979) (lf 8265123224305089069100) (lf 138001260109979) (lf 138001260109979)) (node (lf 68725718605853) (lf 14966980688) (lf 68725718605853) (lf 68725718605853)) (node (lf 136905775554793) (lf 127555966140476) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 4630618117) (lf 8658067569) (lf 1098979471933669432) (lf 4630618117)) (node (lf 8191210140627507527822) (lf 963877534855512118) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1613957) (lf 9150566947541339553850) (lf 1613957) (lf 1613957)) (node (lf 16443547845) (lf 122609506025552) (lf 16443547845) (lf 16443547845))) (node (node (lf 9887652997285959254020) (lf 3359007) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1053944579064430763) (lf 819734300642934800) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 8781650092566125297862) (lf 1004393985495842824) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1957999) (lf 120955675049996) (lf 1957999) (lf 1957999))) (node (node (lf 12013723795) (lf 3260747) (lf 12013723795) (lf 12013723795)) (node (lf 31339772796967) (lf 9150449837458353291292) (lf 31339772796967) (lf 31339772796967)) (node (lf 65426915254343) (lf 1004406082137194534) (lf 65426915254343) (lf 65426915254343)) (node (lf 13724936103172250566708) (lf 103365502009386) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 10537361555) (lf 3228021) (lf 10537361555) (lf 10537361555)) (node (lf 68723570860061) (lf 113261375242286) (lf 68723570860061) (lf 68723570860061)) (node (lf 16980386013) (lf 1826924) (lf 16980386013) (lf 16980386013)) (node (lf 8255332443) (lf 120959567364166) (lf 8255332443) (lf 8255332443)))) (node (node (node (lf 4764803079) (lf 17248952545) (lf 990895279363031100) (lf 4764803079)) (node (lf 15100813457) (lf 13087801408) (lf 15100813457) (lf 15100813457)) (node (lf 1663051) (lf 123159127523406) (lf 1663051) (lf 1663051)) (node (lf 16040911047) (lf 134153237332076) (lf 16040911047) (lf 16040911047))) (node (node (lf 3154255887) (lf 3457325) (lf 3154255887) (lf 3154255887)) (node (lf 25841409253391) (lf 117657408552976) (lf 25841409253391) (lf 25841409253391)) (node (lf 15101206673) (lf 1004393985764278284) (lf 15101206673) (lf 15101206673)) (node (lf 16040911023) (lf 8560036929110215540756) (lf 16040911023) (lf 16040911023))) (node (node (lf 10537312389) (lf 3490135) (lf 10537312389) (lf 10537312389)) (node (lf 1515577) (lf 9298167905236374257692) (lf 1515577) (lf 1515577)) (node (lf 66526963769431) (lf 860290894329774122) (lf 66526963769431) (lf 66526963769431)) (node (lf 7986667575) (lf 882798992701292586) (lf 7986667575) (lf 7986667575))) (node (node (lf 33537050976269) (lf 3506557) (lf 33537050976269) (lf 33537050976269)) (node (lf 139100906021021) (lf 12214255668) (lf 139100906021021) (lf 139100906021021)) (node (lf 1843297) (lf 1004413779926663224) (lf 1843297) (lf 1843297)) (node (lf 70926889558125) (lf 134154378182736) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 145136138895364) (lf 3449251) (lf 972891875969794128) (lf 145136138895364)) (node (lf 11745419399) (lf 16913031292) (lf 11745419399) (lf 11745419399)) (node (lf 14027415749) (lf 136355548954736) (lf 14027415749) (lf 14027415749)) (node (lf 16175145191) (lf 107761266884616) (lf 16175145191) (lf 16175145191))) (node (node (lf 1187857) (lf 3522871) (lf 1187857) (lf 1187857)) (node (lf 63225610018867) (lf 774704901304713244) (lf 63225610018867) (lf 63225610018867)) (node (lf 133605361344659) (lf 990868890211549196) (lf 133605361344659) (lf 133605361344659)) (node (lf 140753663541456) (lf 6936804515414115024916) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 14429642899) (lf 3408225) (lf 14429642899) (lf 14429642899)) (node (lf 2039993) (lf 7084369473998944649260) (lf 2039993) (lf 2039993)) (node (lf 51133398278219) (lf 12819300408) (lf 51133398278219) (lf 51133398278219)) (node (lf 66528440164409) (lf 108863999754296) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 121506840682637) (lf 878304192388087836) (lf 121506840682637) (lf 121506840682637)) (node (lf 1564859) (lf 14630469684) (lf 1564859) (lf 1564859)) (node (lf 9445746397716005126304) (lf 1004421477313478724) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 139104664395965) (lf 6936804531906789441586) (lf 139104664395965) (lf 139104664395965))))) (node (node (node (node (lf 1138823) (lf 2056431) (lf 7674728341350577111096) (lf 1138823)) (node (lf 1319055) (lf 426019) (lf 1319055) (lf 1319055)) (node (lf 680003) (lf 8265069186607118663734) (lf 680003) (lf 680003)) (node (lf 1990851) (lf 1004421477716131914) (lf 1990851) (lf 1990851))) (node (node (lf 11476885643) (lf 3195157) (lf 11476885643) (lf 11476885643)) (node (lf 90067113590792198824411146) (lf 702640710196887568) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 43435743043599) (lf 9150666047623862812768) (lf 43435743043599) (lf 43435743043599)) (node (lf 1126030764498567338) (lf 8559955859918876213260) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 1204243) (lf 3227973) (lf 1204243) (lf 1204243)) (node (lf 64325524299827) (lf 1080949679992504348) (lf 64325524299827) (lf 64325524299827)) (node (lf 16443482261) (lf 1004418175557320724) (lf 16443482261) (lf 16443482261)) (node (lf 9224480056519836713138) (lf 115459861659686) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 972878685320429716) (lf 3260781) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 9224227824150619963546) (lf 819750793317351470) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1567320846287716380) (lf 14497079384) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 141303956054201) (lf 111063828348996) (lf 141303956054201) (lf 141303956054201)))) (node (node (node (lf 1122437) (lf 8658034785) (lf 8560181066288524214332) (lf 1122437)) (node (lf 6509830173) (lf 1116999922186387510) (lf 6509830173) (lf 6509830173)) (node (lf 12027664488512300269574) (lf 119859653066816) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7449944167) (lf 1004423677276291154) (lf 7449944167) (lf 7449944167))) (node (node (lf 10537246859) (lf 3490079) (lf 10537246859) (lf 10537246859)) (node (lf 1417261) (lf 1008885487811067920) (lf 1417261) (lf 1417261)) (node (lf 8781650092016033906830) (lf 1004400582565707784) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7449960527) (lf 6936804511016068513804) (lf 7449960527) (lf 7449960527))) (node (node (lf 14161436819) (lf 3457359) (lf 14161436819) (lf 14161436819)) (node (lf 65424633258023) (lf 119857237147676) (lf 65424633258023) (lf 65424633258023)) (node (lf 103367511432038939215151174) (lf 1004417077253636134) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 139104933028069) (lf 114360618450986) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12550627475) (lf 3252619) (lf 12550627475) (lf 12550627475)) (node (lf 35738221912093) (lf 131953073193006) (lf 35738221912093) (lf 35738221912093)) (node (lf 1810589) (lf 1004403883919212594) (lf 1810589) (lf 1810589)) (node (lf 16980599019) (lf 114362765934666) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 10134560903) (lf 3162371) (lf 8560181070686570725444) (lf 10134560903)) (node (lf 417827) (lf 14631329882) (lf 417827) (lf 417827)) (node (lf 12175328513094792527882) (lf 119861129461846) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 15503777959) (lf 7231754255613330292744) (lf 15503777959) (lf 15503777959))) (node (node (lf 5301723143) (lf 3522863) (lf 5301723143) (lf 5301723143)) (node (lf 11142328850567594819598) (lf 136349106503696) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 63227757748243) (lf 9396019212) (lf 63227757748243) (lf 63227757748243)) (node (lf 62129856946281) (lf 103364025614356) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1237015) (lf 3359067) (lf 1237015) (lf 1237015)) (node (lf 66524816023605) (lf 6715398563727063498796) (lf 66524816023605) (lf 66524816023605)) (node (lf 189124053770326) (lf 1004411579963850794) (lf 189124053770326) (lf 189124053770326)) (node (lf 16712130743) (lf 103366038880306) (lf 16712130743) (lf 16712130743))) (node (node (lf 85835946946058649289785356) (lf 3408255) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 139100905906333) (lf 1135007169977434164) (lf 139100905906333) (lf 139100905906333)) (node (lf 106390194929471084095537232) (lf 1004410481660166204) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 68727329235005) (lf 14093746258) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 1122439) (lf 3211529) (lf 1099005860212736104) (lf 1122439)) (node (lf 15503515783) (lf 1080977173353726030) (lf 15503515783) (lf 15503515783)) (node (lf 13624713357) (lf 8265105228598277226574) (lf 13624713357) (lf 13624713357)) (node (lf 16712081641) (lf 115457848393736) (lf 16712081641) (lf 16712081641))) (node (node (lf 18143082815497) (lf 3326265) (lf 18143082815497) (lf 18143082815497)) (node (lf 63225878437907) (lf 8264916049926136627228) (lf 63225878437907) (lf 63225878437907)) (node (lf 16443449555) (lf 747678908379611156) (lf 16443449555) (lf 16443449555)) (node (lf 8255348851) (lf 7674692292762348781588) (lf 8255348851) (lf 8255348851))) (node (node (lf 10134659209) (lf 3514795) (lf 10134659209) (lf 10134659209)) (node (lf 33539064422427) (lf 7084387488397454164012) (lf 33539064422427) (lf 33539064422427)) (node (lf 104576584825608357357961242) (lf 13153894463) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 66528306077785) (lf 118759604551736) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 121508719730829) (lf 981891931620196380) (lf 121508719730829) (lf 121508719730829)) (node (lf 11806208975238779568160) (lf 16912449588) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 942181) (lf 107764958199876) (lf 942181) (lf 942181)) (node (lf 1153060609606779068) (lf 7674692309255023198258) (lf 1153060609606779068) (lf 1153060609606779068)))))))
set_option maxRecDepth 524288 in
private def p35341 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa1475390b10c4a1f7419287810012001428e850b0a2e1cdc75b8eb31d6a26cc4da870110c221944a3895b09ce16542b050bda17a1a2c75d494d90d6253285ec009000e000c15088d310de24e423b845f1d5d42a600480011eb7190c2204f598c763d5e0168266935319bc4c9c8651325252633786030e590a7610a80fd053a21e42428fd310f70a2478e487980663ea41448f1890eb0dec3818302853b00bc75c82891d41085e4328928842b035c07e80d901ee08540e582170c8a00040038271118a2194499803310ea0a7401680090006033c04b809910f212147ad86471eb121e600480031eaa117c3448f5690eb1914000800704e2230c4308991006600bc0188eab1d323aec31285170a4219bc75a86918efe3af2347c63b04cd191e344845e8b0700cc0178eaa853f24d44df894a842f00cc0168217053e0a76166829c853f033c04b829d9e72121479f4217806600bc01880090006085c15f8e991d563ac475182cb1d763aa428e852108ee3adc75e8eaf0fc218ac34490bc842f00bc019802d2151085606b80fd042e0854108820d005e00c4003800300020a74323864504e2230c462886110ca259c4c888cf12920a8414f85fd0c0a1a2c34786910d2619b4337883d0dce269c4d489ab10f621d443c895f13b622b44bd881103be07843a78773076e160a861c9990d65430622f90bfa156234a85ec45f21731acc856c93110ef272c4cc464790ee0a7414c80d701fa03440198007000642b432382d1216e42e44628865119e0a843458fab217712147ea50b9806609a40188007000209bc19a90b920c612147738d930a420b9c7eb8ba505220c947bd50639ec2360477082e7174a424c83183251f5942e67d484851fa542de7c490b5890a3e3a323d0ad0532191c1d182d2a1673a64858c5211d79191e01780fd01ae0a74108820d0062001c001800103be22b443a89a91d761a2c15088cd119e21844328999118a09c42fd86470d661abc857c8370dd14186019906090ef0a7406b80070006000443b8271118a219446782a1053e1a2c1bd90ad11ae0b447cc48d7805e3aea43bc0070006000430086030542233c468886510d22314472826f066e42b4019802f0062001c002887706f60c0c18f906311ae0a4476e85211f0d235e77785211fe521de43b82d11ee60a447cb487790ee3ae2164c3fb05cd0a7606b80fd042e0854108820d005e00c40038001053a42bc322827111862314430886512ce26444678949130a0b242fe86050d161a3c34886930cda19bc41e86e7134e26a44d5887b10ea21e44af89db115a25ec40881df03c21d3c3b983cb0b0742c42f385830b350b2606b82150422083401780310012001c00182a50766077c45588b110f621e448088d7070a0b243dc86250c1542be15f90aca15721bc49c42fb918a2734467429d857e035c10b82150422083401780310012001c00082fb215a191413888c3118a21844328991130a42ac1bd8383053a077c45588b110f621e44ed88d705921894305866d0cde1d2c36f86e1102142b6019802d20c3418413350ab91c6233c003800500060c0c30282a4a0c73ea41488f74a0c318d431d8fa89e07272c461487785223a9a3c3c8c3139623e23bdc8e5080b26fc46842fb81ae0844106802f0062001c0018001078a077c458887911ae0b2434590ad04de231443288cf054a0e0c17d84050002035c003826f118a21944c282bf005a0024859800101ae001c13788c310c226cc4cc88f9005e0f140188211041a077c458887911ae0b24457887711da22ac43d89db042e08542fd86470c9220443bd878706660d8c422883b0d591e1e855872c8ef71e1c3bd8332880b000406b800704de23144328985118621844cc8991005e0f140188211041a077c458887911ae0b2485784050c4a254e322866e880b000406b800704de230c4308999118a21944998949130a2324437892d215e23e401783c50062084410681df116221e446b82c9115e21dc47688ad10ea243c455887b12a60afc0e580d901ee085c10a821300123c0c830860b088218ac1998363216210144038542a0c303dc06c81cb057e3c0c01783c50062084410681df115621ec4a9821704261924325854321613c0e019802f006200b400480032152033c04c845f04ce10d478190630a024182857c02f078a00c4108820d03be22c443c88d7059222ac43d89db057e00b40048007215e42ce305862304cd42c6004800509c942be10b82150bf6191c3248811106a20f435650ad805e0f140188211041a077c458887911ae0b2434588af10ee23b44568875135222ac43d89db01ae03f4003800300020cfc19b82f705e60ccc152862b119a233c4308865133226cc46282710c8a191c85586ad0dd220f439650ab842e08543eb87d3102142a613386350c763b3a853c97b214b26b444b50a382ee05ec01550a182f205d4015509f82de05b4015441387ea104a84ec0d70211426e48089dd139d42661f68404a12f04cc18850959036205c15482eaa12704cc848c71306214026123817103453ffe31387810e593fe67ff90091ff20c7c8155009864a0c5c8044fff9ffe404418d904aa11f185c1838282a11b3e643718f96a1173dbc3718f6ca113206c40c908780c6019c11b508586d605c40d0442d883210b2841c2c705863a8a840c2450805) (ReplayFast.packedGroup 6 0x45ae123819aa2d31f0c1ce51678d16097416190cca1d3212c8744411909e10428b2c64300ae458e337916180ee457e4cb888592e622128aec24f0345456e0b88352a1af108c329845091b3435c46c470781ae0b7a19fc6490e0e0cfc305827310e626321cfc3f7073d45661fb87c3073d455e0dd8206a2ab1a7405182baa2a720d439587e685db0fec176515187ea092c206514f8c72099a89dd13b228545367518ea905863aea8a5c6290cdd452617491478dae1b4c31051458a62157a8a1c25d01120a8a219c2c50865105642d8414a28318a4218513f850a0d44141513d88ea12a4249513ba162222289cce7302023a9a89bc81d10261ea289ac8370fcd44ce0b9854ea2630fdc38787130741430620e8693218244aa217c037085d44be10d8225033944b61fb870f0e260e6a895c25d01220a8a894c2d111a123363888524886718b4345841904ba022401b82a3119a10ca491c9731245449e10d82250345449631c8746a24725cc45248d1808a099a463c925114f242c45347cf8c2a185c3e74897909e1ffa3a9c4c90486210c2e386bd07e6035c1bc897512f627744d688b711b2276c44b89ab223e0b7c08381090dce1ba414c864500aa0224017868b0c4a0a8c46988d112e626fc4368987118e0054305827302c21d4c10c8811034e1eb41cf512190b60964209511f8d7a0fcc06b82dc87bb0f7488ec84f0825446e2e388430992179288cc419085f18b421751179d560b447c450dd81124372864c62b2191238621185d50ba611520d2c85b034917e604882a0823b272c4704117823a087c08b41a58b9e09642fc41a1834208740d25115827e13e21a0c3f10681444e019842f00e6444643f891ca1e70fb4879510f806610ba184c02b21420c241a8510d921a442e4ee88d8a213171c2f281e1220f25dc882c9d31159440e128910182e6068a87fc7bf0f7a188287ec3f5082943ee10881068977175407984baa1f31f14277858aa1ef171c12290f30bca43d648a897d92fe25f2879c245080d43c602180fd005543be0b8825106ce068a876c7bb036a0e12875c3f70f9643a6364883084171c7409f83108413082410d820aa19b182c86686b2a1cf0c84872c1250299438e325805b088521fe4e6887e8f57015c03b47a78f5620543d350e190961fe286fc7db0d65437601781010165436e493891aa1a3182c866c9991396260a863c7db0e69430e37190bf8d121aba85dc68b058a1aba85bc251033d228e123819e90d7248443588a3028d42d606781e903e208da859c38f046d418e21786b320c3247c4cec9bf1339044e0fa8113019d24e63ee8734919b24e44664f5990d626e439a4f578ed205f41a8492d812a24b2498c9311273272c48d492d812624a60c4817f046d239631780390865235e38d87cd0625233e093814c91971da40be854e919308fc10c85e3116e27744ba48c5934a228a461c7970f3220c243cc1d9017121be10f821d05da20941a948698d9e0bb2432c7c10b151ad604b80ce8d63173c2fc45fd8d6a17f4358486183161bee0c082368deb1bd440b86fa90071a24359412f8f960e6a07ec131025e08da003c0fd000e235c85d80331f55160e47089cb1365085633790cd1185001e10a80d701fa036407b80d1000e160a25dc6d909750bae1fd82ea9003175436c84be8c8f20044098802800f001c85a886080130024001864690c300cc0188ee1006600b443082bf059a36046c28f391272233c43288c5125243448548f1910de3e740f481f1017a108c0358237025e00aa430c02d04ce00cc0168009000618343098fa11b02361423d8f9f0d12117c4998865118a24a486890a91e3221bc7ce81e903e202fc0358453214608da173c5d50975001e43080070c760024001847f090a3d5c15f82cd1e7e42fc7df4007806600c47708033005a21a41668d811b0a21e4134800705ce3e742118b07048e07a405e909f046d21a613386350c7241b2430c8690c7618ac019847f090a3d5c15f82d1059a431c85b8fbf10c21f7434490c290e721cc46540078012001c000864b04e2110443ac8c912e624b2434c02d20c200cc018800700020afc16882cd216e3ce443c893904d2233c468886510d22314472826f10ea0cd483145838b063d6485950bf8d12117c85f8938a16700bc01890b29eb3036407e85831eb20afc01790da90ef21dc46650db8c5600240018eb108ee120c7578eb70d12117c3ed90b8a1b3204437489db21af27744d350d59366434e4e58930924f218449350d1800e0004322827090eb001c002831f10e9433e49390cd93962642858c9cb11990a7610b8932842b0a7410a81cb01ae03f406c80f701a242c443790b59eb20afc16882cd2176189485a847f091212148638f3f1fa2218434587e12185432e34590c2a18f002400188cd126224e43238f3c9273001c001868b054121be0198009000e000c7d08f19218e0afc1668fab1e721a2c15088d310de24e423d845f1f3d43263ee86b2a18f00cc6c28d81005a00240038003019e11ec00f8027012a025c7cf8fab1e721a4c22f893312722194437892911a642a415282a11f3a0de4161865f08a63e241f08251218b05cc11b48ff90e623fa7aac68b0d123d5285ec99113662522858c29d042a035c07e80d9005e00c42c18f59057e3a647588ea1217a3a8c1658ebb1d52)) (q (ReplayFast.packedGroup 6 0x12da905c1bd0b1948262748586a40f1aec2515205835e165c3d98580a40711942c651ed847e47b2900c24702b2080a8ffc469014947f60cc90fc90131194375c1c70f9a1632372c6eb10121b928fdc23d23f3211484c51f7913224528fac0e705d547ce4239098a3e31d143fc51ef83b23bba8f6d11b23d7441c0f251e9908e42648f3d0f50bc9479606c84a2a3c726ac37451e1a34210aa4d8c9171361477e42f891aa3bb47642f351db8bca47664be89aea3af1b6417551d58ade094c8e751d38ade17d28e8c6c705bd473e2d985f4a283450437451cda14a22c28e5c94d124147261e68312a38f1ecc2bf51c5845a068a8e1c9a512ed470688d91bfa14e042220ac3f5082946f62dc85f6a377248c45e51b982a6067a8dbcf851e6a3dd42198ea6a36b092c87e51a380ba017c11b517190da22f28adc25121f9452610c8988a283226c4d8513d8c5e468a889c5071195443e05f802aa2131b3437850f781b20422874c8390b32178a873ce5b1d0e0b1473650df9d723fc41628f46a1bb1b3c17450c792122602860c13f0e3a0c4a85ec7e70c561fa23a9c3f70ea542d602190b4a10309748b85063884a44f2184c3f9061123262e388c89eb7106483149498c4e25224f2c3f922b50cfe12d833e93c70fec8a449e1847e44224efc4192225277631390bc93b700c40a54879806a21e24e9c62b218d274631590de939b0fb487b49cb806645024e2c7bf21d126fe04890c08e0f0fcc38349b98832443a2fcc6930bf126b616290dc90df0884437497f88363d6a089c03b022525ce01c90e6880f0fb420342dd87e60b72151c25d05450a9612e82a4854309741504463883a118a2f2c5c70bc910f620d843c8887106c221434387e20d0a139c25b04e509c612d827084df096c13742df87e60b7a16dc3f305b5117e20e845e8607097c181496387da4202201c3ed080510061f6840087ff0fb41ff4919807210b2215c4190855139620f84e4887f106c21f444188361102222c41b0889138620f84e089c7107c27145818b921602251c5cd094522de48c88b6922f246448b49099232242247bc91911ed237e48c88de9137246444d421992fe0862459c97f116525064bf8940921725fc4b1489992fe22620b5c90b02d5005648580149127242c44948879216221a474c90b11d121b64b9886c92df25cc4b7489192e622424a7c973129d26ae4d689aa927f26b449f48db935a236a476c9c511d925564e28954934b274c4e8496193a62582481c9d31205261e4ee898690e32774438495f93ba257a49ec9dd127924064ee890091e32774478498f934a26e24b6c9a512d925764d2895c92d726fc4b54945937e251249ac9bf126922364df888c92b727344ad48fb939a23ea460c9cb1181217e4e5885e928f272c4a3481193c220424c6c9e51021262e4ef88109313278c408498793b62042326c98f0c99182e4c4860a930b261c3054983930a182a460c9830c1522fe4c6860a917b262c3054219917e086245dc8bd043122de4608218915322ec10c4871916e08620b5c8a902d50056438801490db21b400a486790ce0052431c8630029217e42f8014915b08fc2e385e512ee274c45681ad03c627443da87e712ea27744808321070946ce23a91b1894e124a1c2c3ef07090e1e1f783868aff17242bf453f8b9614fa2a0c5cb0a81150e2e585428943173425044a58b9a129222ec41d08b9118620e846088b7107422d44e7883e139a2f1c5c70bc5177e2e385de8bc3171c2f05193848a464a8c4c3f7231121962e8886488230fd4208441584b21052899c5d3226545a61fb9168a237090c88d50f3908e43ca895c6932255445638e911491cb106447250ed87de43b2871c41b21c543e62e890f890d30fec434412f87ee04ba174c3fb05d10bbe1fd82ee897f175425f45878ba2161a23ac42508e912e62ea84b8896f175425b44bd8baa12f21a7c3f9069d0d4e1fc835286ab0fe41aa43a187ee0e821cdc3f707350e661fb839889f3109c27c44538846114a2a9c5d30aa515462e985508a9f174c2a7434d87f20d321a8c3f906a14256075909488ab108c22a445188461142226c4230899113e211844e8a97174c2a5454d8ba61532207c3f5081d10361fa840c8beb173c2fa458f8ba2163a2c5c5d10b1516262e885888b1b17442c645f38b9e17ca2f8c5cf0be117de2e785f6a333108c8cc519586de46521eec24b07b9232e2e988ca9eaf0fe47ab48b9917208628d7c039086146b64638430a357049c8be48a592e622940a551a98c2e1d1a4abc97f12ad23ce4e288f2a34f1b3c37951a5849e046a8d1c7330862468649189baa33f04948be519d84a2104a8cdd12313754666035865f08a9465e07780eb005510c620c8430a32b0fe43af817106a1464e2e388470bc546467768f9503ae3ada8c7c1ad03c5463611f898103c622d648c88b4a2ef09148bb518b849e066a8c4c7c30735461e87d81e08bcf171c2f351858d961b24310518387f205c41a6518192f2270e4e289c2a2ff205440e87f8a2fb106401c814b118e10c28bdc427084214a28bcc1b9017a08028bbc5c7108e178c87a9098a2eb109434e8620873b0fdc1ce5173843608940cd51718d16022430582a1131a235648588d4a2df088c118819aa2db45ac32ec247044a081232cc65d0cb220c2180c25f0601) (q (ReplayFast.packedGroup 6 0x1f449bdc1cb07c94de63818732a6ef1e8c0c987a0a6eb1af4373537387de1ed44c35371a6e22fac1d58be2a6e30ec41de8c24a6df2114914c24124514db648b898ca6d74dac9b68c57098e2b6a9b6c4c909862b529b5cadd18b213146385369962a2ffc1db8be2a6cf214433f86f2a51f1c6c94753658f6a1fa296cc02b232e4b629b1c2eb05da0aac13c8620a6c3087c17353578b7e2c942de9356a6bf217c9aec89d02954d6e0709292a6b305cc0ce535798560f245f05355902a209437952fb8b261ecc41c823f24de0f2497d493f8486036449f85e6a6a70944206535180aa00cc03b934fa22210b29a6c1c70f9a162a9a5c8490e821e9297ec83925f94d2607180e5005547de8fb8406a68f06b43da8384a68b0f548ac52eb84b24baa9a1c8390b2617929a0c24d0be9473e42991cea67f0f642095089902e422417652a984861314954437386e64ce299ec59903c94cee4d5881083bf08fc0ef91070bcd4ce642a90fca1e3025c8784c89991231da99bc4c3168547ae11f81af0b2a47ac2f14387847e0e1a57ecafd173216545804afd8b26166457e53358e9e1e3a999c13d027208da998c3f7037608da997c1bb073d4cb656f8c77098e316a995c7b3108e06d42c0896512be245c48489cf12c643b418d87e6a65305640ce4349a11e0d22644c4c318b52b965728c9f15e213146444ae595ca13242638c8495cb2bb42618ae4a64f06e48ffc0ed23fd4bc60b492f0a64b1324639532383e603f2960d2c108614a7e1eb929ea3e709148f952178f76485a92cc5af24b14c8656f84c518b52b2e1ac8acaa5bf090488f8845221624342034387835a1eec2ca838725be0792950c987254143ee11d8899116643ea98fc0d90476131498ed26f2637429c08352a383764a8a98cc15302b600aa45dc8bb020d4c5e01d80cea62b13a42a7531380aa09ca988c4f10a494bce36c92f2a61f1ecc3f4530da5be078a985c31311ae1c742c5530982ea0d3249fc4a3127e25ea8abc0cd07a6455a983c2f321d94c161798384a60704cc186530182fa154297fc1730aa14bf62f192fba3861f9a97cc15904094bde8cb82eca5eb109c2128588a4ff16fc1ec80cd24fd4bce07982eca21f16fc112816f02da48040ae910ea5e31d5c1a052ef88da4bb60e2858ca37346e40d181a102b6427a8dcc07f0106427c8dc802aa5cf119497352eb90b617da974c5670aa14b9e40988170b1a4b9611382e6986f1ed43d98c36a39b04248e681e2a5c70d9487e92d3902a205c96952e1a436079296fc8b3120d474e2d191d2a5bb01543229170a5b7010c06748ad8b3222b296cc2a905d54b5e1c385811216241a4c1c99313054b4613a82e90592209496852cb8b52205c40980f308ca0bb425f858704f209dc96552d5894a128c321927b08c14b4e13a82ed25a308b41a952cfa246234a966c65f00d6114a965c4e908a506c60d88384a4d30f3493452c9854e475e07991d6a58f02cc436c893124906a643688d2828b05140d452c58d4e4592961c93510cd4b0633792bf9326247295ec7cb055e0e7a948c3f725214aee01e91a300554ae632d8452a4071f0490152b7a20a079295ac171033d47a612291e8a4430ae415a869d24414a9615692a4a56718d446852b192c225da957d099255b0794955c8b312294aa606c8106a54f183c468519d90b24672140c281254b0c1401552a3854e4562932c1ad24c906de0db81b9005549961db9264a23b095488e434986920c4245dd0a511754a864d386e6a53f06ec8ac4155836e055410252838d7a035c4a1893d1136237c4d39282a53b1af406b897512f6442c85289ab2507447c9418106a537205440e87fea5331acc94bc89313454a563b08830a5271b1c25152918f8e0e74947c71710614a36125928b90b2104a944c6c705b94a1e32392858092453a941c2c50dcd4a060248266a4ff0564104527d922a25f42f352678376499a93dd0ab117949e601b80b6a4ef1f2c1cf527589d2162c40e854ea4e70f0c41d90988eab0edc3aa527181ae041a937c59924db20e42f2526b909e4672934d19d054e204c40b839f044e489291fc3c3247d499e1539225103e0e7a932c7b5070d43162e990c4a37b215c8de5263a1321fa4930c9a5121d497e0ab8151005549764a08988a4b715a4880488b816e19bc4c9888aa4b31f0492bc1bd240547768ee86e682bb032c0ae8202a4ab264c4cd525388ae128a928c2c905da1b4c15d52098f824822927c085249b093c91b924b845a066a924c2530be9491e8508352a48b0d5c0cd52438d6601dc44389a2a483166491c523f847a1664919523d90b2487291dc7cd0b1d4876128921c835306a40f15239847e1324056911b23da25ec10890a5020d150e3ab81690a851d563da81ad07de166441c823f0b8e25d44bb8901220a26941c3838503c607943f487e7217a02243458703024a1abc4cc90b1023a230415083010eaa1b144c35237810a48d61278114a46713248f4523182e20d428f2c6bb23c948be42d8259243948b63088310a457035c914d09923ee041a913c7c7037e0c2c1d05225854e0baa911c9b10dcd48860e3858ca43f441445c521d86e243f290dc8b513b148660da87bb070d485e0da8580a42b0c141a65213843e08b40ce521188ca162287dd0fb03c9483e12985f6a37b09348de520d8ca6) (ReplayFast.packedGroup 6 0x14e429b87810efe375c0c98e1e8a73206441393768a6f173c2e88c6d18e616540ac8b44802715dc20e8d9f126e42ac4a688bd0026139a24fc5d30baa19143218d39233237a224ec5cf0ba617142e885d518b631cc6368c65093e12742ee85db0af615e429c8537229152162e985d51a86466470654838c52180c3228643290200dc2e985d5086224844c7872d0fb635348cc8e14a903174c2ea8d4f2332385aa16c5d30ba250b2708c5d30baa19143218d4723323842a3ed47d1a1151fe2bb93eaa8fb1484a3b547b8e2651e60998312a8ef029c24854758c7251ce01f8266a8e30b149c7886d223151be2e785d318c2130c631543fa87e01d2a36c05b0c961102a35c7012336233a433c867126a4feaa34c2c5271d519e4989118a8cb1a244a5894d126a248423080032231518e168944ea8c31a242bb845aa8bf174c2ea93409eb33d644904ded858a37b2a2ec61b09f1516e2e885d528b3028c34e8474a8af1c4c18954558de24cdaa29c035024e107c435842e99133224639453b8a7a14ec24f849d2291514600f80ce9233231406fc9211231037606e80df10bd513e31c88d0a89b174c2e89428a897052c8cdd19b0e694a260709288a8930d4c1874c8f8b2a323aa23c11509b551168ec85e4a887156ca20c95b123950fe4468880a87b211435d8241098e50ee8f18406a873210c264911b23b34764374543780aa277aa1ac8450801478e8f18912a86749843f354318e420ccaa17c05500ed50b609a84f8a857263c4ca4e059c0a265aa14c4272229509e18c814aa683018422745bb909a16ec9a054258f9a071c1cf526390761ecc93154238d12508631693d6a37b13548de541f84a20dd487e541da3021e3a99bd3371675506e42887a8a8330dac1a954178856505695f866ca82718a4a08c7890cdd503e30284e6a81b1c243858384a81723144475409929e239aa03c8250de1434686893aaa80b0ca40eb88cea8071f042c35401820202e29ffc08b01654ff60cb8187046d4fee04593f6a7f3190c02b8440a7ef1a2422f4939865224e40eb89bb2246233a9fac68b058a450a9f9c64526254fc6321866ea7df0d141884d599ab2254285cc08b0d1242e422f53ed855a070c1cc4295833a0a540cf52af847a4aba9f5c12d0e16139a9f4c08705794f9e19b8360a7cb004418153e38d161aca9f0c3ab16d94f7e20393dd922e27229edc997279b248c2155245931e267a474c30311d222fa8d6c841080d395e1e18b829bcf0f943e886b29b9f0c846b24dc3a35a05326b2c62f233d3566453814a9aaf0fdc1fc83f517a62f541d48b0e99f315dc273487390e62492672c653275133660a192449983180c1804caf90be2272516c0390299272e9e689a10d651cbe9d78db907ee0fe418786110e5e44a466e472f9ca64ebc6d983f907ee0c3c30d83fb061a009415e89cb1a0a1bf408f8dc3273e208c40d87fb0e5e35646b28e571aad1cbe193868b0e5e1f746bd472f8012096c1fc83fb07ea2e9c5f88bdf145a09b41ae88c113661cba4e5ce531a0a0fdc1fc830d061e184430d83fb004a0af437e811f1b664ebc6e1939f1b02272c8948cc11b31272e20c800904b6339466c828f05221a2c65789cb19f1330620c800904b6208c40d87fb1cae373c6ab828f05221a2c6608de71397272c9dbc6452375395e01c83f707ea0ca43ee893917d22fc44dd83a9276d37fe16693889b87370c317862b1bfd370e1fb83f91b8618b49ca8e56a7b3072c0a353d78862418435753cd924623929d7c3f707f24e52854c68b0d660edc89549398e0224e26e1c2f11b85394e1fb83f9260537f63c087329bdb1a2c4e84d9f811615dc2304d878dc619b2698c07522be19b214ec08b08bd002669882871b3e37f46cf80090066394c6984009a7ae4f3469893af105a08cc40d8221053a0024240847f08f617dc6f684bd0de2046c9b5429da79a36aa004cd31275e362c6c38db31b3e00246c984851b01002624b8009053a42a29ebc2871a6137f665d802f19b9367e6fe93cd1b5636cc69882871b3e265c44293d71a624ebc6c34d9f9a620a149d78d811b0e190c312866f1aee1e243c08d9f0a2a36e29ebc7ab19754f5694b8802a7a70a7422f48d391a622449c74dfd9a620a1c65d8d31275e361c21493cd1bfa4f0a9e8c12702954f3e117822103454f361448d30a7971e6c34053c980664eea729c287197537f69e48dfd0c5a394a9e4c6291b0123669ba88d90e0d4f1e3c08bfca78b186c3a353c380ae4f069dd84309c0b248c2184dc387ee0fe470293951b854efe04480b2a77b1a7405182bca777249444380769307260c33753b98d1623029dbd12302994ed6349845e93b7049419093a12336276a9d0c62706424e82495c94d12554ece313877f22c94ec62e680e104314e8638193a0a75f0fe41fd93ad8cbe01ac14152aba556078a21ec64308794eae37186aea75315149d3c06108a54e96048869308c14e8e04580b6a7431dfc399539f87ee0fe409f871d06294e7646f898ca7130fdc1fd9388a737052c8cd8732a733145c0d15245845e08849225397845e08840cd53958e260c3a9c9c3a917d14e4694b80b6a71f022405b538d845e08840ce538b96262c441d58b20a713025c15a53878c86015c22153858c86452a9c1c35d17c14e063298452a6ff1c2c09684e4a6fb)))) (q (q (ReplayFast.packedGroup 6 0x35f43f08da6953704cc91692808bb70c441d045799a1211046d7882b10321bcc2bc82bf0b9e17446708db71b4e0b4416686251afa354c54d8d8f08f603342ed8d9695371a2c4018091133242c4869912b08c20dec2bb8d7311c351346cd4579903201246d785cf104e17448a785790f46369c6de8d790f02328c64e859502b22d722bcc049229e0a1494086230c1e184431d942d1b4e36f447085791b6e36146998d9b083210ac12d86450e02246c48e88c113261a8c33648e1846a20ac1768ce11b6e36146998d9b03f202fc20c86450e0235f415c91671aa5181e3c08b5c8bb71b8c2bdc5db16b515e62e785d10af22c0224fc1dd016d11066848daf1b6e1894220945b0af6181c2838a9b093e36bc2208db70af6181c4708b4928b6147c5cc8d6e986f1a843344b998c4a00dc218891d1326516c3bf84791ac61b8c3394b499b5e36dc3128037088215ec30388e10862247c4ce89251126246c8588419153615542c888190b8a209c2e8825d01120b14345851f16924fd40598f5b271e1abc46087a107de0de461b81ad076e08ec36f86e10c82078c45a898c9537141c312945b0c0a1bf454d80370862246c8588b990e021c2c28f8dcd1ade04cc9fa837906252e6631280370862247c4ce945b1ace0b149d584791c55238628388e11732144c71d4b998e02147c2898e4c9537141c6f987010a3e381a470c5070c4a516c470849f9aba127c6f9825d058a1a2c20f90d108f237ba470d45b11c21064312825d0d16144c217891b11821914321948491c3144c6b4482fa57e452a303c57b1b5e516c5cc86071aba00dc31285d30baa10c448e899325824e143228d5f233234ba346c7db0e59181e5cc857b1b5e189412e882f0c0e180c37e942d11c237cc34689910cdd23863018625006e4b02417cc5b173215ec6d7862510422064413882f0ff21e844708d2129063842470c68b058a0974312849f1bf6381c3ed8a9b219920be345825d0c4a20bca168d3b0d160b1404486250b8a00dc6aa863f0c82191470884311eb610cc48d89250fb21f541f790b11126263415093bf11be1c1a417c68b04ba1894a2d882f105608d411888270ba2175430b861b0e221c4c23a801f11c234ec6aa86450c8634926aac6251a4134ee6f9849f083e260a62dc57b1b0a36bc2bd850118b634ec3128d210dfa1464721870b086637341bc94789a7736bc32286430a325202692cd3b05d644fa690c4190d1609746534c5b8d1609743128c5b0832326c7088e3f0e02329e8dd842e98b71a2c162825d0c4a37cc24f8ca71bf52e662bd8daf0c4a516c5cc85010a32316c6ae8df3093e37ec703825d058a1a2c653c41f0fb61c048664c5ba8b6115c62d8d6f0f02064c6aa4c5b806e0b146538d2118b5331e0c88cc69a431a2c1628089006e18942e785c50ba217547ad8b4908621f643ea874b1236249448f90b1112626749fa82a1271e4efc9d586af07de165c2cc80d70dbe320c92e929298b7316c7284ca7858a00dc2808c9b1c7e1c045a44b99a8b636bc5cc877f1ad237dc7238c9b883237b4830842e98b71a2c3b686251eb62d243e886fd22492e66a2d8dbd1aa64a1415f86391b5e1db4312825d0d162e64a1687470fa21acc4cc89a1124610ac6f9849f083e1a325ccc6fd1b0a00dc5a4c68b04ba189420c84311236247c460899d0cca1aba2bdc5211b7a209c29088190a2e1e84410851d0ff2516c6d785cf0af635ac6b487db0efe328c23b85d91ac515ee290851d0a2e142c0538daf16921dfc2bd8e3a9693209c29088190a2e1e8441586f308ee08d42e782230baa04645728d968af71c0420f868b058a0974312877f0af6391c14287db1a86191486649578e021cca436c92511264efa346c68b216223049fa870b0e020de46e2947b1c0d176e64d8595194115e65ce8595173111062208d090af2147401b8d848af315e46db457d90da02da2bccd09088215e428f8dbc8af336bc31284411a12141c28e85130afa15e46c28da11b3610c43bf8701124224744c789930e5a1aa4339457d8d12363a2bccd8f10321104684851d10561bcc6d785070b22029c11a85cf044617546c294230af21b8c03794471b2d15e604586250862508c48d8925123e1b8c8698893133a366c9fd846127fe02dc864857d01b208ec8e645418c8a0154138453f8e021f748b345378c5210c222cd2550cd911060538daf044608aca3e85371a4a345c1018c5b0a5a34b46928d0f0c4e00dc218891b21a6022c05382230456080c2aa84410bb61182220ce1f0c4e00dc2188921131e246c493841d194e174c2e285d10aee15e468f8427222a342c12f87031a421dbc3bc88c10d1a11644c48957169214fc2a0805908812d262e785d30baa31fc2ca8b489c3f174c2ea86450c8634046ebd1991a253486381872d0fb634aa62dcd2d1b5e20642e7882718b634843d0877f1bae37665a2859518e5375e2e88c6c98b7189c27e8d1f0e02375c689864318b5375e2e985d5089a18f462dc0130bb71a2469545398ba2175424b8c548a6f51f46d394770a72145c40c88270f4214da29ccda728fa51dc29c850b1b5e145c2ed86270efe38ec3808daf1bae52143228c5a9baf190c62dc0130d12392a2edc5cf0ba23934721857718d2174c2e8855718bd15ee2bd87810efe37622bdce4d0f12377229ccdaf1c4e) (ReplayFast.packedGroup 6 0xf5495150d1847a49ca861c23f24dd39462d792029c9b094c92d4e4b8b62495a217c419085d17e612e85f892c7211c4b14d3d899a34f224dc143093535260078d489c8f0f8c1f481bb0741390e31489b89c7f18ec8944e3b81121a2c1504e378c5e10c2713d2510569387e23480ed097138463b493009c1b193c32888309c0f092c99f4de58b5a37926fdc751068137de31a82969be70a9ca124def812e024c1754de589d237126ebcc6915b2131462a4dc5837a162a6dbc24d0be5368612393289b1f01a42274d89844a08741014d7d8d2a11d26b7c065046d35ae13d83529ad33f3c74081011d69359e1ff910d0e0d09c632282709ac708ac1148d5da51e0c4a6aac5950bc532a62ab8ca89a9b25ac4a54d47874a0ea458e432f85e60cba6a1c2910de935061ed911c9a7f1b443104d3d8b46119497385f70436087c2c6881f05cd34ee06b84c92636446a4e6c847139934e635488370dcd34de06c84c70d76129269ac25910b617d2699c097057534be40b881f0ff134b642487a09a4b2154a0f4d17835e335a684c23f03c533e612184c52685335e11f81e4995320fc99a4a5b9302245c87946698e060c022e2c12719f101663318459001e0a1c02c453fa2fa047c09384991b3514e61b3819e8933174c2e8871109f101660a180591a2d125e3ce84418e261d1a02cc0590a2a361206ec83f23d5016668f8629001e198c22c80390862249444387ab050e32f2007c66308b2353406e8d411a3e110469c86631a6618a4218891b00b2350c24c8d470a22353c38085391a7a24944538927083629f43448b49118234bc007825f12fe34d424b8d3f090e16f42df8cd7280a34dc1c482cb07cd14e668f841b14fa516c6978b491a99126622080dd028616442958d1f088234e43318d330c5210c448f899d124a229c48d894721a603746a08d551952171424c8d3d0aee138c27386050e12118422d808f1a9a051c0ea853b0dc21f6435644998882198c69c8d330c5210c449288930932247c4ce891d132629f423d853f1a7e3534341860f0c361b8c35686690fa21db43a344998b22335c0ec8498893b15dca078d9e8933335c6a6849128b651a4697444181ba350402c8d4314fa14542878d4f1a8e189c3808441090a335c23b8d3d1a9a1a24009444181ba350402c8d430a1e351c0a18d1f044608ac3318d3f0a7234f423f8cd70406076441588190b9e1754a2a8b4081bb01646a184fd1a7218a427e8d390ba6174421391151a6a355427f8d251a9d016668f866300b234e424e85d30baa11046848cd70a1611fc6a08d3d0a62314c24b84851a7d016633184590cc634cc3148d1f1952106c53e85cf0ba617142ea8431123624944908927128e229c4c7895d1a76351c6aa8d2d1a8214c427284e314b6314c63084430e0a1edc06e8059028e45143c281af047e0864438898912ea12642f24d2d8ba6174421391150a0a34b26aac5d30ba2049c0928d41285234d269dc6631a66347c3148431124a229c48d892714fa173c2e985d11a76317c63084430b2a354e00681469a7716443318d331a3e18a42188925114e050c21485550ba617442988d41084e445469a852d024a34ec6a981db28c634da6a9c125028d34ee66b81d9028d34ce01c84589a5b34d49d08d4e893b15540a188190b9e174c111822b104e17443318d2d1a8e127469e847f19ae080c0ec8b3d16822cfc2ab85931bb22d1c3a087a09a5b347c2aa88190ba6209c331851b0f4234cc63285030a62350224ecd1f1952050c2e982230456351c24e8d4f1a5a142466b82031a8207642988b3c893b155440c88270cc61c843bf87a1093934b623f8d3d0ba617442448d470a1234b46a04d339a9e1dfc6a14d2d8a6215dc62f4d2b80621eaa670c32919c102c608080b09a4b0c848be4d1f8ba617546c491991a65345e11882230339343e1eb87fc9a170c9c9e34d01846211640a1819c94fb190c31e8a7c99c3076c3ef946a995b1d041f44c8990fe227a62dc91f133a1ab253ecd890ba61754226492f812e0ae22bcc887125d14e62bb85388a7f17442ea809908e911666d7857918b6011424d8e1f0a7e18e42448d0f0c5234ac24084871a2e346c3718267057e1164861453f893634b424d853f1b5e189c70f8c5b0af220ac40c84810912121c68b8d0f1a561bc468d841d0d121b8c64485d30baa096c53e8d01092e375a644d3cd117914fe2e985d10e021c0c68f94291a1514f6399942b0cd5126e6d78c5b0af2126c31286290912380a24dc5790a0e316c6d7882b1032173c41385d50a26147c3d084870de2126c7218e3b1c561dfc644449b8af2316c24d841f104e147c40c85130f4236bc41582350b9e174c11185d5090e1bc429e844d089e183431e806122524a04166811b26d638dc71c8de50a7e358a29ece091c2a385c70686e30efe31da24dc8270af2147c40c85130f42316c0fd85911b5e20ac670853d0a62393472584870de238bc24d86e30ef231da24dce4b195a36bc41588190b9e17442ea86f11c5e1b8c5a18c5918e231ac0d7849b11913386220882b1032173c2e985d10baa319459e8c5318be318441f81af13c21304378946e98b711046704b99924e438a5a4c25d0c4a4ee22bcc441104220642bc87f90ffe18e48948ce08af33424220857919c22d2440c82d103f248741f44b499b6e)) (q (ReplayFast.packedGroup 6 0x119425c554b936247e2a47d189291e45a2aa4c0c70919551e09f8528aa8b0a9c0dd83d3073d550e3d981af0b2e15faa62c1350e3d431e86190c724c94ca61cf932907351e563ca85672989507641f941ca76320fc2ab93b1195137ee188861f213d2426147819e91ef089411680a5213d0e161f7875106b60bcc4c688f71212083e6fd820f0709470e8e19152aa83131461d4ab9a7ba1e424c5cad307922ae2481c2f31316240c88a553f80b609caa9ec3df103e205c2e187feaa7708742fa5539875e0ec459c45a78b4e482aa5ad3dd266941e62b4819ea0eb52d4a2a5027a04e1dfc8155025a04a41e43c09074aa6f09142f3553583760f4c1ce5533890e1ffa2d2c5a50ff12eae1af835d173d2b461ac8baa958b2b2c5628ad095972b2c1af835d156d2b2e5658bfcaa6353f42a9549980b65262a97d52f077a0f0c54f552f955a0eec5615481847a5202564c74f159152061dd9480aa5b04d4291552b87622c9aa94d0fd043a0d4aa93c7112249549633d86f4aa470ebc6125521855a0292901d2031229547e147828706a530a607484b897cf2f9c5f78c29075e2cd2624c83f10823122a40c84129015476072806caa3713b42a7551997fe2fe42c98bf6aa2f0f2462855158c625322a89c633299154460128312aa1f195c2265405843a5012a61c81f102e1cf43fd430982f20c22403d4c3100d54361d283bb077a2cbaa6bc21d29ad542e538950994ca155c52e4c1b86be306a5dcc5571771541e169839d057954162ab8c3c83cf08fc0f355038e8a34baa80c62d13bd53fe1dd83bd16b94ab611e83bb255a100a5d3cb0307862e9a5f3d4ff163e0ea45f354ff87760e945954b0d87760ef458654f9905a207c415881729f153a61d083e4a9671c4c8925251812a024c11b42e5905a20ac17182e524a142ce416882b29d252cc859438b82760e2c18654fd80ca1142978c2f325e153ee04f8236a9f3196414154f798ee155c63148c98aae05a446454f586260d52a79c5250a5a1c443a354f1884e108429154ef8b52161aa76c1af043123262ca81af119153ae87e821d06a1441e2cc910724cd53a634b82b6a9cf011435a54e5903e205c3fd4dc58b5a3712a71c9411229538641287950ace530c8c254df89aa1ac2201c23d0776100aa6ec243098a179aa4dc35f2935536e30b861b0db553662e18d2ea91f070c15c48a9a91e22a2a6bc22d023553561dd8b84a96f20d411f94b6a9a713bc2328586a9a316fc10454cf8d2e24baa66c5bd0ff952de1e485990e5652dc2f154cba6e61ed41db89cf0fcd4c3688a83b7035a4c32a64c64f0d0134fe36a8d3ea98f15c43d247958ace1e52a62d4c30c412be61e48af89b8b13bc6e2542ba8564cf4726417b8a9e152c0bd8450a987109c211854aa5c7109c38e862090df0d94971827510dd201e85185508f2b13ac89947918f2a201c3c854c1837a080aa5cc72b107e52e2a5fc23f154552f62d7858ca5d305cc97454bb82e6159c98a54b98bbe52de4bc8977138626943c794b59016454aa59c09b0571486e3d981af0fce486c0f154b18b7e124aa57c83f0bcd52b626a86f4a957009401080f4a31b46342f254a986d21e8a883d1070bc5529e03084b8a94b168c2f854a38436162a8c9c5990786464aa50c5b30be1218e43f8862a3cf0ee493e4963908e479c4b1549f9086179aa4ec56f0b6a17d2928d251046d40ce3f087dd2065526e1dd9192a933192c22254978e02274aa4ac17d06a551be09d946e92c3258448754938b7e4802987c1af25c24c3aa48c4e92699523e4798dfa83cf1664861910703cd22b641c88aca7b7114407782c898134f6c8a54c0398062b042628c08958b2b141ad8ab8a91b07fc1f45447812a511aa45cd33079e1ad2a44c4ed0055521e2d787f8a90b071c1d054838e5631daa40c40327ba1e4aa0ec72b283a179aa3ec30f028149461139251059151be1c58312a8d316a42748522a8b70bcc6fd5455906a1cac3c7545185e20cb2a0cc01728a12e1e242811a96fb50645be8359170d511e0f680cea85b00cc939527d848a49f2a15c56925fd110e48d8927088549461c7809f24a1507e1c782baa8330d6c1af8b76a82707fc296540f87a20c4aa02c22d0229464e8c990f512c549f6423927d12c5500612a90fca79b191496053c7804a033a9dcd33309f102e613a911c816b02e400180b4a1af018486b53b1a302179a9d5c48702294dde07382c897074ddc1de83a517054dde5bf83b117114d8e10d822702294d1e09b8310a67f00cc492888700f54cf60308450a6571c0c0928302a65304ec1885301a82a10c2334c1250cd127064e0878ea58318a496052e78c5245f28e7c56d239d4a8e8a39362a5270ef49955081858a4202831c69520c50c2630f8308a4e718b47ad4dfd8c4e37f26b3c2411acd1a36315868c9a4318b46904d878c4a361a49cc62b127149be0179400927f131449f48d98d7a23621a4c0670691499e11f933ca21f0874887522b848248aa456c3b111594976316842a9ac704ec6b14d55847e355269dc2431a75345e2ca8d16a4b718a48d752578c8a504a920c037086148ce3168802a4070fcc9d8508981de42228f8c3d324cd05762df815ca39b16f48f851998796490289fc243246538ee1628e3a9ad7216487e417982f235aa88ec171283144561db9346a21b) (q (ReplayFast.packedGroup 6 0x1cec310561b8ca611322d7c5af25dd1d860e28760abdf00ecaf7528b87b24a2ab0cc24703394b8697087e6ac2715bcb09425584aa1032b0bc5072265095e2d982570be5585640a9132ac23498484c560dac1a12f2b04c465091552961ba840ea5cb1304b04961125ca529426096092c224b94b0a88150b424c5410e85f2ac2b17342e58c5325ca34f4b084761838200aa27ad60709ea1884235858689eb13d43b052e58b8e17349728c568ec31d840bd54ef88d653ba972d61125ca13a42e585c718c14b96b088465098258442d492e4a3ef21348fb5611ac225824b09c4c10b66573ab08c5c90b8e31a2b07c4b709722094b06c22d0aa54b962c38589103e4b9291dc1c72475582e2d59402ac13159c2e585c70ade3182b03c7c50f921882b02c6cd05cd580e42b920eac0353243408653097957fe32887610c4157f615f868eabf7011406755f990a617c2498c03719e624c421844638b9a1724048869308c557de00880aeabd30c9c6fe55df88b6577caf84cf5924210aa679c5cd0b9257a2669ccf319a6140467a55f5abe23692af9c5c90b961c042704d4d8b92172c38095f11a9a1382af8c5c90b8e166aaf7c0990055472e2e485cb0e02472c88c459b8fb6166a8e5d1cb09c157b64a38958abd7024c04c82e688b717342e4868908b510f62e685cb087957a6045845cabcf0764af18d4d0b3957960ec859cabc717242e5812709c5578622e95dfa1a6259a21fc057087d57763858300abb71e2433955a38b86568aaecc84f081d457603e915c88c31a242304075805e01d29e4c05527911a3e026868eabaf0a4c31a92812bab0a440d055b78ad656daae9c8430bc9258e26484c7180122a612289628247048c0908125115157461fc875f1061572603595c8ab9f094c2f95087a10e0a0aae6c1d928d5572e2d0856f1a69572632f8450928b2e545b7872b172515463b285508e334a3c18747158e321c5441844cb8996251448f55c78e1e1c3441854b584822104a5a8406ab8b08ec1e580ad03c9534e3e294d2ab871f0c1d055c184820f0484c55bf84820e9c84c51d181c24742adec75b0eb21882373c6bb098e1b9a1a0c241068156e61b789e4a3ef16d42f84341a3ee042217ac2f506814f7e42195b8995320fc1af93df195111c623884beab7721243fc478b907a1324adc897912f6270c4d5878b101e1ba2adcc2430992179aadbc75d0aa156d61e192ae80f713dc2c7407980f6000403c459f91ca56042cf55b38c5e25cc381919aab631134a8795af8cb620c2ad6ce0d0d0156ae94287f89c0f216c703490982023af22d3c24d0b72169c2b7815924023624484912ea37b4dc48de55a7a25e080aa44c70100254e767c0936f9f0a1f6c7c3533b90a615cc2fa500986d6402297fc241213146f662383a5186534e62e683f30d8e4e7416f4ad5a3ee041a565c171033516ee1208ab88b4f15bc05f80cb0b7246f412685cf1a6a17d42f985bb102a204c40d88530982133423d85a71596108c56a934100c252248994ad5884602fc065909f2b4e2b54032925e95972b2c69c50b5a16a2dbc5c283bd172942d685a8beb07822ffa85ac3b9078e311a69ccd39017e032c84f8da09a73184c30f874729e12b5605f90b503392b2e40a92ff103620cc06680c5017e032c03f80a726de034411380f5017234e456583a3040a054492f95a9078229da565d22915962b5269ccc4518762e1461e8c43188e30fc60885cd0d761d3c3d983f1267634e256ad22915ba2b545708aaf0d521aec911536f814e56ac1d181ed046e427c4f48a5914ae29ac06c936eab5756ac11281e9121156ae4948204ab53283c01554fd8c2e53f2ad3d3591b1e0672ad2c4c726dd37ee0b681711bf54f86229806505cd2dae5c18b6b27c22dcaad1c3df0c8d568611d83cb015a4c3a935c3db24d5567e40f88130de556762de8646ab370334104508da11a3e3aaccc81f10261bdaacbc6770cf643fa02cc0591b5d1ac6129857310a61ac2911c845244610020a7c8510df105260a78005029142d606680c52169400e0938125200556560ec81dd1dbd47be8f78eb8989f210c41c8c4e9927324c650859716a5564e63a8c4107862d02ac8c031086124e601a8938869304dc1a44c49907a3122a4ec2532939563e0198e369b8b1f146e254958ed2525229dc5cd0a7523a612f88e8a1530b0c854558d8ace50a2ac5cc7118d616545a15589a0c210aa436c03710da10c2ac3d5510f061e247f955858b2a30faac1c2250b1556064b5891e97332e6448d557f9126268c2fe557d81ce04528edc84323b61b9a4d8c9b12aad55ee5c289cd171d55e632b84ad0db555de1279575a80a0672aa9d1f9136326c4aa953b581224ed28efc12523bd45c602d9170aae7427c8c555718c5e45f2ab7c033284555b624487f8aad71b8c7435569931e559e3808734aabb0ea4aae544590865112ab2c6891e79558e84f81a2a67f4cfc4dc556180ae015478d52998d160b1404492990165557eaaf8b31170a0ecc61250839e6e0b147cc42c18582420c7a451e3908a478c8fd555faabe0efc1d48b80aabf2bec1d38b26aabb06b49574ab990822ae4203555b904a195c0bd950eaab306bc2ca8d08aaaf211420355559d721e0475e5553908a1b9aaa8cf7f1fca1e047f451dd90864772aa7c245108e179c87a91f2aa9b) (ReplayFast.packedGroup 6 0x1b0c1078a252c7e28aa361ca952c7e2a0220bc423084e294450e8a4f148e0d6c3a894550aaa153217ec61f0c261d1c4e483f110e2086445588f5120e0bf45288a1d149e0f241ad875128aa078c2aa814322f50bf617e8a2f153a0d6ca2d42fd93b20fc4b4f82d5082e1ed41db964f24ca445417982fd144a2ff441a875126ca42f44c686c3210129fe1f8926904765a7c45b815f02d229fa547c5670a992a26692816902be44841d18a8f144e291c1078a88951f108c21385690a9929fe54c8a8f0846109c917921d14fe2a1a54cc423084e2a2c53f921c951f108c213923d243a5aec40a8553144e22b45234a7f902a154a106ca0f247a27a405681cb004e0074067823b0b225a7c1068ebb0d522a0c06c84c7020e42944bd911b245e2a5a106c0ad039610942138a7f15320f2c8f68a8f2476083498f8a92a3db08ec0d781e5220a25dc67c922f1525456e52b8cd7909e4872548c3c51a2d216e427915a841b216c12c820c93d7007430982668eab1d544f449e793ce54344f5475594ae1d541ee83710496103430f8613084210942138a910e8e14ac0fc84909523092c99c475594ae5abc013801d019e1d54b5c4a29ad6e2a5a3aad22f24d2029cb5e96bf0eaa28a49358a509453430c4bb91052d56499c68b96b28eab5af4437823b035a1d5451483af1522165468b91ed115644144808977260e179451e883f0d9e4d9c51f4a91884a109c9358a91243a204c2c34a2999ae165451796b51451335e66b96ab8746594266bc1ad0476335c88289770bca20cc90e4755835a0afc20b96ab076e430c86388ad23da09743aa56bf90de08ec93480a7149628ec9358a972d56593c4558901222a0bcc51556bd88421094260848aad7713142648a7ead73009c00e96af019e49a443789f513ee5ae46928a06ad7349ac504963b13e55ade2ca8a90ad6b10942139402ad6729240d392f4ad631aec8ee56af8842109424856ada18622b43aa56aba4d25aaa4ffc9ff0b2e166454649ff9402164c4ff56ab90de5aac50089f313ee27d42c9963b13fe281c97a821b06e55aae2cb8599151a292c51d8a2b25ea58ec10d837315295aa60b9854cad4f25ec85292a8ad4b094c8e756a384a64cea9b2c3b726c95a863a094f0ac171094213960aad3f1b64211842501e612fab4ec6cd096d54360de92f4900303cc4005457a8ae430409d88648ceb183430b86752c614cd60d6823f107e155c6aa897912ea25dc4e18901220a43b40f1831906424cd295ac36f25694cc61239330a7170f0c9c55393a71654349c9569b86ce43f2a60c24729815a662df83e4ad2f16fc10156958b7a14aab49c65b0ed24e9aa90c1c32a415a4611f859523195a3e2b39132ad1b15cc429828f0f515a2e0508474ad13196c3ae93a6ad0f205487e568590921ea29e2c60f27895a0e3fb8492ad0305dcb38551b8eba546ab34c825102e1ea239fc0ed2cd11ce639c873f0c4145461ec9150acff1324456567d88ce0b9ab3dc4670d3d59e61f282d2a827518ca0956778596453ab3ac2b9056a1a6c1ce541588561914a0a56738b7a14b2b38c75d0a9d504630d9410acdf00dcb36c6290c8a4c02b35c039024a246648c814aa80f2054a0353e586f64f94151566988e60b9ab33d0c11ead15ae0b9875d0ad6153ab32c23f0b2a1792a57c243295d598e42591a6acc315bcae7562b8e060c6cb1542c187460b048a6482f905e390a469c8d327e9597e7fa8ebd058a3d2ab2ec2511595596e15787cb0741504615589e28b6b16d442685f4a70f1914a0844df80ae107c493885f09be4e1ab2cc4a71b1d595e25395c8acab15e43d554ed8c2e1844340543d924e4fe2373c0d9047a0fb42e69557287a2454a7686e6ab731d7cadc46e7922626ac48a89411132211412086e70d76036431284a3020e1a2405680a90d66594e8568460aca30dc49a947eb87921cac3f551fb875247ea43bc2c30d6621dc895564f835a0edc0f2530f8b2e4c3ab26c6cd089212f2a52c855294923364668746aa73076c9c5d38b2a1a54e4592564b8c8a260a24fc08b093d59263e883e49aaf0cdc18b8d56a3fb09448fe5253922a250426386bb01b2494c06c84c7122a226408380a7091d4a562e99294ac8f4a3c18a564590ae135437b5643898e554ab20c8ad17f94a2e125928aa7371c04093939a8fc707042788588841b0f9c209410b9e6a3d741bd8f72820b0414106810a8e531ca435387e2ab4b20ec0d78597255d4ac606c95a48b0317949588580919320fc464485990b2103ab1fc4c52185225e3e18896ac7b0f6caec563b8762083aa7dc2b5013653eab1cc75f0f51476642193df0992476294ec84327be132494e55dd825a5772b1bc6790cfa188283fc62d0c5218bc83f4db78b7236dab1ac75f13c958ce0db8200ac634614379535f84b601549af50d7894e435ab17c03503ae02da6b1c6450cd90e5e0b883f910620d541cb8d62ac5b565474c81db1d51468621591a11bf958ae32283370cde2644781811d04e600341804119846a173c11185d502324daab14c25d0112217ab13c14b191201da8b8c25b22e158962e985d52c354b1e96389b8ac4714c49c35621905620643794d2d8e8234b2b0fc70109cd083e1ad82f30f6a1cac10788eb065942de1b890b691e32164379420f91e2240410750f5a7be43d4aab561d8e86))))) (q (q (q (ReplayFast.packedGroup 6 0x271c4be875509821d5c4f494dd27be23d453547578982108421295488eab20e41978421084e54dc2ef90c3295e295c2c889d50a561d5c0ac82550fce0f343aa4903865e51541ab835f06b6295c51987e78c3e00a417e91c926a51eb612191be8eaf10842138523032614aa361c085231515a62b38a808847108c21286c28a670edc8c741b38366471a197c55515020cba1b6c3dd14ad0cbe1b685550842109c51f87e71c0e289450085230a4a289c390814314562a5c1e4853315260cbc2b48a8d0eae22cc4eb8a8914891d5e0d78851151e078c52b823b06ea50044f6432f8fce15541b68e07144a14cc5498a27152e28fc5008a2b0792109c21085250286148c390861f0052109491d858714960c4c8ca8a3b05e6445448288ed065e0d5c33f91368a671f9c2aa836d1c0e28945138a971456285c51f8a0113fa172c30f8029084a109c53d88370a6648ec2c38a4b06261eb48ca8a3b0eae240a299c7e70aaa0db47038a25144e2a5c41b8a7b147e280451583c9084e10842918721142e27f42e58569151a06bc3d9913513ae273c4858533130d28be42985f48fcf175ca858a3f13f21f9c1d18a99294a295c1dd8a27145d1f9e1b685550842109c3f38a270a461494390814314ee165411f88392435289e1b685552d411f9e51387e7108e2912513c36d0aaa53c23f3c74106da155421084270a4a297c3f3859914ed1f9e0a18721084a109c91d92f50b0e51ec0d387ad232a342445588b31202275c3f38a2f14a24c1452049fd947e0db42aa8421084a109c4fe85230a4a1c840a18a271b3a2a1c11f8e070e822a2c2cc88390792486c542923b148e51ec986919505e628da703d50b1b3b109c2aa836d0842148c30f861304a64cec2da8746952b1aecb214a3f86da15542108427147d0db62d98d9d0b662a54a85836d014e16446928a57108e16fc2de85a913f229dc52f81af2b69367654a950b06da16fc2de85a9152e2a345008a99014e3494ad28a568ef71c2c3bd436d9b3a175c54a950906d937ee1238201143b08940cf436d86da16fc4fc436d952a36742eb8a1d2a16187c0148311003a1554013836d0ebe37ecadc951f0512068428f87a6943b41f450e8e07294a465452b8a2306b228ca50eca951b3a175ca858a1d20fa404c53b907d143a404c88383c92019441e5178a992019404e42487410f861fea806c3772019287683e8e07294a0ddc52b900d07762872806c423084e3fdc8069013228a14c4096870b2bda139283ec613003a099c16583a31b3a155430f80290842109c70383771a4a41f429487a702b20a4c14491272c6a0c444fb83a10b7a0f9283ecd2514ae0ddc2eb85910846109428f924f03420a4cb34936723d2130425b936a9c0f36742eb85551502542a6cec5b314c933e6a20842c95330e8c1e18a98942f0fb41f9820d142d30a642286e894f71aec35e8a7b2d3e285a54ed2ab25fd2a66a528a56952b15545404a8f847a06bc0f14a898f6620ec3f34a8384764c32540c423084e5aa253fc0ad255d23ee115883091c7238c47d836094f31d7c1a74a099e0627ca503c7a717f914ee2108fa50a7610947e1477b825a0dec181877b225514ee503853b0c5a18a4149907c8a773f9c3448a09011600dc21892731236249448f892721a6224c4ce845f08c202cc05b90bf0f6606bc11d8837140e108c21382871f6a3f646ce8f210a76438a527d569133d29360dd83989413281c143828f144629349a98a5714123dfa526c61322523ad250ec3a9143929269c59392948b349452b48d791ae161a51fc1590a4928f641c91069473031c1334a358b2e4e92518c855081d28a629487f70a49289642992489437147c2484a0986b20d7c51995b914e1281e21084231d023e940198fb5269e1eaa501c36b062127fe31689b893f718b416286af20c226e24fbc81d10261e924fac577274927ce325953e93cf0d741ac8bfc93b305cc54748f591ea29624eac5910b32164c4f349c9899e23d22bfc24326361792299c5330afd23d621184252d391fa62c887e88d871344614420d841a1b0c52b475593ee2824b1d89f48d8727ac073921d2ca248dc40b82cf23e915a64ff8a291411105e2de8490841b295c3aa820d082e16fc1b889e9247a280cb4f89fb098e27cc2c88613003a15a4504963d04cd15a620a8a01084e094487e8373081a205450383a306b652e42aa8557226627f220bc20d14ae1d544f485910c26007420b85690d8623d41ec826691eb184c00e82670496187c014926908260c4c47a88551c0e4a2c4ea89c906ce28f24eac3671475272688d8977134a0d9c5208a31147e1ed41d8915291eb0bf450d46c3a2a227aa2b4c86f13e9105e42783dd13ea0944b4d420f84960dca106ca570eaa456c106926913d25a7c10780d9150629146928417144a58ec540420fad3e083493489e90b22083c20bc5910c3e00a4692831305fa28d451f8a41143628c441a872b0f6a0edc3f389d712fa16a42d98a3919f228ea17ec25106ce05c4b438350841f5a7c17e9269084a109c1f8820f034e06bc0d68a4914a229142c78d250f5a204c50e8a4f079220d43a8915306b61cac4ea89cf1386261c3c686bb0cc6469c52642fd8846109c2e385cb0b9a29ec53c85692d51083e934823b2d3e29fc4c089c91a4a0bf40af8169082e2a646928a89076e) (ReplayFast.packedGroup 6 0x365c31289df1b09365e72c8e030c4e277a37cc819052220ac14786f90de649c2680c3212b651be641588190df208d41118cc58236173c2ea8d96955b126c2c8852b289a11646688cc5197e00e419087031eb2333a553d621046a173c11185d5154e121408d8d96954f08d42e782230baa045426d8d968f3b2ab455385931551104e40c82911056104c3798223051e08d4a3181150b22173c2ea879d0a2a136c249479d8522088c1478d00882708c414782230522126c0ce88190446104c2c8822b0522126c10284591a920a3c41085150f3a4a741ce92a32a72330c9a88ddea547164441088190ffd4a762c8882110321ffca594d97a6d6365a949c055228d4a2e9e48e42a507014c06e4caf995e051a938c5cf0baa136a68fc05500ae347a933c5bd0e8245fa930c813103a531a92fd5251a321bda39ac7030c561f743458735136642c408e93e4a49f03b40788e18a48f0c9c9cd5245824e13927acc62f0fb63d6488c52438efe10ac90fc921123a263c4c98948a437082c91d4c05963a165c602488b922626ac41b86bd099248fc9ba888b0dd14806056931ca3e734945fe49a7819a524a4a1c243020d24f606b918c9137090c06b88430d7a250c49e928311be226c4d3911f05be042408393750dd20154017868b0c4a490a8f6d3e3215a4e92445c6a70d521af412180d71086171c1f98915121a25f444c910b27be17940848107223e0b7c3ea802f011219144c38773111547ae88295c4a3cf313c0ce4d6f80d235ba8e4c5972b411f9641b872b06be1f949309434a38f02b49144249849203142df91c1836e080a8dcc0a30d3a0ae28cbc24722e608028c8c0f10055463e2d681bd144d16060d7823f0b01463626482432381462e3718f8ea30b0004006814aa2f71954329917180da00aa4a7c94f13410e5e3d98593130e25d41cb515d904a205c3d146738b42158c2fa821d262919c633985fb0ce1456e165868ea28f00c403b51418cae56ba138cf0304e2217c16a93e88e730f1c8a9401d803a1ce233ac01d0ce9443e00e92f6a21b0074a085107803a58da87fc01d2c3943d600e95ee89eb007427a50f1803a581a859c01d2bfd428e00e96308ec300743b050a1803a58ca0dbc01d036d427e00e9596a0fb0074ade5013803a491a806c01d2ac53bfe00e957291ef007447b4e35803a4a9269fc01d1a7d38ce00e92d89c6300749a44e2d803a4a8a714c01d24bd386600e93189c0f00748784d9d803a451a6cac01d221d0a0600e82809aab007495d4d41803a46e268cc01d2309278e00e89e29a13007487f4c5b803a4282627c01d213d30de00e90a2805700740154621803a1882614c7db0bf92b3e3808ded248a1a3254cc5b32cc12a5e3a588c091d3049438188e88b3f07642cf48fb845223ea51ec23f147927e641d89f893d70f0c4f54a958d7a30a2524c3fd14912a4e01b842c951b0f0cad24a418f82521a17ac24521e905860b082f485cb0b945204a8b8aca546a543c8472a6d2a16078964c95031f04a5e4a7b86ce597253bc16f22b929c6120955680f7070403d4a6b908e313a39fc5a929a51b46368873e94cb4b9468c4a5fa5ca365252ed2e51c65296e9728e3094b34b9471a4a57a5ca3862528d2e51c51292e9728e2c948f00748cb4a45847e4632521c3572b0d290634b90b2947f0d7ca4043098ec60c22167c2cf291528ee2c992928d5b18b43564a3781d20b9a519d10b0e0d28ae0de85ad2401289e12392f8944b05ccadb4a238592205c10f90fc942f210c35d914125512856ae183e0941f20ecae04a0181b20d024fec241152927e61d592fe93db130424749eb8b2e2a224f4c841068127562a292cc939f0e741cc869b125d27263008c5a920b31d45a0859718d1240e966886bad262792431c25b0c8a30dc460461d807218723d0c825102e1e823abc75b0cc1187e01c81270c3b21ac218461997f227345f54613907650cc20045e38d1650b22e0d62d232115a6764904703b23bfa29dc23f047a08ec567442589d215aa197c8452875008e4238022803b007419789eb057e1092213c5e9092110962b8853a8847192c09391708843207c3fe44118ebe0d4a1cbc8390bc50d1606b921f2b89083601993c083c34b3c0a540dd90c601da014d3f9004f433c9f8401d94e200742b48a5c8047296ca9b401d8c260db453283450c26582c19780290046009c210801d084a0e5c4f48a5f048616f410695a90922029c06689f901ba0e8c323872127620784511420d865e52bc4bd90a504861084212820d142a51dc938420d865e52bc4c08917107e0b5410695bf23e60efc481439793d213142648a59139229aa1a2c613068a13043ab43458c260db41a28a6486db2134a4e43458c2620fc127960b065e187c01480270c3a108430c8a2314be0db44fc85952936083452b884f1a82283c15c83c523d64cd40538a430b7a108c24983d1291e45646d384d908220c441a383450db60e5a1b6ca230842109c0ac85c10a561c841b6824506be4ec2481c32f0052008c013801d144627e450a8a4306be479c88695a891eb20fc6aa47e7909e50020f0c83f1aaa25dc882823f0b2a06bc06e832303c11d5e21084250eab16f424546138c2629da3a7c2432539184e3098a710ad21d3c52e461393d6288c19782bf0a7615bc53288390c3e184c3a38a711206)) (q (ReplayFast.packedGroup 6 0x5b40a04819883a2062888c41106a6194434050eb9f020764753481981161a243158818a10f434c4a384610022138a83cc6b126d53d664ae855882f71d740bd4e398cd22ff2717c41b083e3eca6f0cf771e2a3e1412d864b1bc138ae87f82229bc33e1c6f08f809c2f028404e89289c2b3f8c3ed8fe893cf31044f38c169c1b447440a87630c421b2437b4e0ba77e58a44444e0999660c42703c69908e921de3458876982b2b1c2628c149bd355045664a4f8c561f6c5278c289bc33de44c28f7c8847106c2114ddd8e0217126e9c03528d52ab686086eb285126163158689083a15dc38089850c1624d44a68aac88471c04315808b006a1a242114dd18de21fe46e6c3f707c909260ac82489b9711b42c44b8b97262e2c2ab8b8e967f16642c98b3e9b8f070c6e0c1bf005536fe4c986708a93152495c4dbd874e553a6d7c21f2495369e1fc8171046d366e07680e309b536162b38e109af313a4a774d73871243026b7c25302e641e26afca4705dd019e18d92ba80c7019c03182369abb04fc38e93ee9a930b34a27497380663522467c03503b2233a4a9c62712a5231e4b988c71c6d1ff63e183d10ff9356604f82369aab1d7ca544d4f849606ec1e782009a3f0ddc0d0400f801e35ba68dc00f22811c6600787189a27003c9984cf1801e4ff2673c00f29f5338e007964699a3003c6ae4ccf801e56b2664c00f24a11c560078714998f003cae34cc5801e56c2661c00f210d32fe00795d09253003c4944cbd801e3832659c00f251d2fd6007932294fb003c70349c5801e4cca496c00f1aa92466007929091c3003c8d148c3801e271232cc00f0cb1218600788c29063003c875482b801e24b2413c00f10c11bee00786fa81fb003c07e46f1801e20c211bc00f046d11661238d89033d08d600787152771088e83e87a48233003c6b78450801f003c1118458801f08d408c8039001e049c48c400f8de236f40078da70a0a366a378c6f111c235cc6e781188de3046431786f090331c0421142238526088a29fc3c3115104666c28a7d1056206437b800f1b4e361429f848914fa046229fcd85104e29f4717853f17ea38aa413ccb31b0914fe4138d8514fa38e4380800f1b4e1224678822328be3824298851d1a36049c01a853f09c92fd600785031b4d19a65fc855717e9160e32588c08a7f049c11a8d5886071c2c181449b835e5a42118c703066e19a42c195e8844714fc0078da70462088c24d916e954f049cb13453f852211645538daf0c5200e465e8d1f0a7e36f49dd8e368a7f08d429f4aa79b0a0a445534cb9859a4a9c49746f1846a46aa2eac70116911266463925a846b126411a828f197908d611a8499254608c4111806f0339173e9dd8e42846b126411a82911b5d08d641585cf1032198c3788499046a088c1478cc48b9f198c24c882b10321bcc0cc800f1b4e08d42e782230baa4eac26d4cb3801e143c6d34a7d801e120c6d348279b0a003c28d8da690430b4c3474499893235e22e9c02505751746ac89111228d126624c829306ae17440078da70462088c24d45d186ae08c468984988937144c0d1449988b20c9c6de83570462126c111819f001e14446d344138f124b02007c4991042126c2098231044601640078d8489334abc4108827082620643d18dbd104211646858dae84570c9c5fe40598a2a067a007c00f0072208422c400f904236bc3148431124a229c2148cb30b22126c22c822b001e01642958499289a0a1c65f422b9042116424d8daf0c5210c449288a70852104c2c88269045614aca26916f28be126453e8dbe8933104c092814b06320c846ee422b8826209c1188353104211646d78629086224944538429093207640ed822b1972330a115c821093616442e985d1285208ac2924cc39b82518c671422b8c72104c413823106a6208441585d3045617543898311061e006c010914f089e198431082af268a15c42204499828e047c0928127093242446e54cb9904211646d78629086224944538413024a45f40a38319063a07646e8946319cd29f648e899312363c0c53e866f0f02373470b833713e532ce4108cb308b132de09294269967088c118806f0826050c0cd4821882608c411192ab1042145c6764c05a1a6251c24e4b1b980a16642c98b1a904336146af92ab032232cc6af92ab0a32164441088190b9e17443fc951899674abc9558d5f0a02331c66883251a9e3324661863525020a2438082d1059632dc6678cb31972192c6904d4f8c5e331c01993c299a34aac6af851919a20a249a88d4e9abf104c1188d13844633b6149819a998f4aacb1284131ba637a4663851909fe344c7058039024e357c49288a70296051c19181d91bc2518c6764d5fac4a344c01c91191c29331eb128de90826374c2c88e17198e14ac689944d064e35946e34cc78c6a4aacb1285011c161c046af8cc71eb23852663d6250066331a6afc4131ba60c949408de122520b2c6768d5f1936385295dc3372bb924ae2988d9712564dfa957c4131af14aae111841304620a4c0d152a5890a1bda951c29109354a763029272a4e3517423a50e38aee1f6c6374413850a104a72cc0771c0732240a34dd99bb231b26efc92324b5365e29890e29a9304049634aad88c20044b0f46f98aae319a209c291051e35242098aa7155a01546d786f901ee) (q (ReplayFast.packedGroup 6 0x246aa92cfa11eca3f5c4638ee6946f134451b5511a736404aa7acf931fd20ca4775436986d254a2a73c21d040115ee2eb857aa95319fc8ae4231864e08c28e3c3bf238d16062ca8580a8e305c4a7a5413863e1cd250bc4c3142d48560fc941295f3549457c48c78072231a44dc4c911354436307910ca3cb00dca3850e9859a539a6e5c83d295135e611f90e88f931f246bc41c5838a372a545c17524291ff642787fc8f8b131c8f2417782ee2a2a03dc7c500f54d7e1c486110596183ca8882ba8cb309a432c48638c4a218a1a2c23b06892a7611d8a9c8dcf131c37352c780624d7a8d0c62f234127ee01992c68c131a2c4fd44df8c12137a091c3f1024529fe1df8a7e91a70b144694729907a1ca2464c3f111911fae41a87ea995309146545589848e569a185c1bf06153d367a6901b0d165622af7c71f2b8d545e123917911455416a129428813f026c04f8928a81316a42494c51abde0eec1e4950518a129265249516a7d74faca0495dc98b7316c1a85517a6e2311aa74c91b08612cdea8b8b36a66b517c61f8b3125f6311a514c3d5218228a260dd33506b2306a38ac7150a9d351e16594e8984f0ab41d0430b86160e7a5f6c13b046d176e01281c30bb52f96aff8be517da0ebc6134be59a8e0eec5f255ff9666351c5944b4f969e31ca9f2d3e518e90c2e157830b073957be59e8557168957b630d869b2a921bc2af4cc370a9d57462748588ab8f3464a6355c1968a31ec4568c30ab7f31ec5a29641186156d658a8beb07862ffa580cb8517260d7c5b744d989b22c0404291a501c6039470c8daeab5f1d74b425295ab92194ca4a844c9a872e14ada95ae9a5b4a543784af795f22bda33ac8510ce92c0626c8d4295f32c0457c8b8896e341f46964af795ee2dc2adec84b0ffd56de5c78023170956d657d83bb16dd2dfe1db8b7e9caf0ea472b55b38f821bc28c9c81f0ffd2db65ca83c315f52c061de83bb16012bde5b68b7323262bda50aca1507d1562631695890d5d56c65c2954f171d19660048658ab5f2e1493e8b8e9063185430d876b106156b668d9426a00352cc80055a9920a3e5259fcf950b1a24164828b3f168e165463755a58ec21622ad0c225014a316a589d52516260f045904d3981c234e2acbc7650cc156461fb823680d301a40b984548997132c92055878f4614543d454b9a9724032923c031248d56160368760aae715942265569989e00ac07e819eaa7f14742474b2f8d360ada592d53f165e2c941da8b38aac7159c9ac514d9e6a3e141618f72a1073a9c7c282c71ee50b06160908322995526328876a965f0e9c1e08b2eaa8319ec468553f877e0f2c1d98c2aaa7354e462383b5184954e61e083a7186554de75c82c71fe154961dc83c5078e2ce2a8dc30507c5546679c8eab058a3eaaa86c6290c4a3eaaa85cf351f0a0b147534d6b84a235aaa84d39b246153ee0d68a44a83f027ca0f54f18ace1dac9e1ccc7278553be2b781a0a9bf16f487054d390ae094ca6f54c78d3e1882a5ecd9522d552e602181a08f2720f43c954a9907e20d46504eff818602ec77f54a78c621fbc66747cb87421f1c3e5549d8c62331c3a3549b8c6a4a02a42cdf722512d3e51f8b4096472cdc589835b164515ee2bd85990b262d3a26bc825102e1e9212bc4d704ad500631a91288aa3194c2a8534987ee1bc44189400a0d32074a424ce7a692339a80fd01f0f0241a21c8c69b0721521634f939a8f9b1f34a42548f90961bcaa45c75b0505521e3308620a9033d5c966439187220adaa3bc1970326080aa35c46905cd517e6238beb0e5631129f2cc2d182e4f945fc47f58fea3822a2ec22104660452a2dc2b5056e00643078266a8ab006c8a7544dacce232aa1dd285034150ce66391249aab21546aa434986920e82a16cc192c7631daa13c00f08a51fd61a58347052d1fc63f887f4a83b4e6c378541182de01b2a00c7c70c414a5694a87650c414ff63a8835b28394fa630d82baa7cb58ec63953c38e2a14aa8fad1f5102e50023e5c7cb0c414ee68aa84909da321245204ecf9da21e0476747f58fea1bc29d5c48529ad4e6e3b387630c4125fe3b0858c8d331a6437845798af225fa9c9c141148d4e2e37883a119661daa9a7c38f07c14d261c78236a677151c378533598220d6c6225333a13e1ffa2a4c0690a914cc611082330235414e287848ea02b4054829905d0f064142829c7810f12414a8cdd19b02994c8e2b7819ea64302b4598531f8306063411b5015a03a40643bf9014a63b1e04313962aa5eb191497a531b812a033a81dc41b083a40ea8aed15d26cd4c661928bfca60f09a4004823718b6330a980c8490ff54be6113821f04094b3e40e88130f4507de0fb92cf166107de1e083bf168d07be0fb81ef046d4bdeac8861d124a00344439146a5eb00e495d52e5ab0a2cc287cc1c721f136feac7877f1b7e2472185c30b0c414b863bf921fa43e563a96cc29f28fd4b3e1e58c46a57718a498052b98a8e4abe267844c9a6301543228d30a55706540c28236a54706dc11b5291826600aa947c7db0fc23e6a928c1af0f664b82925c05d294d44ee89d93be96fb06ec10148a3989e228a5b4cb7d16d22db449fc35d17f91b1e363893ea3471d842c54c1593ce4c8460a835d1bd145f687885868def205441286f6a2df076c3f08b20a283) (ReplayFast.packedGroup 6 0x45d487c93bc9233246455181f7059619dc33d8d6b0dda1bbc2aa93cf2bda188466396fb18a23dca48ccd6b17ae159c0b98aa303ee19ec15f86ed0dde1b749e785510d3a54ba38bd6c52df510b64ff8919066a1c5ca428abd085a28247434ff795be2aec1af8acc93ff24645518d6b0dde1bb40fb867b0cee27fc1f2909f03424e5c37894df198e159caa449ff859606849cb91730f960e342b3938a8e2f2a8c0fb891905964e5c8b981a10cf635ac376871713ca4a5425390688e2f19dc33d86ed0dde1c5c1f2909f25721bc238bd3490f9620742a387170ed5246655181a1272e45cc33b867b03ee35ac37686ef2dda5bec4348af3154607dc37786ed03424e5cb76867b0cee24644ff917310d2460c860852b090e0cd473a8abd085927fe55186ef0dda07dc33d867722e621a40d093972dda5bec6b5871917ae2bcc7fb8ef72016373c80e4919954620c40d0486992325b4493b48318ace5be20fbd6eb293627fc6b58b0103ee35ac1f483e1290a2af44188335230652541c4863504ce005c9c090e7085b558403b887d110e3c0c492842d1e3227cc7ce483195461bb46d78869272e45cc0d086ef0cf6099c00c801b1c12570c15c8567106107de4ff8d6b16022a8c9cb81a11ad61bb437795412d6a18d433b96ed2df607dab7ed4f10d2907de0fb8e7526a23c5a732c039006639924ffcaa309aa2a8c31a92811b5e21a4133802d002e4e5c46895d71ad61bb437784c113fd5bb6b76949c93ff15546a1908313fe3e147ba8e73270218b4ab093c0adf734243fd56f9899e586ab79c51309254ace0078237023203b40154aa395464acc89c8f751ce64cfc3168f84add7091cb754aa395464aceb798d6b17ad2a8e6b592b3057e0b441668aa2adef18d413356f5989e01b2b79c6f713c95bc69cd89e4addf313c8b54bd798362f5a6acc09b1ab12f5e5eb8bfc8d8f2ff455d8bf3174a1b1c5fc4bd797ae0d745f55277923249dab76c51126654f1e00d93c68197032c05f8c4eadd705646ca819aadd3060c66492daadcf04cc66852478f02189c92356e588a6509c00f81c896db07dc5b656e38fb61ab2551d5991eea39cc7c28f35154600cc34587d124e539e684f90e09b9b3734a4e4a099cee396c7348e79141210bab5dc02101ea2fb23adc75b2d754c862888208a06f4c845665033a06640dc3ef903097032bec1db8b80925f24bc8dc8490adc33e6c7cc87db1f291ab63569118ab6b3a640808ee6aadf3bc476c82c51d3154be7ba8e731f0a55bc7bc4aa39ee62bcc99795b4931754bc4c58aa2ab6b3dccac2d4872b694cee11282272b092e667ba8f851d4e5b7479a49ff8a5e542c1c8933b1eea39cc78a8f851eee2e644ff56df806e5082b6ec0372db71a2ca1055a1845a5682b6cc7c307c14a1e9438208a0c3184413349c98862272495d46ada0c21ab2b6bc59719291b1e41f86c6adab0894b69c22700d942ce8b0866c8e2b1cf43a286208aa3154431090b30e29314671c8c512b255b461578620ad9f0264158869ead9b1b3c887567d88a6586c032967ca7c34f84b0d4f4d95e63d328b8c0a511ee45c2659c3f726922074ae38cb307353d367a6900aad9750ec52156c9834a120c69a4d8fab92363ab63c159034152e605d94b8ad8b147c286929b226515262a484bea0e7148450d5071a0e214c483956c38ca612fa8e2c21f238936f66188c451b7a31cab60c31b17f95afe2ed83e6a27344e47bd561d8c3611e4235961cad7b162ca2c4d8fa92a11346c7865b06a55ae636c96b8ad771d7422956b981e60bba93bd2770c415ade23795c68ed71bc468d876a869f4e6c1a74cf999f2157ab5acfab1f120b1c75548618c5218b481a46978d2e1a6c4304f598d5231d239bc9210efe3d62398c7370bfe1cc2644cc8902915ace354883723915abe48989ab2d5d20be322882e95d3165c57456b18eba506ab57c6a90dc95aae35e91dcad4304ec1cf569f97da0c4a61cc3af079230e2aabd557080e312464f5487a90e311c1e48b30a90f0ef41dd8b46a6e316f424951bd988e31042c98c3e95e74dc48de8bfe95cf367417782ab2736521a261caf309862bbc2638c868987130c2648ae6ad37130cb5854e7844a539ab23d6471f055a4624485f6ad0f1d842c7554d89725534240961caccf1b8c7f6565d8dc63bc20f6c1f503da08da8d4c82520d1328630691a899170c4ca6d8cd095e72bcc65084c51915593676f8f9b06423d7a5f6c13717d9591e3718f84ac87122c25e968aac8320a440d87a8ac73214cb1c47a39052206c3d1563f97fe2f8c8638b149c0f2fe40118bea8fdb1fb43e08e07092158de7778ff306423db21c9d46f06260e4c16956358dd64302b19d0910e26564609d81372b220c3a8f7d1ef1fd558c676e8f8706423d72affd3a31dc956ce8f28f34a6230c647764c03909e56ca34cd4db198d1a5634a8698957f16a49884abdabfe00e401b8e9892c7300c4b18abd09862afab16c7410f4d551e1e583bf17e15076099954686d321543af836896db2db45c24f0b87f25072769d0471da6075c785562ba8b21242b13c825103e1c7c69f5625a1b651b2b10c5b30a59587e277917ca66f4cdc5a05551a6f21ccc3808f669487290caa88f830efe3e1ab0ec4f90a45582e69f84bcac0f367417655ff9d5600d477055a7903a207c3304a099412)))) (q (q (ReplayFast.packedGroup 6 0x32563bf872c98970fa41f085bd0f8656ea624c905038a313a57fc22507d20f941d082ad189d2bf657e8afe979714542908b87810a484c5c344038806312c64a8b5517963214a1a81af2405100e6248c6916822ef46208c57035e100c901c23d24052e1e042824f170e48dab89cbf70b2a2c52b88cdd90aae2cf42ca8c5e918f3eac7fa8f6f118e3bc2564c75115915c3e7d68f391ec22e0c7d5570d845a0504076570b9e263c9c7948b831e215b3e7ca8fef1fda3dac5c18f44ad43373c74455739cda39d47448b831ce10ac6b6782b105a5551e13a92f2a9e318a42154af99d323af41908ea4878f2be41e354a79e523b541908f12a8273bb47b583211fdd4d867e58fef0aee3f82993ce8924a34d447944c7f8b8e172c2e68c7ea1f316a497750799eba3dcc18e8edc82173de479a810b137d3bde7c08f7f0bb23dea495cf1712563e2a74dc02506160af26e0c39927da3702704ca4320ce2ff2651d6f51fa1027e04f8e188afb15f492047959b9a1e525c1c2c328250eb61d68b82993b02fc99346d58daa43e2601c3f5180530ae40a94f084e3096c13847f5902a1fd229ec6270a790e5e2e48396868b0fcc1a24b978ca655ca5aec7f3294d2d4626090789657165c92847e5877a1f92474c32111d12bfe5ce8b970b2e2bfa594cc9d16aa2d742c98b50881b103c206881726c12a865508b2b09922ca2589cebf03ba076c74d4af79dc23b6c76a8ed91dca3bbc20c862f1c12390a103c1b7040d0f1e57b8ef716250eb61dc83ad078e30aa64ecca30b32165464e4ed386225a8418745698ad23b4a77bd54715ed3afe77b901703b23afa805cf751d4e3cd47398f8720163deab84d5a106a1490e31392428ba7174c378413b86220c3c09d9158ae070dac565570184ea5252a1ec78112a541ee5238d9d05d5409ea1e891a9b9b20546e6457d806e15f2812d025204e1e0c3c4907aa97f090ca5f5067ae065c0280fd01f20cd54ee40a953aae0f0c44185830eae0b3dcc7c3831f1eb95c0eb818ef306463e6ab81c325064e3b7ab80cf731f0e0ca476e4bed97da0c3259bcb3717f9488e406922289730b9c25c86d508a542ce8598bfaadff1254b7dcf45137e3f12b7cc0ed1d3b34fc1734b3b954a2d0c2638b3a8ad33a742b456f59d06040475b46918d223ae2b76d24f09790b8e13b82e29c6709dc71956ebab9212ec9e056d79c660a0ab68cf970efe3e6ab66c64318112b962f6885c92c72b944b14c098c523022b62c0ed097959161548c38a8d700ac076946aac3b3ea47778ff31b9e3db2af6ceab03b23e9a32bc657274d565e07690f509715646205885caa574cec9d653db8a4654ac27c533ba3ae4cea9dbc9e3244e30e299dd3b72b9218349ed45a38b464cec2c55549843e17d2a97d3b51cd9486e90d830ea9bf537c9c0471b861a1c6c1cf552d80ca03d274ec1db03ba3a72a95d52d0a5953feb7a802a9913322403b54fd963a2a7c2648b1e9e0307640ee8f00a9bf278c2798c39948e0b22171c2e31c652cb661c8b5d07622cb2651d6d71945536e860852aa96b52d459e54c5850a4ccaa5ec00b13f528ee22b8a3a97c72f8c5f583a916294f0696688cb27594cd699a8beaa76f475cae489e329fa0b229c9cf971cea3e244178f1690e721cc9f9538b9cc639dc73888c71d114e061648227045a4e4a100c21f04014da617489e30592209440f8a47026653129a4d58526653d4e89988291ea548d67189234a6673c5c73a93511f114b969b492e52a562d1a972c3c9075e30ca95ccc4318f20f0c5a14b37a9fe2cda8c8caf322ae5612292d093041614924c4c6bd1311402e317900a95cb130c3958ae48db71b6c37840ed81da464294ac3a5164d49de8c49345037e4242900c0e51c31108640b8420a2eb23dc0ce50f9888e565a878c6bd244542ce55d84c917f101ee03d830c8db7196436d46138756184a834d303212e1c6c997500b811225ca258c30d0e320c3c5f684b129b53d4e0b9854f1a5b20546964f4d837a1622696c81d104a34b24f9d097062205b40ce487590ea27ca704c25f0d264eda6e6c81d104a20a46964d6bab220c42668c15922d532ce714916a97330ecc1e58c3283ef07dc14b45d38d360e542e98ce28b1f43c42c741f78cfe07da5a7c03300aa4f02551cbf9141331cc1af8c4093ff553c972491980aa1914859477b848648020fbc1f7052d1c5e34586891ea51b1e049931e87270c5c3bd41f783ee05641c9442d862e0c947b84393a97a07de38b817103ee094c2b781a283ef2a8c3768d6b03ee1c5c1fc842d230604cc3778cd109b219ec4f2939b055e207434f847b05a60f546e683a30ec60e4c22b82612d9a1d24a4a86632c3a1554280931f0a264d3425586c7120a3fbca2f9177169d1c5e55186ed2c8a35ac5eb8aa3123210b40fb82bf1ad61b7438b851313fe52145cc49ff8cee19ec15f86ed0dde0b4c999847b0dba32cc7a64717a24e4f3c38b8919085a07dc55186770cf635ac37686ef13fe054c70487cb07ca427c37895490e1a537a4ffc6770cf60afc37686ef05a621a437786dd090e4ccc7a64717923207dc15f8717290a1b745cc4717885a07dc55186770cf61c5c2b38f7e8e2f0afc6b586ed0dde1b742aa91270e2e21a47a649199ad62f5c55181f7059a10b413086770cf624647bf81530a265b34267849128b2) (ReplayFast.packedGroup 6 0x3a9cad98f74a4074b3c3fc5201811615f28fad38f252e4f8a2a4c22d0a9146964129693097d466e121909ca32701fc71451818dc64f5a2eac41f0ba915b62b695f89f67094499c461f9dc6187c7d95169ad3e0c4c01280f48ecb1d94b54511184d24bca884c4cd153141fe28f8d34a0df15c43d4506d8e0604948cd506189a64422813c30d061e00949f44effa1fe1e5c3cc86949c631a2c1514a95aa962a526a3c817232519ce54086eb07cd17d62d084e90ce617d440e94a29a871bc41a38718948f0a2414981f68577313c15d82b9148e344a698cadf015a2d1264ac321265531862e1820898a32e4455784c9171d03d602e80f49847089cb864447888e1e52070cc5701c22ef2608c5c30c8d138e4a384e297c7144c28b84908d371a6c15c4b99a0a61232546cb45188a31b45468c7a9713310c5a18c6b151a31e25c0c6e31a612dfe29384830a512c9e296852b0a8a2ab2591c7df251e3fd253ecfed0fba3fba53bcb7f1711272e2bb91ec927f00bc01a8e62901718ac3128ff28f27351c1f442738c8a09ca37dc68b2ac91b0e405878c8d3f56148b4810e89a3346c229434986f25922087cbe3021e0eec94a430ba3021e4a177c7c32601095e045846081cf1a2c0734255861a0c3c00d9060849f01ac0154249802a24ec22f41df9886553c638413b98ea553c62341158ff25b6432340859682553c59840819b9a154a03ec7130275011e042808100fa092402340c5a816051a042c085018a011a042c04726c6524a023c085008e05c4127811507f2332426c836b0d86386413d82971bee4442023c085022a031c02341c7aae63a1a08dd07f023641b4315906a82371894313906e821f548c598410da4ee44b43a340e78c56272a023c115049e0434a5c810d022a093c02394d7234a4cc40ce8cc92401030e06194d515f502ee3a0959c808f043405d837706e20a1408a944f008e093c0739359164e4d22073c115008a099c31184c106ae011c07b825701ce38e45c580c32665043608685190a2602ec32381930ae209545eb8b6d1ee5043605d81151dfe0454a2785710ade159c023835706e20a14ace82ef2665039e6a18e0701863e2473a94371e2d030e1dc83c5166102ee0428115018e030c05d8115049e039c1fa810d14ee47140d1912714fa48748fa87e7290a204c1a483e6821b093c08a80c301ce0fd40c18cc90a2614042b780bb008e03dc3f38e1907ce013c9a689051fda3e9ca808e8281d30d641af8c2281cf093c05d81152972093c061815302b602ec718811b09820454a4283e907c21f0c1fb836d02860e8c053804701ee15542b8931f0a02144c28c81a7012a0e2c9a7847b005645fc3fc8d2f0d3e09fc38f88330c42188c0738f75267e39ca073c9e72a9e077c59140e5927e2f72071c173033d030e04280bb1dfe045205dc115018e02ec07180e51c3202ec116824f022a04340ce810f01d2039c071804706e208cc11383e107d215c42de848b23722854105934d0a5611d46be87f30c2a5bf205dc28f022a02ec0618193022a095c023824f01ee0ddc1b883e907c20c2c3e885bd0df6071ca2782912502188c268933f1d0a3a049218e8889a33ea47d68fa71f4a1dfc6ec40c3849e558c08a824f09a2030c8f344d186e20f841fb8115049e061c67881bf02360114133828500561834a8e84d108992c9e1e396170c8d27fe4ff8b99168e0ed459349ff97022e523fdc2cb11ed0456042811486170fdc1f04115822a0c2c92647ed8ae21e9a2c2d26726950456042830b0229100e4e68c72878f205440e929b0a3e1fea1cad0271c850bbe62883c6822f4b3417796b92a1d04561279575049e0454abe84d9008e100c0c385710ade159c2aa835706e20dac91b8261022e4d8c16980e301d248d4260858502821fb4a59958507291fb6ace84170b7a1fb4b5e411586e2100c2b7855506ae011c1278285022a4d8c07389ff18220f1c9994c1198c245624ffd55f2665100e64a824f0ade30442b3811501d2045c26082cb2afa136402383a30ae215541ab837106d609841f29235244e44941cac39513fe16a4201802326693256608824f0b7a49ac1ea818726c655f41d1836b04c248d464a84ff0e7a51f264ac24f0ade04540748117098215c42b38555008e13644ffc52b041613c41ca89ff28253046608837107d13046023824f06e20dac08a936301ce16f46088a1518c346e420b4c11841614aca2a90908b0b13ec278962a827b04f4050858524e12f2e0ac8a390342143c6c44b87989e38640cf4047810a011a3b2d341267a1d94b474047970e093c02393ab14712e1e1278047280a28e60d18517033527fe1ca8bd713fe100a1cacbeb2a9e2fe2023c3950102011c03e8248872b011c062804702b255dc023850f26c651da023c04702b6054c127818f072a38c408d48c98c4e32521cac485008e063c185c15302b648d2023cb8703320c2c08b80470c7628e2185c3710d1e031c5e58b870a1e15bc2b884fd0d1e13040cc8187049e136408a945d26c655f406880e9086a10dc23b85891c620504464864705a62174148836b09620e54185863d0c8e56147c68f991d523e447cd8f951f2e1a243129488919315c42b785670aaa0e8c1ab836b1c0e100c93e8c111662311461e88c9187d100e60b8c6118e205a420149f3939a311a38dc71b13e5)) (q (ReplayFast.packedGroup 6 0xf1c229954d0dea1e9c9b59077204a0eb20e3c0bd25021844306949b0d1e4a140018043014e050c2aa81c726364f1c96d94190126026441389290f4e0e4c1cd8507090e16a42de83c708a6553471c84710746523491e936b204a31ec5a281e718e511c6238923d21de4dac84b8ff888e31e9c5b6901515190f1eb5481730a9e114441295ea87374a1434792810c2215541c986230c1a526c1cc852f220651a41cd87d11486157c4ae895b124226544da842b1f5225247d6439b8aaa1e9c1f48b6d202a2ca481c8e8f006633e21ccc68f09164f6c229897f1026207c379847109b50e4e2d98e4d23aa4f6c409897e838f02fc0f881f903d2155405e92810c221a3c9428003008649c471490292326018c1b59097038d08ce7af8f9b06363dca05ec2d12ca202f2086c0551f5600cc2e740bd846602f413182cd05a20dac0ac83772b0a5674086810e846702f414782d105223e5c7cc82850e360ddc0c98f932666148424296d1231631da097cf731f263e2478b8f970c8a1e2460440bd825e010c28c80bd031201fc0608b86817b04bc29080bd0fa20b3416882bf04663e6479b8e750bc63e22119c0bd05a20f1c09782cd0a32449c9a2947b2462147c286836d0e8214843e880cd057e2f940608e19009e0e64119847b17ae3bda119c39304650e664548f6e87270e4c73d81311f3d0e4e1c98f671e823e8c1bd862d10ed0e4e2bb83931e663ce4a32947e872715dc8f693a50c5a24dc7b0894d28fd08ce7c08f6b1e8a3f141c98fda817b0304066812f059a0b4470c85210a32013c03f91270466292405e8398846739d47cc8f89026318b4106412f819a010c16882cd10b23e64119812f1f363dcc7af831b0e3604c41688f9b1f3218ac38d80031f361c0c7b9831b07363e4c3c18bfd0e661e9c4de828911fe4f9c78b439ba63e15bc859924f09b63e3a098cf99043604c404a81c90b5256746a08f950aaa15bc94790b31816553c5f8412f9f363dcc7af831b04c637048c4812f07320e6c03f9509224e49842899359251e3e52119c85909860b441668f9b1f3218ac13180430f7208cc73a821b044a371c51c804f041a3e22261c13300864c0c261831290b32164168959d017b04cc0218a4d26060c4c52480bd0611293613182cd05a21ee4119821b224e144c8c8485984c60b341688043085a2e0c42c8dc1149a50948c4812f07320e6c03f9509224e49842b7851326b22c6cb67485985a2567442c4d4983f6191a5c1cf351f0a3e1c5c18f5c91533e147a4831706f62ff49c18bd2838f071c999970b26a25c3a42cc0cd149110b621697048e37098c6c386f51a921c6c16682d1019a030426a847b090e216470c807f04fe0a5a42cc8592b3e0e6cade8a4926aa48c437a84c12b8e364c388858714921cec9f2890517ae22a499a4d93ab3e56f49aa923110b252a438f8501202a587c5fe8b291836405a6c3c71b059a18d4400867708fe121429086f72b32361a6a4c18f05a2467438d82cd0522567c1cd86f5019a121c24295bd1492531238dcd4903261c6a6a4c7b91a9204cc16682d1224e364c0fb863b052e08cc33b84851c1a0c326c9cd49224e0b4409982cd00860a24acf839f0626130c1864d4985a221640c880cd0a02146428b85130ade56740fb82890dea567c23d85870f8f5614ad4471b808604cc0c0800303163324015818f05224d5437a82cd05a20a141b590970e36082c30b82270a9e4abc03647b9808601fc0609290898703041844233873e4af43e390968007130c05382330e5e37fc0018d711af635445c18db28007000c6dc44c3814e08cc39782d10f7108ce02390331a92000c23f8db9104620b4119881b2ada12142448db31b260b9c6d187db098540ce40d8221090a5a4280ec22f04424e626c3c50b2bdd3526416881b0de620b440d92a51001000e0018291052614649e7400380060a3c1fc83f5032259045eb8d7680074a1415f8d4928c60fe484980091b5635c465d8d7b1aa236cc322805506f6189434580031b0e364c242820d1b01000e4c8899721622214151800300ed1ee69c4822907ea07e450a42ffa066407480b87db203506d60da92d6842b08549f941b18f720bfc0d8535997fa2f7c1ae8bf0a57b0e6495e83071b8718845f4c27d2de12f863ee924296e7076c5b5c0391b850eb663d8c770d522e4a1d3c3ad16d62fc45b983a717d12dae3e88b6b076a0f045f0534f9ec23b841908faca0d3091c2b8815906ee36540cf461f8c3e3e72815c08b272140a6496900ca04706ec834839899cf08941148ce69df31e044a44ec3a0523b0c808902b1df224e481151599b8e45629a5c84507da0d743a8936d14e134b6696854aa693087c116819ea67b05646ca961895af2b7c56b855715b5357e01280190566357a99cd5a123520d4a998c653265718c49e55301863259aa94ac3272ae149e60238adea4cf0634933527786f24dea938c04702a24f1a933c0472dd1495624286f4970304045c0440581121014446899d27ea02dc1db93e28cdb189433692552175028605092aa872b3fac74183951f6d48ce0459233252e49e2630c3171ed5291e0668a470a42568a523c3df18c11e36420878c90030a445234117822e2002926c5472b591efe699924c8f7b1fe490187bf0f7a441a926d41f040548de2669458a46b560421852279f0a) (q (ReplayFast.packedGroup 6 0x241fb83f907f636ac6bd8d51277a362c39a9389056e0ad46d98cdd0c36009418a8d7107520cdc1f543a9858e0fdc1fc83f516ea2ddc1d483ab24651cd61fd83f7277a362c6bd8d8100120afc39a800319ba00dc04587d9039602dc4448893023a268c72982911ae235dc6d98337062e1a2486495dd1b7214346cc47d9852235ec39a80091aee394c6ab8d708e6b0a4c1489396867f36cc14c81d3067e000c16982c1250a394c6d58d7b1b7235c4148842d0e690cfe19f82911b550cfe117822119da36aa137c07f010600aa0e9c26f1a0a36ac1d1800904d20fe419f804703a61f646b882911aee0a4c18c8337197607dc5cf8101156d1f666c083f707ea4e7c9d78d991b72049c31788e51242263c3ec8b6b26fa559a3ecc32707d70a446bb41d3867e34146c08db303a60fac9cf94531b310fae6b88d05067e074c004822f07f20a446bb8319066e2c3c149916a867f500466e426f800636ac66e8e531ae2011c1d18d8100120fe41fa863505224a046d982931aee0afc16588010c5a32ec19b8d51011225cc1378bd50fb22ada137c009000636ac66e8db30c6a394c6b882911aee0cdc94082cb1aa20a4c65d805504de360431684190d160cfc15f808912e600dc65583a306362f746dc80ff0a3e5b741f58da284df09bc71d4bdda2760be470547d984822e7a1f5c00905b2096c1fb83eb07f20fd454a8c0f07060be486c885f0fb2432a5cfc3f907f60fd45cf8bd5152a2f7280bc0cd296132260188c88a01b0c6c9bc50098f024fc27fcc0cd0d1d380e28d828f050a14242908ef11d0e3c9c7f68e031fbe015471f81271cb2076475d4f679d7604047ea4efb9b9a57a272cc0311cb11f7e19487de910701548a3877f11053afe02380969c073a1c7788f991e4e3fb47ef803100aa076c8a381271c05031e063809680eb01543bf80751107457c4a947df8fbe2c82062c8a7029102be44180730016003406280ae9107220c44088c5111a57dc0a34e8f8dde1bb4a4e4e5f883a024496e4b738c5a2dca725c03120d9384631f86852199370616386890116432494b962e921324247eb4d938dc655fc9374d5d806a00c401c8e5e95ef1dfc7924a839e2e218e31494148b07106c2c148058d7a0b7a361c8050d85110e7398f751eee3e0c72180570c86110a311c4351dc2188c8f08ef11dd61dfc21a8ee110c62a0c57b935f1b260b4476c87d10fb63bb40ff83e709020de4772925d12362474858899322561aa43384af790c63bac3118ef10efe1c8476f87dd0e621cb483386030e023ba41058d5d066a3b5410a828f1cc52a0e7788eeb0efe10d477086231d322af45418edf0fba0b1c94e872c950710d47708ef11d3210bc4928893157a218c178935f1b263b64ab787db0866479454193be90c710d47708eeb0c463bc43bf872108323b6c381937911921a3418f831b2c623bb476f8af71d3210bc48d891d1326218c1428ed495ef3b6c381866303fe0a3c142804721d2120457b8e629b2710d477092431dd519ae28a8ef305263bbc27e8ee90a1e3bb4143828f1daa3b7412d86450f023bc43138701130a1a3477289b508ee264c77386e30cd51ffe68487fe93f70224316897308321a2c0e981cd005e49cca1089b913f620dc48d80f9216238ec35e86e9135e086409080532c51361e08f80ec85f70494381944a84df0bec1374cf9ad02232c1884ce7948e1a3a0dac7bb0369324e1138ce6964700cca17411781e6045a44bc61716451a6e34d92209057000c41545a5909a16922a4c8250a910f461e888968beb158c2fa4c278386309a61bc245008e52fa615c571185530561139642939318944e44c0ba1e6555a3fac8250fe92fc60238c14979700ecacb4b838ca659f21cbc839072d2c8e308961e90eb194c9f045ad90ea51b20aec1bd0b5a392c23288230fc605741238d95046d057610f815d01d9007600e95ba96271d04add4ae99b1e38422d2c7c10b492a3642987a92c72522a53ec25323a529361ac8ac6947315bc6a049bd9ab20ae2103c247040d2656acf884b0ff21cf48514929a2be451a38dc71b16dd23fe41e883718f522a6847862104fa0c421d9cb131d7e3b140eb8efa85370a6c1d983868cb74bac28781a488a3153c2a6865b08a121de74281011fa5216612391c08f731ee441f884118811ee6639884718891cce62084c918851c6e55d80ad16291b1e1238bca8bc700d42188925114e15f400881468b9f015409844718c5211c22bdc00b13bd130e3c4916488e352f44ef43c7a52e42ea1d6c2d5278101ee105921b247601ea1cdc101286d0e66113821f04050e4e001815924cd020661b8080857715ec64941fb8b322ba20f8d627097d079ea6496c30d01071e78b80551ce902f6b708b2314f9025e05e92810c1e071c8748097008649c415d41c7838e064c0fd81c703ce07c40f480bd2502000c6fb80630d8e38a20fdc191038f079c0e380bf2325071e0f381f1008602fc80681e7017a4a140fd81f90c8e071c804837120462bcc7c941e7838e02f494086110c1a526c34792850006010c98d92db2832024c04c9267104e24a41c981e70732440ca34839b0fa2290c7f48e811f4a487c7f2439b8f4e0fa45b6904f202a2ca20f3c043017a4a1434792810c22000c9e3926728324b6c04c931b0126209c49483930c1a526c28384870b7a) (ReplayFast.packedGroup 6 0x376c39a802a8ab3116c0238559012e34a22accdbb0c5e57c44b68cf488b736ec2d28a5f0aba33f467b8cb11a9a57c44cf89670072249c869845b19de0a1c66a8e5719a633ac2ac90d719f5351623d8e2092df18bc4b74ccb887e325e86d88e4990336ec3178431124225b452f89312be238f47108e0f001e39124cfcdbb0c5e157467e8cf712df48d4af84969807224c24adc5cb0b8e510cac74931a8ce116a2d2ca5f0aba121c66f455d94be36ec6da862b0aba00dc8e58431126224844b695f10b4a386c23c8e3c8b4b36ec6da855d006e18ac218892112da57c44ae891b124e16944ad84790b96171c2ad8e4492b7003c23c8e0f087e395c66582871a89169631589311b1915766da8dbb0b96171c77f85a5190211dc2418e210fb657c44b4896d12de256c4cf89bb1bda358464b84fd1c3a356c711855d0f060a446ea4d5b8efe4e843988dc9065235cc6f14c979dfe169423b8c810a163452640c5a51dfe36d46dd8c811c3657cc4a5896b2be2120c7104c8188ee169677f8dbb1b6a37ac6f88eff1bd636d40538dbb0b9a172c72f8df90fb657c44b6899f1bda356c64b92370b4a11942748c80992f325c2328e8f89d231fa64bc0a30d3a17242e585c72366323464b917f25d1397e77f8e8e9be337c46a68e5e9dff36ec6da8d83090617349fd893712da57d2747c4791bd5395e2e685cb293138de04585cd0b92578472b413d9b76172c2e394431c6d003e2a284a7089e31fc09e85ef001d397e23c8df88ab3172c2e3877f0ab25104a7847378b96171c39b4e578b92171caf249a98c5e38dc89e891d0c0626a2702ce37087b436c21e47378e6e38da21fc5cd0b9610fa050c09d014133160dd83cf04091f3e702844d198a06ec3e74e53895e3812719ca7129c634da715c24722f2479a56ac24115a9385e42b86f2956f020c03f8ab69c0b003c2274dff84762caa507d6af141d374612985b48fff4a6c33087fe9b732aec5f58bfb25622fca6d9cef30f023bba6d5d6530bf9000e0018e8e9b47000c8144d998006385a050c003014135660018d589b17000c77f4d8180064932696c0031a5935ee00191689a87000c6a144d1800613425f6c00317d9027e001809e8ba7000c2e946db80061b6a258c003096135de00196e68aa3000c2a84d7180065b920f7c00303dd355e00192b28ed7000c3b5469780061a5a0f6c00303d91a5600186948d33000c34c4d51800655a23f8c0030fe12d760018b5c9a67000ca134d1b80064f0a615c0031855341600194328feb000c3fa4cf180064c7a676c0032555018e0018062846b000c11a411980060462007c003001d338e0018d1a8e33000c38c4cdd800633c266cc00319c5333e0018cce9993000c6644cc78006331a662c0031989330e0018cc2997b000c8624cbb800632f25fac00317e9271600189c4925b000c49648e180062382461c0031185209e001882681fb000c07e46f180061bc211bc003046d32ae264954e99174c542749582981f000c87088c30e292f760018c8b004a5aea5cfcb9f1721096612c856f0b692f5669993b8974f08b4a984b9f815a2d0a592c5c105822bea53bca7706de1fb414495b894ef15c41b7943b0e8651ca429d06907d11d7e5928a768ae70dbc3af88532d4615cc12992b50a3e1e9253bcafb1cae29da18fc31d063e3bca51cc01914712dde142826304c20fda33ec7a90cfa38aa5bac0031ab255a255bc003048e4a8a51cc0252c8926f600181a1010655a24d1c25314712626719910e8a7f166429f486786ee41ba416c01b060a316a414c003197a196414b4823824a0c645b5481b974e2e8a311c6231ddd1f6612993228f474ef423d82d28c47188c7794735823e4a52397c2472141178e0ec85e28d2700ac15682668b1f089c255858e8bef38d413d82ae885b1dfc77943bf8c86104a061c0c316de2fac1df8b1487f7000c4de43f980fe066a1fbc2a7276d0fd636688752d390fae023936a855f0abc156951087570fcc4c442158c8a08521d4c5b3099a17da19fc07f0106371a119c42d04650c567e98f7b1fae342c77342b79d0e3fc47fa8fdf248e3bc2117c0d7128508a63c08ef28443022c34492dc83a71a4c72f414983b2052202cc41d0116219a004c477097d000e0048d77052236ac02c8db90c4e000c34782bf051e32ec31d8823105a206c41483f503a644a41658db319ba354401782211b4637443ed81cb23e90886001850f0a3a4e320e9c059001235dc147882307ee206c1fa8d7b03a6533452441d38006088411481d30a2e143c10241d3845e368202cc0091aee0a3c00185150a424e32004c00900b23412004c003001236ac1498357203901660048dab05263362004c3f707f200246b893950cc600246b88e531a0a0d5c15b400980060024290866306ae36e43d187812d81002633183570006206c4148d052b0e00246858db880130d5c001822f04420162001c00907ee0fe40e9833f1aee0c543978cdd1ae2000c6ff83371a0a354418c82311b72518c6bd837b17a50c560e980091b020c5419f8d7703a6198c1fc83f507522f5c0c8964087530cfc6bb83a91b724ebc6b881d31b0218a46828319233d0ea66c08037067e35dc0e9862900123814a1e42b7856e36e219fc28f0012074c6c083158c522d3c65d42b78f46342a15ac04709b5074e19f81d31b02)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x140914385800a0e121ebc0052995099600293728433001445d4203800a22e20fcc005043107ce002887083d7001445b41df800a20420dcc005131905d6002898682af1fcc3f786f082ab05540a8944f0b86091c0a8815507ba169c0e592850c72339c94385590406134ca60826728e60e8c1eb87f30fde0d5c1b5837705220a1411381b90aaa13fc00b802d1c4e558c4ca815709a223ec6158615082e124cb4584c1092a56dc0ef90e721be36f4333956100ee15e430f41578a2a418c20b4151848e291c1ef85c3019a566ca9e915705a612440a8815713124ef20aad5a30b86055422883dd0fa2072c0ba864709c6339c1eb825517ae3dd47c38edd1a023d720bac15508a2191c8bf83d70ab223443089231062605d4a8f916a82ab055422880470b4e1084323917f07ae07e4940861128f248c4940860d0c6a07cc0f58cc309b64dac7e98f7b1fae3d9498e8f1c83f3191c0f981eb07ae07e40aa845119ce4a04132945b092612443068c9d09562fd4983892d1bed116e9488c5a8843212c73c845a840b05642ac4155840a091c2e183df04c210840aa8988840b170c2288d2f040a0ba41758277045a03ac1438cb2840b11442e182050c8e091c0ac87bf254e1562102c2470b8606ec94f83d7056613d410290891c51156612382031b12089c55b917289eb1f0c68744e390921ef2269cd89048e06741018227156d116ea6c86f288a3339c0ac87d10396568c60883d708b60a44147811b06d60954a9288c72716587422886e30066272222dcc1107ae568c6738285051e05641ab83dd0b4e072c26084d309c615541b5825508b5138e2e18159051e5622269cc1107ae170c673828f02b20f742d380cb03da484c2aa84c1050a0a3c1ab81cb0a56430422d446380aa4eea22dce072716529c9a8934e88a33b847d68f61269e392a21fd02b100507e60fc8d48887b190c78d429f8f9237320dec451089d05ee3188cc70c41003e329817b2c35001600780050ab2360a06fd4812a55003e0078a5f1b6a10fc23d8d0712d23632002c005001e292c2428df4800b06f46d6829101be00140a1828d8aaa068209ed185228d037e14980df037a297206fc293001e001406f803908f604f40dec00501be00e421e413d9c4624c472a40df9b0600140078485001e122452d85cd08fe0a3452c8a5728c20a7caf14005801e00140de845b000b04f4002850d1a0d00162e485cb0b8e10fc68e80df0ab60014271895881bf172c2e3855b0b92172c4ac895d128e248406f84e0887b18a42e585c7087910fe75f800e887b510c218409581260254676428d827a003c2428462837b34342428a6481bf17fc218400f81be297c23c81bd001e0a342a6873503790a3652f855d0379003e66f862f0b92171c6d2828d087a07642ce896712da251c49095e3085e037c52f8e13001e390221eca5f01be134c3178d112cae10fc67f8d290b9e32d2146ccdf0c5e134c21e84f51a4e34a4217828d123513d666f862f006e17342e485cb0b8e07642ce896712e225b449388a7124249042fd8d53088910fe52f81bd01be129c2b19340851b249c21f8e57196a0a3467f443d8c5e18a466f8037087a10c206fccdf01be33cc869891b152618ba06fc4f509a618bc66f85c90b8e388468a81d90b3a25b406f44f58b6606f62e485c718d216a42d284d90dba06f42698a5f0c5e337c2e685c90b96171c2678b4b15c602b427a85f5085e5b7c48d8605128e138468e81d91c7917d62d28a5f099e3a3a2d2c04714be18bc21484db08ca124227ac4d319be34a40ec8e4e837b16fc0de862f085217242e3849108ca31a20dec1bd0b92171c2e68c8309a6297c23c94c0837b17242e385cd190606f463f85b12ba1134e26990730279134e52f813d0a1a13d426984a713b1134e52f813d0a1a146426984f5056a58548ea454d8bea20542d2454b8a9654ec2a644f589ea1cd652f85cd0b96133462944f58b92172c2e38c7f08ca3232269ca5f09ea134c39a846518fd1cd626a8a5e89eb297c26a813d0a32143439a8a5f0b9a17242e384cf19061f2439b863109ea194c69647378b8e173452f84cf027a143439a85c919064d3461a87c90a32232c60f87371b9a567c6454737827a17342e387430e8a3004642963b190d134e2e685c90b96171c64684d318f91cd623c8a5e8c5f337c09e8d830a4218bc532813d0b92171c28d850914b6579c528462f827a148424184770a1218bc2e485c71c423454af38e1a8c5f33cc49b894d1a0e38dcaf18e3c8b4b204c645455d8b9a17242668c548ab3145409e44638a12294222dcd830a4204f609e855d08b633f452f8dbb090611dc67b95df19dd116e09e848514bd04f62d2845b027a00cc4cf8047012e169422d813d0066267c0238a5f1b7617242e385590c5e256c66590d3128e57cc23d8c8111ca3894727892108c625b46b6859d039643a2317c45b027a00cc6dd862f29d115666dd8d2312de34a222dc5a514be157422d8dba827b169452f855d1b7604f422dcce91c0237e4aef847b1bd504f622d80470b4a04f42ac80971a4515662d28e4f14be00e44988d44827b116c6dd8559007225bc6668735027a392239acdbb007225bc39a8e55051a352c0a187371c26325c72b47378b4a33942954735807636ec01c896f0e6e38147248e1300c206140cc81951992) (ReplayFast.packedGroup 6 0x534001824702b2365414a40039002000c84f884b00d20466149842280d3147429087f88007053433d923d100219dc33f8547052601a437786ed08ee120c2678119089a154430d80032bae0a440d091271b1e425cb2d83e514920fd61198f73017a4d62034c5470cf601a436694e12a1d01a633b854707ea113403488010526053437b854f0a1657521fac8010a8e0a4c0a6867b29a619dc2a983f5259a2e0c23f847d08ca241414896f1247a19fc26c8ca3158a3e022a9c795150a1b442338e19242658122a3c293029a19ec40094d30cee19fc21182890a16012c29081532d5238e41489127238a151c24286ef0dda11dc8b895d7059608cc4348d768a8f151c10e85528a8f053421188010a165aa4148804b0a3a534c33f84d9034631242a345538846200433f814d29a6142cb54851d0512136410f806d1c320714482854795ae025c6514423829a5752182c20b0a4d0a2e070844083f706245ba4119844a0874116830502310536400814d052607ec287828b090a11dc41884fd0a2e0a2428a84231dda3f1475b8f231fb63fbc7db80311031108e7338e611d263a5c74a8e6b08463a42145c50f029a145c149828b0a2a13f47418289052211fc7768fc51e463f6c7f78f81083a049c19392c701223d14166868e85170a4c0a6850f0cf619fc33b82910512328c26c8f81247a170a0fdc50f1fda05360a684851532154c0a6828b03f616443908e791ff21214347923d0cf619fc33b829105120b447ea8e0d2b0a2fc480d428b829a11fc242854683f7154c3ed814d0b22121405387211cf207ec2aa867f18f6317454c8c75107e5a9ca6e414d89fa154c0fd814d05163d9c2e482930ab2172c19382912271172e09387010062274c45289ba8ab305340fd828b1d6604047e6428b8aa617242c887211cf2145c2aa84c108ee135427e828b0522164491e85591d663f7c7e081d90fb637045ab954f16710a2e2a984d50cee19ec2c884fd08ee45f426787211cf2145c14985cb0a5e113448284371b122164363949305165b4a2e5c5c9024e154c380814d09aa19dc33d859109fa11dc8be80310e4239e433f84e512a2229c2e58b290296051c3958567191e32422e5c03127b1172627e85910aa61c8473c85170cf619dc2e5847f0b91172e2c885530e4239e40a681fb0a2e19ec33b95b508ee17268be8ee91de2438c77245538a2e154c28a8ef28aa705340fd851509fa154c2e48485051200c475e8fe11f963ca40ec841f024e022c12d8055195d17260fd814d0a2a154c33b867b0b22136427e917d1fae4d842a396031bad154e23f84771211053614985170a2a154c0a68e628aa70a4c744414dabfa0a4c0a6847f09fa3a1c14886dd1cfe30a44cc89470e02293c2e283271d1905361498e870a2a0a4c72d814d09fa39fa0a6c5171cc60a440a6868f0aa63a222e3cc0511124e8a2a9c2bf006a07643ed862b12720c9c8fa8e8b059639ba0a6c127006a07640a691231376525c74441fb8a2a0a4c0fd8e870aa60a4c0fd87db1d11154e26c85911cf22b820fdc5530a2a0a24148867b0cfe19dc2b781fb247a171a0fdc4d90b22145473c829109fa145c33d8677090a11dc8be81fb0ab21e722e3c4d926de170e7068ac48aa713642c885151cf20a2414884fd0a2e19fc57a89ef0b861a3c56185c7057e0ff42a9835f20363cac8168efd05960b4402a812700623d447058ec68b8713642c885151cf219fc57a82910a2e57f426c86dd156217f44d08ac31122419c16885c306be171e91e8ad28b873a9c43c8edc8aa70e8cacd898a8a8f159c1fa41fb83f62bac2ca8aee88df154c2578ba688ab12ac07a434bacae12421a3c2531b4d0c16267960483ef2ff458e85571631038618281f70fee149402380e0860b011c07081f7060a0f54a3d8a28860b18e40fb928128e642120fbc0470e260c141ea81f706250c1638987f728c603842488347060a1fcc3f78639250251cc2e3834b2e0617bc26d434b9002428a1a3c0e128c65a0a182c0470e260c440fbc01b03ed09662a3876a83ef1d1438987ef0fe61fdca3180e1092211542e3849303ee34642e441f78e2651bc3fb84ff10ca518c07084910fde1fcc22a85c728b2172c249815502ae3c2c1a3830503ee136c12c85ef06960f820fbc1f7032a43746bd43058fee518c07084910fe611543f78f0b08de055c1a3871328de171c2e58493060a00ac2e481f7032a238222ad39507aa453a1a5d10d17b9038628a87130b9a0c3c2fa815701c20c4c00d863704ce0b2c2e191a881c31fcc38985cd061e1fbc31b85f502ae1d9c1a58cbf1a86430446585ff0bf60c4c09b80210fee515ca3d815508aa0db40cf81a104a2136c9b5821f00de0f845738fcf1c721ee456b860520e23764b8880e1188228244f4460598ca30f4629835f140117d62fd87130b9a0c4c01287f728ae17d22ffc5fb0c6e1fcc3f78741199d17ee38985cd0c6e1fcc3f781551a32055c18787670bf6497c23b82cb2b8d17ee91e83e08beb18dca318d3f1afa172424745cf83b23b9a2e6c3d50d1d172e3f987ef0cb20d2c34a87148b930db426d45c79a7e119c78545c388ce4e6a2d2d0a727bd15e606b8ad48abb05641d5d16d0cba4be455b4005800a0eaa2adc00513f513d6002934a88a300148a44421800a4a821a2c00506890f7600290d88247)) (q (ReplayFast.packedGroup 6 0x124a2b2cfcd0e020be473e85170a1e3b9c7e88031024e15941488f7b064e052c89189bb13a63f522b2c2f91cfa145c77380310a1e3f443908fcd1fa619fc313856519c238fc7c745659fa23b9c2e7883e88b714847d042f983320be2208c2871e390be67bd81911dce0be4143841085f306441898ee6854739f47d086631c86246c85885651dce012417c8f650266223c7bd93c91e3a18247eb92850c721c4c849947b057e17dc3fa907b04f6116c1bc88a91e7e021c34182a28c13390c9e48f1d123a264c490895d131e18a443490090f023f3c3798fb085f33e8473e82f910e63dea17cc5651dce3e8473e8e431236251c314803327923c7417c88571fae14642868fcf1f9a130c9bf856d1f610be67d08e432792097c48d90b1006610646c8831b062e3f5c7c792850dee518c15f8fd51e7e3ac423891e50c1210cc71d80a901fe03e440282f9035a217c46e805303f115967d085651eca21e40928f7b06324b9a2b2c1431f4239f47218925110e229c3148033111e3dec9e48d2b00ee3c747d8800d230a4b3494a861d06463f5c7c7871328c603842e786ef1fa214142b28cf8911f21cc7d048799f4239f41428875a6a23c72439ce43124a221c0198285285e3c72438d4631f1d21a63c089491032144c7e848659f4221947738f7b0c52011c0c88287012e3f3c78e8eb1006e2002432cf7b0e42198c3f68d0a8823104478e48578f0226a2428c8731c8520fe41f8fd702863f444288f8f0412191c3ef48519fa23f5c758803509261a3c1488819057e0b2c7e98fd50c4a47d479f483f8a22145424948358c521872418cfd705223e847e68127252a3dea408c6350e23194c28146f38abe15b629792cc88233d9418c8125066e104473e803107664d72208c2931fa63d942088f65066e0c642b68fcf0f120d8447c88fd1e06448c8c282728adb198c1ab8269052e1444180c28f1ef60a4c7e982871e3a3d9420886391fa20cdc18c814328e620441808a7917be15b45ed85990b262c3c5ec80cd0de61454a0443019e3a3dec7b28337024a0c645fe93c50e8e1e241a786fd0e223f3c5ef83011f9a145447393eb1f42448c2cb8a2c90233c747bd8f65066e0c643a08bfd0f123f3c28a8fa109fe3f34aee8ddf11cd10461188fd686270a4c1478143050e00fc18981370fda0c5209bcfd11ef618e409b844102aa03847c7832303b62c52189c2871e3a0a4c7e9828f1ef6050c189841106290c4e1438f1d05263f4c1478f7b062610462888fd50a3618947e78fa100722002189c76d05263f4c1478f7b1fae1e9c313832709f63f3409389571376448c4088fa10072052a09bcfd102861c4c8a7883106463e3ca3182cb1d62173c7ea8f3f006a234c1bc8313061e04dc2084831a29e0afc7e881430e8220c4a3182cb1d62173c7ea8f3f006a47949c78fa1111e142446293d11f9920c67e881432b363e3c8b78fd490331f6c7ea481189fa143c28a8fcd1fa23f5c38083271bfa26cc4dd8947224617144678fbf08fe3ac2400d387257e14da3e4cd991c311efe0b893468f7b1ef43df9019063240023dfc31d064652cc7fd47bd9dba3b7c18b94b31de91e860128d5f06251e7e9928c768f3b1d4c9ef476b864a0c8c7794767805e18945c047438e961ebc391883502ea270239bc6ff16911cd67b981db1f011c762ad91e48def0b2c942454d8b4215322e7c5cf1d611bce1238d95033e0a3c99e46ef9dce0c9c18c8fd729663d92376c6150c1e140a368c1730ace49d2364ccbb0a051b1e1058b7e837b12bc0de4681acce3faa33fcee71ef63f4c73e8fd7248e3f3233dc79f2b21074e12e81d28cef215c830462f806a00c472e450380061a020bbc4b705ce21d40bb80ec881b18cca89920d0d010ece781811d19824c4a075c0eb1c324d220ebc43f29a2075c1d98f7b05261bd47c28f830dc62d0a0ebd4d1052610fc76e847d0b7a16cc28d85031d863a9c37a8f7303ae4cdc2069584887f10fc7c38483090a11dc7538f791dba14247c085c7806a07647be81272bfa171a21fc7212bfa11dc2428f871dba10fc7639021006a120c317903103b24e8c447898f052613f481a902f27423ff409f871d155a0c441439494887f120c7c3862b090a3b747538f811ef200d40ec843e8ceb00d49d1462f8c5e3df221fc7db087d18be3178f848cbb00d40ec85c68c5f3b74afe8f810c561c043ed862f1d82200c4a785c48c5f1f6c3158127006a07648fa89390d1e18bc602900f05963d3a317c88927463de230fd33b2781181646f81b88bff4f4c9fc45fb808e2aba2fac60d0c2a2fa22e6c0032655172e1258cc4804f009cb1145c98cb64daa2e1cff50f023fc22bccf911ebe24ac7c945598a2e14843d245538006523ca81899484074adc101455180061bd22a3c21b143914e612881710a71134e5a8932c803b134c00e844c89a700741bb915c803b550400180cd09aa121c260844d10a21bcc3d085550cea567c364801d247a561409d82d10179113633a88510de61b2487f405d80ba12fa0a6cbbd0af22b6a08cd10d2a21000e4008003029a1b7422684851fce3ad408c850b0a3a148423b8fd91fc63fa4aeb8fc30aee1f6c15f808b1b5511360a6842309b205341498003247a19ec33b867f05120a4404b8d691c1a2b147bf44238526575214ac15909a501a608f826e8007) (q (ReplayFast.packedGroup 6 0xfe60b783f8903b00ccb36458384b6160a40cc81d103121e63a08ed0905b009441648758436324a25cc4d9097117d61b585f48a9b158c2a646998d321882439c0ad0476461a438c591189121a66568c4a90cb18a4a0b48578c524602202c2c523e90b0e16184048d3f0e8c34f483f8bae5c42418c3fd181520861b58dc2903320546c04801806650823fac84924051ef6a7b8c708e27429c8cd42a385462b7a30dc61b0e2654223bdd5551d4d1d5e260936b08ca1d5c21a848a8eaf11943f1873f2df210dc245474397d62aec5fc913f17f51bce3bd90c3042247ac4bb46918d223ad21f1c3e302aa0f82341c3cd26a507a606680bf1146091c0f492711b4519fe5fe8c4507762d1233acabb0c0f293456640e993ce1324072c0e501d115a62b48bab15a22ff22b4cba917460d6c5d940e998262fbc1ad8c4c81cb03a407244f389b613ca29ec3951f4d13ce9b5800089d7015c09844e388ce12fa08ac11507d1134e5b683e900b90c0618084da89731b3c36694aa8227007c00b8113008e511c47044459ef24ed479a43f58e862302189cb95171e14fc5c242bb8e8216f427142179942116a103c83b2c222a220ebc1ad26090176147805c818f130437a936a80bb075c28b850f0a2a0a4c063805d0dea457421f82090c8e17047cb8f9b017a181a02ec1d70a2e017402385150a1e13f4063856f09b64dac10340c7808e075c28a805d0526121437a80c71f2e3dcc7cd878109a5081e76f904b1d9215a48249011208a411c3ed862b064e374a0ebc0470526075c3d3851b2d46017414981d7040e136c9aa941a840f017414981d70f4e146cafc8001008e4daca03941a83af075c03f8047013e025c41041d783ae1214a688483052617045a281f78cfe3e4a0ebc00100ba0a4c37a8a9907d5017602e82931f2d01760eb84851f323aa40eb84771f1a18940eb828f050e12542418f950cc6107434493fb127642ac4498f1704b6191445e86fd057601743f685210d1e3b7caca82bf0ce901760eb804103ee11dc02e828f26a60a1c24184851f2a081c26684cf120a21743f1897f10122074a38821685771f44afe90b8842f075c02081f708ee01741479353090612147ca8207099a24143f188092b4a336428483f483ef075c24a8825102e12b4254903b086a121469f8483099a1bf444b94c305260a1c147958703ee1a0c48290571d9640f48208f2d0c4a190c34493fb04b649ea0fbc6fd2076416c766904320aa40fc797868927f6096c325805b126642ac10b88bd088a18ac297905d0a2a14843de905129a23c040fb41d783ae0aec189853d086a010423f84891a7e492c379852709e613ac07684b88de711fc92588250a16589cb4781330cae2f2a29ec1d7091211fc15d84fd0626145c0cc83ab1532207c2c3853d1ee50c4e15d81d700821bcc28b84fd1dbe11fc51b82e71532089c0cc970d0aa20c4c83390b28de7075c23f82e7051e088a15dc50903ae11fc020851b2496569428a8a9905260a3c37a908d1f2a1a3c06682bb0446351c17341d7851e18ec02086f30a36123c234828708ce544428485151df6119429081d729a22a6439082930dea42349a98f9505762dc42e089e716b22c7c5a68ca916691bce14786f30a2e414ca6881d708ca15bc29ec5171dbe13f4287959d05261bd41438293211a0aec82a90591e5a413419387810a791bce14986f5051e0a4c80a87a7211a31da377c04718a11a0e0ac94d08a7b1c04322853c8cff3dcc3c48f968c1346a4b8445fd8e265c1a2e7d6690ead15969e4958e88b718c4281405d80c20172208c03f0092068218ac4db08d212fa180c0ed00110a8e63d8c73168a466463b403b834237ec01d88a28447493c9a441378fc6235a000c223018e04dc0008273850a0682111c1371cfa000477382231fae09cc2848fcd024e146c7e88f1d00aa39640ed88710b9d04de139804104463f5c28d80011dce0a1c1478137060109ce13982930c1109ce30480011dce3e8401c80c71f9e3f4c314828f1ef6200420842238e42000477380c71f9e088c73e827305220a147e988831e3909ce06380010e420684111c001018e0a4c14787a706290006151863b25020afc2b2845b1e3a3f541398fd7000239f40638fcf1b22142c28e8fcd1fa21c0440c868d136626d44db89271e06264c4ce8d971f62254c7e982910ca63dec28189d10bfa180434186870d0a4c4c111833b10660f722b2c2731fae031c7e787830efe15947bd445b854618ec1398fd71faa031c7e782851ef61e0c14487a725022ff41928f8f22b60b4437742a384e63f5c0008e7d1f42563c15189251fa6221c591887a84e7000473e8fd504e63f4c1448f1d00aa14840988fa084e709cc22d4221805e18941104273800210a41514001818e3f3c1498fd3031e3dec33f82871e3a1bcc7d0925713223c0c3fa800104e60cd419b90931ec91fd60638fcf031e3dec1438f1d05263f4c3798fa124ae265c49191191fa91bce290867f831e3dec1498fd31faa031c7e78fd70efe19fc1928f8f10ca456c71f86ef9e7e3ac4a9f850b08fa3f345678fd08cff031c7e782931fa63f5c3bf8357140d0be63d39318818f031c17c86098c1239f2063c4fd05f239f40638fd70a2a18261518fd31f420a2443a456585223f4a063c72105f215941518fd310623b9c289949b018e) (ReplayFast.packedGroup 6 0x17244388fd08be3146c28a865b2bf217c42f98db723ee204c10d94b312e321243c9839c92df308c74e4969ac62259e193831b1db52586adf8c7292b702f42e08b2092633bbc9c28ee292573dd47c196cd1eed23d67538f8103b2489a424c3e51255208606685bf04091f9e15387cc802f005c00f802100fe4714a7f403d831200f40c781911b3212ac6a847a590921e923d1c29126a51e763ab89048f370554b1e87e7278e503a3c6d097269235aa3c5ca2305d11d7e14981a08d2b1a54839469783f2237440245af8f8216ba33ec6790f2e1e6414881570d2e19f2318c7471492186e387839c8b9b44bca7f8c4f028116ee3c693dd235903a60748ac487670264afd41578ade000c023815704f3125427941578766000c998879b008e13cc31894c902ae1b4c28c8291052636ba0abc5cd008e000c2798279266213fc717879b0a32195428886ed0a2a15540ab8491092653442e0861b16aa2d645558b0b140a0afc3ce87a287670ecc053829302ae0a4400180470a221454248849309b6119499884ab0c621e6ca6483150b9a194428c86550dda1554390866329a2186c1309013189e59440cd82390f162ae42dd8acc8c37186c59243b391ea173432884ff00064cc43cd8519008e144431894c929da1bb428a85550e42198c260936b1c3e1d7cb05960d182a087c116882102ae24c4513829303360d5c2dd83b3154a2b345648a3e91eb23d4149895a8f172b14072878b13cd256e02380030a22145422b86310f365324998848b09b612fc1168519043e0a440cd493192625944145814091eb23d427f85190a2214547e08f9f1f8a3b947e481270c5a00e42188925114e051c0ed81571f1923d62e680032662146432a8515000211ec75d8eab157a3a84756962522311e46611960a8b771e442dd89c7187e3104598897d11e920f635e883d0dd11976093865c92b3195431a850292af076420249398c4a4b52499d2c909e51e968bf87a492630dc4137819a8de71bccb56492f80aa0372496cb0d160909e613c92f287c31bac90583e09257292402e48fd924e434c47e93f92a5e39ea47ecfaf276a3cea47dd6d1272523c603084d08e2318cc38843f982b2091c1fc919701064282473c4c721ed23860ac958882f705ec3cc845a8137026c05184be91af4e9c8938d32919f011c27948bbab8231ca45cc7a70002290c3cfc79f15bd103e409840e916f011c85948a5832a35641374841a166000201dc159048e45e401d42c9a6ee4bcc17482c909b6205caa4482384164304a4a95048eb359546cb47198fee58cc57f46d78446582a25bc47f090a12da369c4bd08f612fa209c4130e3103be420835f255903ae2b886d3244a03bc07546d38da6135c36b90fe8e3f0f34a5246f38b321bca389c1f9120d1926ab58e8489731d6438f4413861a12e45f642d9a6a23c9216bc28f26a61c4c16582d1051e58f420a9151007e094490e807f10260b5c16c802b21f2208c23e850f0a3a23dc0cf42d9804a2e1c28784fd2346208a16bc713050e487440a911d1066349416582d1051e105414982bf1fea01bc7f98f871d7a3ca47d68f4b006e19142098fe903223bcc345862d083200d412d842f23ca10cca10891b124a247c0ec90b11126267471d93bf0d660b6416b918d07ae0cec3248a9718411c4e14987131fe60a4c1478a43050e3ca43228c090d1e3eb2389c28f0e264d4a411c9051fdd1c4e1478415050e15541498ff500de011c0c88185032a47f4779881513ca202c27992f3114a208cb2f8b9118a22abc5b18b8f0e264f7a411c28f1f0e0254afd81cb079e1a3c12a8fad10463dc2452c3fb0c1e51ca08cd2d1055204620fdc03d02fe07ea368c7610da1228e35e9552911f4b64a3042f98aaa1c843c182f88c271ed4309487b8b7e172a1a3d127238a0d1a425d0d112c248123afc5a92c11193e05580dc82af1e6c2e68ca10ca2193c0ab46b58aaa4cf2356c7db1f4d0ece8598e06863f0ca476d419d863e5932064c159048e067471580c929cd0e9e9938fac84635b1427941ed894e12420a4c9bb2246052209dc125066e0eca07ac7db2b990076aa0804509b203d4118801d0d6a033c98d848709aa212cacf88f125de0fa41cf875f2b51007607a954111e2567ca27815509b208c423d81ed012e1b74243887b051e0a1400e92f9017a0bb465c932f074e3e647c48e650e2e1ab200ec87b050a0d5ca2781ed0462550407a88f11c2e055400e84c10dba0e8c90a85551c0e04ec4478ff31e52218c7d6488fa8be1cac93e8c7290f708c424380f52a8223c49aa944f09b211ec00e81ed012e1b7443d8f751ef23e1476e8f811f0e00e434496e290f702fc02284d9012e032cb77951f17ad1b3e0158277221d08c6aa086f483eb3ea47708fad1e3208c47b041edaa82495207ad54124aa550437a944f103e03d436794cf03da4cbc0aa928d2a82136404b86dd003a0e9c76f8f971f363e246858f73050a2a0a0f6d44f01ea539440f86cf299e011426c931b073e033c04c9541295a1bd44ff8487167d03d643d95411096567c05f81f50d9e533c366804509b2025c91e80cb03da03d425c82671c8e5c0c916487b909648f41f4484baa82567c37a884b291e54cca3184871a5d0ee61dd83b915f5186e26d92f3125d1156308861a83af0ebc0eb411182221152117c4c9045d)))) (q (q (ReplayFast.packedGroup 6 0x11c0df42dfa5e613ca0dfd54709e504665eb8357023206fc13ecbaf17820d7c5d241bf80064b4c8d3411988de11643dc8bd702e209f426c835701ae046419581bf0482471c16f806f213a42944bd891321320e8c18381590b7e0eaa183cb45167a2d042ab8a8685bf11bc22c87b902320cac06b835709b209f45eb8171037e471c6688b4506be2c520dfc7b9188a30f462085570486179c4bd90a50212041c0378cd1206d0466195846f08b21ee45eb827d00060d5c08c8c45187a31042ab82430bce4d544ba89e5221609a48e881bf1875046623782d508b21ee45eb817100060d5c580935505be547c0019355246227940bc817119a2561408782631186046216fc00326aa2794134923102f2567c130824101ae0b542fa817124524bfc0538915121a2264885810905be0b6c03786b705323344a4782d304c60f94416830711525adc015446f89b23fda22cc003295909f65eb8357292a09f43b49701000613642378459188a2ebc62081bf159a52541348de918762ba48e8855511ba25f4a57446f8cee50aa22cc0030dea11441ab8bd708b2000c237855509a6523c3668d8f1b09134e22895852a9e2a8a237cbd706ae133c5744459a92a09f413d817d0ed23d5c0ac824719a2067c0418ab7000206dc237813f04de0254b4b4451808e584c195879f06be42ca19cc04715750cae2608550860b212c636422381564b120f8c0032cc5078e42684cd241d06fe26785508357035c0dc845111be0ce43834177837e33b20b7d51b2611017e4988ee300be3b520a7c0470d6200041bb85712cd2053c9b582230979017e867946c808300941238251043608e442096a3008e050c025818b031a14843d384d713ee198c28581530f4a15ac2c580410982136c18092cd120a017cac9816f15b631046388845152a2a740d792f3178d05be5548b5716662d4c5078a9515f62624584405f94d617944bb8981220a245c02f8aa52b0a4bfc598405f80be56148689559187d017eac284de808300940c5818d0a4221043d386330a1615ac023804b0f4a054c26b81890286091c128821f2d4600045a890b32b0a1e74b7682e728d611fc966804f2b7205dc1789281057e5bd474180410cea3b12020c2510472011c01780711102223405980b50356078c45788ed0cea0caa012c377060a2104b518047004a136c23b80410ae214843d386330a16493c2b588e303e1010601288412d46011c23b848509b60c142b8819f03424d2422c805f0a9201044b88d5111ee1d0433e8867226e2154269884915fe4fb2012c025009601042b881a0804b2104b51895b0ae200940b78825102e15641498d1e82df05bc3af4025804a00845c3495b8ae21e9c29080c703410c161bb83050266012c42096a3008e15c4290850b0f4e135c2b5816f0602238e32988d682df012c023800105264dac0d1816f28d50c1642088e30ae24ad44ad830492e3068414987a692b74ad4b1948e38ae20ddc9a4484186ee15c428e884090e3120c000484183420a4c28d87a68fdb1554a7b84e91df508064d1909523a906ee15383d3037647c481182008fcb16442aa877d819a0a523b8cc4718f61be493e476b8c2e1954a24476587ca292476f46d7961a206a336d2cf0bb519ae47a8edc85df0f54177431386262bea32dc7e5077a488a2f9cd8f2759137e8f48c4688373d645c740a59b360292181c2bf2a160e3c8aa412d825a0c0a0d9c6890c86106c31288c100ae106c869885f09be06cc23044b98c66140a1eec0c7052d05de388800f24c2135c0bb84670972441a033c3370f060c6c471806686131dc43be878107b90bfe0ad9290855f04fc1374119905a22a2063c0c70ae217c2063c2930dea17c428b80c70232017402382af0ed62a6442042af8be21a3c287829309fa0abc06382bf051e0c2423f82ff1efa3e147c08f351ef2202c4e543098d1e0abc16941198be2143cb30863b0be2013434782d120a6011c05085f3050e0a3c13781950cb619ac8c196f102320c2454584671af519ae07480008cb71a3c16885f10a1e145c15780c7051e0a4c76e90eb1f0a3cd4753939d101600d420245f3808e0a3c2f8868f22a258f432d850f018e0b5c000879d216617cc1938f808be7145c33545f185260a3c06385f1008e2a6445c45f185261bd22c2cff3064e3bba268d06712b50abe34782cb00ba0b34063828f26a60abc28b94d12b3a5612157c68f05960a3c01d9353018e0a4c3f6805d2b3a290c59b40c78be60a1c2f885090a36148428a868f051e0a4c026804700fe151c4d382af226e1cec2c295b9234625c406382cb06a7561402e40c78d1e0d4c31d8293091e0004063890508ce1a04310863d1e8a3fac7f6866d1d6d0d4e71f82cd1da50abe347828f0a2a14842a389a70be60a1c284851b009a21c415780c11c7e0b341378c4f253645041a9807c855f18ec290828f0a2a4d2414385f30a8e1a3c4d388710e7a581c2a880470be2146c026848f055e0b4c3f784d0855f4ef415782cb0b8200040748ef71681134631d85150a12146c34785f3051e14842a389a710e2123c36b873d0aa201fc2f882d30fe6134236bc76508ce3d4a268c0470c760a3c26886d709e521c631d84410e8e1c3c4b845f38be2142428d85210a2a1a3c1478293009a58f48a896512cee38fc37a804704a242dc6a088f708d2) (ReplayFast.packedGroup 6 0x3642d087d102ba310c41d92ff1222245447689412d46584c63b9229173e0f941d186eb17f6115c1af872b26b62efca2887e682bb572c07b41398b4e03de0fa80f709e616a40b78c7903ea31c409c8a6714d205744048b430de630ba0b7c1f5027200040b78c43109e1f048e682790456089c112821b0b5607d407b84db0e7e119469f9403097e13a4478819b0a02449a13cc16f1886213c3e085ab03ea31c409c824301ee0d5c43c87f909e631dc39087450e7a34fc9d88c03053e318a115c1f501ee3944279420f877a2fea0b7c20f0746463c0b7420f83ea31c409c954f23d21644107822b18f21194a0184e909a61ef2115c20f03ea31c41218847213224544be8139218605745a1420f83ea31c412188472132245444c897d0272316495480a7041e31e48618a2b1685083e63881f50486211c84c89151132316495480a701ee136c09c91e90b22553c2d7940910f2123c21a843708d61fb20fac04715b905be5fd83bb168504e607b85a90ead040e1e48bfa81d3011c02282d111a2184402f9447278e43a41b88a031429024e02382d128021a3c468805f02060d94308809728c6024c7f98fa91dde044c6e781ff1eda4f1c188409380be0b44081836501261f44142828f11a21844a0094630d1e046c0238097008a03a40e580cf278e0ecc1f3808706220de409c816f1f563b8478c8f9f1eaa3d84322841d11d105be20c842b123642c408e90d302de07d43818c951daa3b643228b4883eb39c47b18f331e2650dc40e912b2d664e920b7cef1192a3dba09ccef31f5a3a247a58f291ee200e492d841900aa09748ef40e980be0b440818365051e2344308940128c61a3c08d8047012e00740b7813901d23eb20b7c1ff278e2bec18888c70d522d0a09cc28511a218443478097022a096c3228139083210ac4318c0912461cac39188bd0d423bc44638b6b023e0c4209cc6ad1f55040e3e882d100be0a14147940128c61a3c08d8047012e0fa4a4681cb022604540818fab0d5a3eb208acf271e521f6c79141139fe23fcc3ed8fea8207096c2158923083219144318c0901d21c8c45e86a11de23a1c01c846281d33bcc97b8e88817f1b7c1fa409385a2017c1428047003a32e416f80470b4e43a202fc047012e017c76e82d111a2183c347801d008a518c7c28f750072024c20a82cf017e0ecc88c891b21a609e422240bf9eea3e1c76e81cb03fe0f3c9ce8d0129b63d72049c05f05a21a3c7ba8047012e518ca008edd02360f8c1bc80931ce602fc0e592f6817f017c7c2804505a2011c04b94630d1e50041f1837901263dd476e8f871ce6373c7ae86751e6a1a2c08d89b9123a264c490898f1236434c858948504d200e420c8f8307d2033c1d987d1010e11144e48949054a1b843b786650e6e34e2049c047012e017c76e82d10d1e3dd401c841928c63e1c7c294011f06046c1438f1504b619143af8001090e11ec9ce8f811ef2490c4c286891efe3df44748f5d012a0aba02fc2d111a218443478047008a511c04b946302060a1c02f8155019e4f1c87480930b5e02fc50a8311292a13e46768528817f216c02fc2d102060a1c46886110c1e5004023804528c6017c9678853041e0da416796bf019d017e08182d111a250040238097003a0114a31805f07d2033c16b8095148608ac311405f81d2000402282d10206044ca318047012e1a3c24380bf0056047c14388d10c1a500400e92150a5615542d393a9027e04e427982df069a07d424a80e500be0b5a072cb6901ca2b142b4874f13cd03a6168810302260a1c0238045012e007408a8283017e00ac0b780e91b2a1f62141c4c105a21a3c081811503fe518c023809702260a1c468860d2802007402282d7082a46d44b18817092a4854295946b275204fc08f81f500bf4a546d9805e822b1304168828711a2184400e804528c6011c1f480cf21d20f9c16b841512c657ac4128817103e54a42ed410385a22344308868f2802011c0229447012e0074a3180a70746521408a828307d2033c9e383b321d20f9c20a8395090e00041cb85a902050e5e6aa866c8207105408185852165040e33986e30206342c3848ac129fa30345fe8c071b9637fa081cef31dc2398c6d98d0310ca36fc5788c9f1932329431f864102060e5a384cd0b06323dc453d83108ce73bc46858ff4872b19cc296852b13aa24142798fa7092a0e52141c0bf008e011404b96ee822b0b4446886110c1a1a3c0238045288e025c00e946302aa033c1d990e90e1200040aa8093283252142438d2f22fe37bc1418755142a04544268b2706291d56427879b29d51c2626087548e0b1c1438481748ec74f549ff43f58d420fd23afc6e32cd91b367ba8f831e2a3e1437188628d732a942648b428d371bac34d8b2f25d919f604581272586367a213c42709b519dea1f89ac8c271cac30945e193ce2b142b48c3701ae46fc2f04675a6be099a31bc2bf28e9179e2de8c0e887f10fc06340838106094c03f8d508ab3056441593168aa318dc1454549a5c21aa46df44df82ae1d7a09ec3270f061cc44dd9123110a04f2269cbfb09a641a45a144d398e2072c1dd91e90b221664ac58c790f822c4a237c41518890cae37682890c6a5bc213ed55f02aa54e213ac6b9210102e65eb827506ae02e48c188250ec61e844d18aa2837f09f45eb81190bae)) (q (ReplayFast.packedGroup 6 0xeec0a290fb015602a42678c5701b2280409c8c7503e2523c5de86b7125e359a09cc3bb0fd61cac8a98207101a1ebc3d889390d8504a61d183fd23d21864abd8c7307a60f7c616861318e9041e22c8107247a04e407b80030dea567c9aa811918821364566824328be311426093b1187a2fac623815d24da25d48858129074642d4ac2932f2a8a0a645d79289099e30ea094cc4502521ecca5d8c3e82bb1644a4891bc827303dc083923d28be2fac6238c4509b22b3452a8a530232000c36e8c2515e61ed422c8c4104861bd4acf84c10de64ec45988c3d1bca46f4094d1c324d9045e7d587dd1f59041e001948f0d964d54acf85e681ef0ddc07b40fb98ea31a41e0820681ef000c8ae8003089903be5fd8107168603bc081811701ee0f241e88c7881ef03ec07b8139020e562c0818f94822f03ec07b8139020e562c5a18103185e0ebc7ca40fb81ee31ac0838b43035e04e4638823f2b1603bc1d1804715ba094408b8b9f07b60f340ae8c79185e2fec07d83ef02c644549868907028607e40af812882c703bc0238add020e045c5cf8bfb079a30bc17882f305fa306208bc0f7020e04e4ac58103022e2e441688eb6822f2fec09c8c71008e2b7407b8c6b020e2d0c1d18d17116242949548c591156257c48080ef2b16040c0b18c7907a230bc3dd83870536075c876921705322efc60c82f108ae0d9c7ab811682c72fec07b8c6b020e2d0c1d1813918e2345c45989d7220a25dc455895f01de094411f958b02061ecc9a192050e72130422b8c77004a122a0aec107168603bc09c8c7107b60f3463c8c2f115a2fea083c10702aa31e2083c13918e2011c56e8243020e2e44077824b020605646ca85cb185e0ed45fd8129827231c407b8c6b0b261ecc0778129033e15542b8948325f904a61ba83672859041e077824b020604e463880f718d60f648ab8c2f17f6055463c859307623e52077c12902aa04e46388c43108e011c56e80f718d62d0c0d7958b14fe2e4409480ef0206041c5fd80a707764bfc8f489150982242c249848f02c60172094c0f702ba2e24053812882bb310c63c815d008e2b7409c8c710746059c5c880f718d6164c42392ff121e26943d98bfb0e7241a463b4167827231c407b8c6b0b260e8c8f484c102060f4c0668bfb185e28ec247415d9886083c09c8c7101ee31ac2c980ef008e310c1228103040e47a48bb805d0e4213042aa90170926156429640ef81de05720b1c3d508ae485c617415d827231c4621810301ee31ac63c859302ba04a410791770aaa23820aec13918e203dc6358c790b26310c0538b89019a2e441e086b522ed04a609c8c7101ee31ac63c85931886040c5a192b9109647a422b89ec81df011c56e813918e2310c08180f701de05545a1958b17f60eecb7a91e8820f03bc09c810301ee562c75b40ef808e2b7409c8c711886211c07b8c6b014e05545a1958b01de06bc53f955d18ee2e44617874105dd03be09c8c4301ee31ac5a1958b035e03bc5fd4103808e04e46388add048616f463c88390b2203dc63585bf168606bc0818c4317124ae453f884b0152498c10391e90d1218ac26290bf215a117a081c0f718d616fc5a181af020e04e46388add048616f463c88390b22299c534800126d6040c5c88b9f079657148e48b2b147a22ac45986ab0d4a15544af92052a86115c26e870109762efc1a2815f025214d40b184e518c625444a6960f2ce2153c0b5860b087231dc3a4826d0d8a1dfc3264103827216f463c8add020e16fc5a1800126d603dc63581af18e2090c41c8591057e059c5df815d07e6035c0b792052a86040c5958203147a4c3c3158701025214d485f894f09c9040e5a185bd020631e20b7c24312ca22d408181e482cf49a425d91d7185e115c14c83b7036905762de8c7915ba041c2df8b43000203ec05580a9057e04e463884c526d603dc63581af04862efc1f9815d1af215540b381eb12ca4814aa1845709ba05bc0b99133104a0b9c92790b682cf04e463885bf168616f463c8add0486041c00084c5057e02a405580fb177e05746bc816702df34943de4167827231c42df8b430b7a31e456e8243020e000426282bf015202ac07d8bbf02ba35e42aa815f26d6059c4ec854f0892209485b815302b651aa0b3c5550a0e42da0b1c16702ca318c60c91130a7105761f980f718d616fc5a181af027231c42de8c79107216445338a6912ea25dc885895f03e626949029543025213740ae816702ca318c60c89d90ace44ccb4990ee82bb016400a9365127626fc22f86c105b9041e09c8c7115ba090c07b8c6b0b7a31e43d988390b22299c53484c109b64d0c2df849512ea25dc4bd89811686442c4af9105214a245c0d795c50b021bccaa190d1172230bc4df8c4324d22efc1f980d705b607ac083810905ba015409480a901561b041244139833648bc62185a7168608f4b528c7701ee31ac2cb83c3040e1cac5fd40f781ee153463185a103ea34f462c80d902722d0c11d816f045631e40ae8c4325720fb441d90d1122a243453e856f2c2622644a088132452471c87b80a7173e02a4055806f02c6115c2c684910b0e142c89741639202299c534935b0942128c5df843b0d7e37cc61781ad24ca07cc1508163035108ae1b680f682df03dc0b7819b86da31e20b7c3a303ea04e407b8d3d18b2) (q (ReplayFast.packedGroup 6 0x18e49a993490a8e0a1c149804709e6029409c890313ca1154b05929b08f2469209ccbd71ee61a7c2de8524814b525436a8bd71a123dcc2fe869e813300f4147805d00ce4d4c143843f0a364a6c4f28bd680cf0174147803d0526382202ec05d05260a3c3d3873b007e0174149828f0f4e59dc03f805f226e00f49a485471a4a0a1cadc80470132087462780670b4e1c64b51406782e6019c8ff844e8133017401f8293051e1e9cb34914f26ce0afcb3b8287007a4d24176807f226e151c69295b9008e067c55b823904a602642f884771082142426d8b132d0e12541f28379120a5bea04cc03f05261e9cb3493672cee1c8402f913707460a1c023806f00ce1d6cb4283e50f260de484885250b2203bc3a191b70c0e025c55f809923d224f45d7409998ea31041038c68812f03bc39984c906b2305a033d66926ce1e9c31c91370b9e053c310967b09b501761478003007a019c02e8247050e025c165805f007e026421f85f10c7611dc04fd33917ad026602e8253008e13cc01e854700ce091c14380970596087402f829323fe026431c828b04de0d340a095270fee2f5c335409994862ff4137941d069a2f5cb184097a8ea1a3cb3983e880bb019c02f8293007a4d242a3803f050e067c65e8da700ba207c32b8097059623dc04c84770be102662a393491b4e067c55e8bd71dba3c547ba8f83244e23d432292c103961c645214097852651d43478a4317ae24aa02ec03f008e00f40cf85472692019c02e85a7012e0b2c6e883e8812f011c01f803d0a8e4d24033819f00ba169c6d3809728e62854308878c812f00f40cf805f007e23dc143854726920a4c0338cbd1b4e0afc04b965908ee2af40778bd71efe3b747ba8ea71f063e1479a91b7244e24ac43085e30f0a1dfc3b986df0d160f5c939409787ba00045eb86cc80bb32f40b68c4f00be01742798267059647fa033c05f007a4d242a3803f008e48f420a8251033e32f487e816d189e205c02e82670ff600fc023803d26920a4c91e841504a2151c65e819f02da313c87e8817109e025c0338ca111ae08c204bd6590629019e02388b880bb183446b8315046100f601e852100cd00f602e8047012e00f404c851f0925026602e803f007a59dc03f800303220a1c023809f013211e4164409f812e286a04cc18f032206246cc81111aa1017604c818f26a60564ac2805c8133063c9a98159007e01fc02e810f013e456201ec047012e019c01e807f0f92105a01ec03d031e064414982870f4e019c03f8159008e025c0bf803f07d20f9413182cb06f246dc5eb834d26723664948403d831e06441498a430f4e01fc0ac8047012e48f420a921d09e622e442784c1007a386404f80a5067e2582033c0990526063c0c887a7148601fc0ac8047012e00fc14385f122b6142c24184770c761a3cad29339027248f4b1e84150d060b5c59493031e463e047f18fdb00ce3daa09cc07f008e38640a9818f012e00fc143809922b606442f884770c764ce428584830d1e0a4c3d38a43031205640bf8139028a0f941b6899509b612540a58f5d1ef23e147be888f1f01052e60d8bfc828b371ca9083a10f9606f4ad3413994861e9c5fe878d0716185c6ab8c1b1bc102660ac8191031e4d4c02e82930f4e290c33f405d80ba3e2402380971d5200dc0c8818f050e3c5c1498f9703ee4f32030c28f26a60a4c063828700c206440ac9585025d0186143804705261bd416f84f300020a3c030803f10d64d4c0638099025256143978247019606dc0f781e9019a12d440c8c51027241a44e7885d17ae174c8a6413984fa3142094cedf1f1200e40944099851e0262094cf971e2e3dcc7c4864525821db45eb4099818e124c000804707560a4c37a80c721d2122c04c89a3050e011c43583ab26a613cc23287c7008e42cc833935300fa41e43a08bd68233549c2a2850900c251d41498639226e59a4b58850509da09bc08c82b1088d046602384db091643d424940bf885e246c01b86290832097416296db01ce199405f41078932052a07bc00301dd034e37180ee803b1064653400380061bd426a80030dea130407b810707fa046406989cd0b22154c08380f707fa046400186f50982034c879891512fa27349aa801d120a52ecac283070a7e1dc200ec0f7020e000c37a84c101a60ff408c8023139a16442aa8129003a0a52094c4c1139a1f9401140fb8b221df2069c10701ee0ff43dc811909b22b6c1208407121e269448889c318e6000c09c815518ea034c2c880fb057e04a45fc83bd0e5641d4b688207224a371463440fb82720554069859118ea041c07b84d915b609046398b8f17f21cac2d880fa81a731d409c810701ee0ff43dc811909b22b6c1208407122223b4639800317f24d541de872b06660cb40a182f1024a034c05383991b1205141aa828506a1051668993e481a7041c07b83fd0f72046426c8adb0482101c48a889914c629840829229000e034c06a80dc8273000408380f707fa1ee408c84d915b60904203891111da31cc5a08139028a31d4ac98bf9099e1cac62b833301b2076456a41458272164408380f707fa1ee408c84d915b60904203891111da000c0f8814d03ba0764a478bf9286234ba09cc001020e03dc1fe87b90232136456d8241080e243c4d28915128222cc48889c318e6298c530800317f2) (ReplayFast.packedGroup 6 0xd403f8293007e011c243806902aa00dc87482d122b203dc087908c80d3017402380950022121c01a8293007e01a406781ff01ee42d4846406980ba0044243850f006a0a4c0cc803d050e0b44034814f0a22000483386cd08a22faa034c2d10022121c02e8185033200f43ec8060804b12140634011800600447f6803d00220a4c7f5805d03323e04052803f00fe020c42c807b006a18a475b8eed24b6249448f899d004a453cb3b82bf1e8a10cc1a493e2804b3bb42e08f9506460312008c0a500ba0094041807b052600f4143810900221704248809f014201a2008c03f2cee042c7a38ea303b2027c0088106821700fc8a782bf083218e412e810b1d723a8475d862924b61914345891b123e23044ce86fd0d661f442b887468217076404491e5020e3fc2084c0a5007e01fc0128083007a2af442c807b006a0a4c74c8eef1de218a4084914f2cee0afc76c868b223210cc48f8379133a379a084c03d004a020c55e82871daa02941498eef1de21d7c00086291d32106401f805d00fe216403d86390b82124476f80a10fc20b1c137840515f6047c76c869d223215f448d800b04e205dc1fb8110820f18a431b857c814b00fc03f8025010600f442c807b1f4e00f47708eab03b20a4c7d48abd006a00fc05296771e723eaca8688d306921012052c03d1dc23aac0ec803d1dc201740cc8f751f120c8c58a408380f6009403f829300ba066401e803f050e011c0539463012a0eac137803721d2047c15f8083014a3ea47708f391e323eac7d391172a1a0974345864503b60c8c3f0916f13e2433494d91590dfa27941878b1106f63d82052c05d008e025401f803d033201eca3183ab006e0afc137811f21d2009414980a51dbe3bbc76c8ef11dda1f84a8693e31342248ca788eee814b518c0418039013e02940ed8f371f2e3e64b6d950d24b6462c48d891f08f6434c4ce8f8d146a4f8a052c0391f2a3fac1918106813f00e40a388c51242496c88c8ff081073b747c18f750e6a20d203dc05d033200f403d80831dba017c83383ab017a1cd43238b20810701742b8805d00f60254137803d004a00d40cc8287010604fc295407b804a017401e807a8107460c5eb407b808e15bc29584f3032a124c24884ab014227141374025806a01fc02e8195033200f401f8287087e031c31d8025090a145423b88590d1e01ec165809e80f756742684037808e0254067403580ba0664143921d109e204c917819506e6594403f803d007e017c01a86390a2213fcb3b828b10b2468c9c08067120a3e049888f6a806b00fcb28805d0332017c143921d102a2794917819506e648f41fe8293007a011c03d82d7006a020c193803709e625a474c8db31dde19cc76c8ed501da082c313825d0d160224322811f1dd2175420f870111f2266484088bf06c637b41358eed002a143c55e408380ba066414980831f0502661658674810701740cc803d1dba48f401f965105ae10fc1438f7511ca246c01a921d102a279401b89691e2a3e1479a820b0c8a17547be4037859619d44b44035aca201740cc8287243a20544f2803d006a00dc1e6830d023e020c03d8047050e01740cc9651006a00dc165878b243a20544f283cd061a52ac08f830f0c2e4544131820b245e06541b9884f052600f404c80c70b1e019a04ccbfd0f0236ccab88fa8806f01740cc8287243a20544f28047032a0dcc5fe965100be0a4c12a83cf0e361dea01ac07b021248f49178047216601740ca837317fa0664b28805f052600f401f828701321e0401a8f0d1dea3a7c76b8f0f1e0a136c25784ab04be00dc24a80ed1e0e3c2408f80a4806b1e0401a8dcf200e136c6c39570821348bc91e805d007a00fc02380c709fa308c26d4035a03e3b3c798900520d6136c25784ab006a096c092849520be4194052c05b00b1026602e8199007a10fc76e8f5d1aca3dd2041c43f1dba55c47ba407ba47a01740cc9651243a33b416b8287102a27941c5803d12d201740c28ab7243a213c6768817050e00fc03f876105da48bc033c04700de03dc55d8ba517f2241449e405d80ba00f40238293051e4d2403396690f4e18e49b3808309e60294b42807b00c212f203dc03d00ba0a3c9a9828700ce56e41499137269259a417687a728ea0afc01f951726ce011c04184f3092a18e4052968500fe026408c8139097e4e9c30b810905a601ec1568a49109204ba084ccb9090a4ca47698a490eca042c7af93011f1101ee023803d051e4d2403f89bd0472026414980672cd21e9ca3a936700ba020c279828705da18e40529685023204e426087a9106600fca8b8721226e56e49a9854700de541c03d81450b22146c0979593131617944bd90a50212035c40d8b0d176224b497d8bb4828b019c1478293007a4d24b3487a728ea4d9c023805d010613cc31c80a52d0a00fca8b935306a6124209cd13708f611a425382d304de173c74d41198c2a114c27140a5a0fa5a242714083852659a43d394750c7244dc9a480832d1a0ac483e409985260a3c03387a700ba00f46b795af0ad604645124067807a0a3c01f805d00ce51d4a8b863900fe4d4c2a382870132549c9e28ca129661e5422986310af1026601e828f007e017403394752a2e4d4c9a485470132094c6d3963317ae1a7c7b940998132000c01e828f007e017403394752a2e))))) (q (q (q (ReplayFast.packedGroup 6 0x18b401c8f5a833b59340ce831f1ee105fe23388ce82471b4c467410d800611fc242850912de233a078c0030896233a03acebf02fd01a603480111d0d01a603480f1021a0a140e28f8480d301d412c80691fe23fd42e1877f02463e12086c069021a3c9a0e2c07500d23fc412c87890b8614647f3407584b23afc75d802f009201a47f88db100ea3eaca868e431236248448e90b1131e264c94592c1270a19c479386010c06190431f8fbb00d607947fa81c51ede4a440fc80871e921cb441b933f0202236421087b5054907160f28ff500ea01a47f88fab1c8607147c28921131e543480641f983ca3fd412c8ebf1d7600bc03a8fab00d23fc40e28f852582180c02480991f320c948d041e580d23fc403a8fab038a3e149458f271c8624744c993851f7601ac12c8ebf1d7600bc960863f0c821804338891b023a42c40248db10a1a4a1431c8fdf057e11c47b3810103ca1bdc7cc81f91ede04cc349947a83f30c5c5fe812d14620df45f588450841079612c9285057e18e475f8ebb00923d2404482a122860b541bc93ad0be651ec2538608838b01d47d582591d7e3aec01780691fe20a149e68f268247064c7f3407584b23afc75d80691fe207947c282851c063c9c7fa81c51fce048c03a41e584b23afc75d802f00d23fc4095850b0a2e14847f38ff5043a4ecc7cc8fbb22b6187a0e2c51704b104ae1ab806900de0a5a086c10d1fe103c6290825880d301a47d5828904f901a600182590a2e3f9c319804b0cc601bc6d880ef0a42142c28e8ff51fbe3fb438082791d760a0c26084770dca3f244d7808b0aee0a1c15a849508ba03c449b8c6900d2253412180f909c2139c29a812b03f103c60f287e30b1207148be80f1044a45ea143c2590a163f7c28e8fed0a2e3f9c13c828308ee3f242bb84cd050e003c5178fbb0a96086c298858918bd0a1e12c85171fce09e475d802f0a163f7c14487111e4e1d647dd428380023d9c2ec8a9900c109e675f825984f200447d582591d0e0a1413ed3511e4d09e612c8e031fea0a447f880111d0e3bc41428f2711063f9c02a86270d1e0afc01884fd0a1e3f7c7f6841f024e33847cc82d105963aec0918e0b1e91096613e8fe71de200447438f8500620a0c7d582791236249448e8947110e264c3d580771f76003402a92951e4e3fd40ab86391fe254340ab8ff113aa4b347ef852f23564dfc92283231ede180c7cc825922950a0e77880111d0e00c41418ff102ae3fd414484fd064e3c9c7ef8055154d0a0e331801109fa145415b427d80220a3213ccfab1de223947fa815724b63fc2091cf671e4e3aec08684771f92120c7f6866301f203fc037868f052e0afc1ab8e031fea048c017888913224e8c10f81d904f1048e313808b083a1914017805504b63c0c42f93f322c61dfc09182799fce145c77842718a324c820bdc6530dda05ea137c645087909b61e389ac828b0fa45b68e74813b02740a2426b9b9a201a12fc0111ce509663b6828a84ab0e24813945b10de0f8a125d5fd0cb909263bf958f28821582122c05503631a2c044802f00ee037443e88812162230416181b11c6108e68ec949f101e0c2a118c0d103b908b6407832e84571d043fa42299d120ca4731422180220682070c7530bc901f6070807c843b0d5c17c400f843a003a10fc77f12a50196116806483c716dc0f1421d972e1c42107c25b0441081e3128e10815f00c4057420384b21bc20ffc32105f507de190906c837b104c25840b1805e02c2032c065037907d60ed87de8233130408c40cb81963682094cd9b025107c602084b883df0fcc19d833d0d2d07ae26485a5128505364a2872b0299007e00f89a283d30bac10f91ce83cb1194ad241dd89921eb49ef41d793c208442bf40a1814230dc5a040958e6602520dbc6d929f106d6260960107d506a63df876a8337004414b4195a3721a6a0bbc1771ddd04deb1a8136827308a476e4097812e04e20c4c6211a7e138a0c2c3f301ae07aa0bfc5172de505deb2e800082df0b84716416d9a8e1ffa0b5ceef085a3baa072ce830a223a02023c04701c9059e02386b882c7011c213415f808e0b7a0aec0470f3d053e023879c829b011c151414b808e0eca0a2c0472a59050602389328273011c303412f808e0c02094c0470629046602385c88223011c6dc410b808e2f72084c0471a61041e0238aa0819f011ca7e40c7808e2cea062c04721d10296023931a8143011c29d409f808e2bb204ac0471599020e0238ae080f7011c5634069808e2b62033c047156501860238ada80bb011c560403f808e2ad201ec047153d00de0238aa4806b0a2c3c9401180ba06140cc803d0fb200442df8037007e1304001804709e6018401f808300ba00d4149819901ee2f5cb23406180d200d402e8199050e52544818e1f04de2a2c1f24037807e1304001804709e61254034803700ba004428780350526066401e828707f2018403d9585066a3c5c2d68f8a807f01a40018287008e0b7c008805d033200f42df85a90a2200fc8338066807f011c00180110b7e017427d800108f20a1c16f808300d200dc2878591006a06642aa803d007e01bc04a809f04c60f9499c83790bc246da04fc0110b7e01a401a83e8812b061401f82cb114a21d433a8140810715c402e407b87f2561409440698b7a004201bc05d0022) (ReplayFast.packedGroup 6 0x48e8bf821d094e4ba207fc5ab0c8e052c2778a41109e0f8c0a780ff024605343e6414f9482213c1f187c10b560f848bf814b09de03fc09187cd212e05e42368e18829b0dac84b414b8b564d341f1884f1481048e07f85ab032a1f0402492812b56183ca818647109e507c1f0858b014613c436740ff8b56055407f868f018a14b4083c107092503fe2d5868f01fe048c7d3413f88ca0872091c0390b5615d40aa87d10a564d3c274807d00d24304556811b06f2052c55e813f1d5503fe2d586471482213c1f1934d09e213bc01c87cd04160cd40a6806906f205542ba87d1024600e4034842901d203fc14793ef1cb64d44750414d9dda0c9c7c08291051e4fbc3478feb1d063c8c4288fa6827f048c77089571e71048e219859f1db1041e001856f119e041c0aa959d0b7a5a5420b84ab08ca11a42b38011157a01f408d8069007250a49a7896915f2504c215819719ba326c4e281c9071e0a1473684631e21041e00180ef0982155403480390836210c08385910b7e16a42ef8977220a15c40018945029a020c6378b47015a2a42083c003007201a42608567119e14ac24884ab08ca12a40839429033a19ec4b441078006233c232852b01de106c2aa8567007250a411a819d12d2259ca098409004646f203ec663052601f4178829120ce017c0958069157a00e407f83ef020e0c9c7708e632ade3a64044c0891db1041ea858106823f0b1438e41079ce63b747ba8ea71e6a156c91340ffa36e0c9c7708e9908663b62044c42f123e26744928893123642c43158c9b10da4fd49c793e301fe4c3203ec039052225a201cc07d1f5a041c7f986290072047c833403980d2053c1788123074601f47d681071fe618a4779803900be0a3c142932680733d2c3458fad00723af4b2f813f011249cca10857d0f6a076488a909b2269053e7b88ef306323e1c1478e8900d2048c7a5807d1f5a041c7f9862908320a147948645235e214448d82f7169104fe7d684331d79048e779812b1ee20c640918f8682570b2c12a412380fa3eb40838ff30c52047e1478e89050a04365a78f28820f0a4c744807d1f5a0a24928407d9de601f41498e8900620134347829105120afc01090671f0e3ca475e82cb02560c6402a8f4b1ee2041c23b8001121219da083c63305263a247c3812b1e961a2c794805504b63af401893391f96082c20e8fe1024e19f47058fef0906242203ec0031fe63bcc34780211d7a01f4067800101e3034c03440cf890611dc27e8fef1f96092c7f0407d9de600447448ff300fa01a440580c904e63ca2064c64500aa24a4337407d94860a3c1428e89004a3fcc7798055228e21f478193f3066a01a4018880b12321b8c00086c7004a05ac5218069101658dc0ce807d07463fa47b88785019238fc147868f15f23a24165802f00aa24647a591470dbe21f48588f0327ea4fcc1c1838481934d3c1478e8900aa174203ec3210efe3da2012cf2115ee3ca2010c2cd0042475c0fc821c8043000c13182d1019202ec16680451d7e56742de873d1a8e07e4010802508fe12140868515043a103425b85092dd601f41b5829680430324168959d1d7e0084067829109bd033e00182d1008a03242de81f9018200ac6a38263059a3afc0678011033636bc1278122819f000c2de929b1a8e567439e8285019e053c0bf8714819f03c43304021819207e4935800301920b4402282cd0042456408f82bf0fa201a475f81e5038a16f405d8155014e2f9c5f28843044a3e9c79c8d7f03b6033c000847b1f3e041c5fe8beb160600f4588822f0d7a035c1c0889515aa07ac3bb8174820f0c8c18e8f751ec20a4409f8fa91f4618944e540cf80062cc408383a5019d0896001803924e61a2c3448f451e7a076c5b9847b00022cc41d28106838b3cdc7c4868b038907e61b680c8838f000c15a414f9a12531a08ccb2d17f9040e2b88220819301a406482cd05a23afc15f80cd023216cc24384810002053c27d81031dbe3cdc7c48f8d0e2e3e4412e8419007244640488857024e3e5c48d82930512071c42f41038006053c288800102060a4483388b6820707e40018102829f000c0a7842301de07e6001800100d205dc3718fa91e8e3f1c316803908561a2c939891b123e42c44ce912b21520ec4067414f80d23b7c7c48f8d0072508c0a7908c823301a406482cd05a23afc15f81191dbe3cdc7c48f950d1600e488c942124e6246c48e8837017a1f5485890d31326053c8468f9708f63e349da85f913ea3e44a93876d22964f343208d38829f0a4c14493328233033406080690192098c166804505a23afc15f814f08f600040fc94f3044a14ac05e81e5023204fc105802b04f6208c1b29584844b000c0348157044a1f840f281db22de2d6c18e83232c8e125c84542259f4e3d147f58eed00721a2c42b414f857e053c0fc9125225a594452441f9a94a56120a7c0690a5614b405e81e5023204dcac6411980d25b3c0ce916e8193000c16682d1057e01a40648515090a13f428780cd08fe000405e81f92b0a4484a528119029e103434080ee83f33cdc7c68f9b1f223e5431589ca819307e40128ebf225e484c16880c92ca20b34b09822484b3220c78b4225898211fc10e82e7103e0e7c244858d149256a210ec003119d07e6242800083cb3b643458ee124e600cc0088e62838b)) (q (ReplayFast.packedGroup 6 0x1441428ea680a300c429b891d132624844ae8925110e18a43c495db0ac2451c03c92f7108608fc0288053099208640e7857e80e73ae40188ebd0d220a147538027064e26a4755405980b20054142802680b33aac75c8eb502862af429b8921123a264c4ae8925110e016475392570f123a848a2855f0ada3ab202cc28f1cb60a14026d2931d4100560268293002a3ae2026c51502860054aea8eb8802b146c03480d3000211dc007c00300d2003c75b8eaf0aee005428a8ebd1bba252c49a896b28c2166c24a85d7119d00560078eb71d5e336c09184dd009a050c0348eb500b217040e781d503b6149c2bb8cdb0062049c20f914f2cee0afc751825d01224e9449d893711aa00544a6912b00a2014c2e28713281901662bb8031024e051c44e88a1113e434c843896b10fe118429a859d0016023c04685dd0bb20864039400f816e048c093841f00d23f14045800f0a2a3fbc38080591fd6009c10782851e450166093841f05220a247c08f23064e4b1a007cfc5024600c40938fe30116107c0078059050a3c8c12d892e80b3004407f8026801f137403482891e46096c02a875900b23edc24a800f0e2102de0918031024e07640a388a1113e223443f95fd006202dc0059146824700447418e5b049639ea069c00301a503fe29081a081e3004449f80a700c21a3c3138069080a39b476c814301e23fbc01c8f2903b2015464440f1805e0afc03480f102460b2c07f8f451e463dac94c81250e06328c0e984771f89048e03480f1025603fc7a28f2327c6220c32289991fc6175427e8fda81ff00bc0ec8d93080a000478888831e8611dc79e84fd04963d02078c14300d208242e086471642364c03180011f2a3c5c23b88831f1a53d412584fd1f210186067806910163fcc75c8e85005e01340308eef01e23fac0ec840503ee3d1c7b680990412191c0fa8f9681e33a140678eb901e2120c43b40f18d1e0afc0678eb9005e01a4405847d0ec63f1a030c0610a2e3f92030c0270a163f740678eb9050a3c94742802f00c21d647dc40ef9fe61f747cb40cf80421a3a04fc6e300d1009e0018027000203c404f4027813e00440a680270a2e121427e80cf1d7a396c75992471d31033e0088517090603bc23b8069019e1e0407f40cf8a2e033c77940ff8fb603fc7728ee90d121c046cf90d51ffd03fe3ed832702921cc2077cfef1d063bb49238fda804f009c2428eb51fd201a424180ff0169009e001814d00d2202c00884c10aaa1e243d38485090611dc14681430a160184091802701de052c3708c7b02aa56741b69403168a0e8c639849b18d905362418f81029a3dfc28b848508ee13f476e8ea70b8e3de20a6d39d1f0e01a400885550efe1e9c2428ea7029a3ddc03081a0829b097c23b8f7918f6022c344836d0bfe125410e414b9c2a03d4083813d9d121f6c7414107805e130a07acfbd0fb63eda04fcf83013e01a440580111d0a3fcc28b850f09fa3bbc2c28feb1fba00c407a8ce11d7238fc7cb409f9fca00447428f831fe6027c2448ebf022604f4777409f8022290c3d38eb9013e120c43b9278813f3fcc00887a714863ae404f8fc700d2202c7f281131fd6041c7ee80ff8022142c0d0409f9fca11dc23e800110ee3fac2ec95cf013d02d67f18fd900061f6c380862701de1b8c00084771f861a240098d9f0cca434c4ee40618a42147428585171d7e0044034812300c21a4475b8eb31d72009c3ed8701050a232475080b513690186091852100d2202c28e850b002203fc0898feb1fba041c7e38477000221dc2ec808306da0182083c7010d1215dc6cf8937131e25344b6872d09c2155c2cd40ff8006048c3bf852100d2202c28e850b0a2e03bc371800108ee03fc7ed8fc5083e1c0434481070e5a02f48ad933b1e8a4f0412e964b0229041e4d989b521a6264c9fd821f092a572479140ff8a16145c032847702461dfc290806910161f6c0838fc1083a1a2407f89b3136a434c4c993fb043e1254ae48f1e81ff18ec398872d0dfa1a3c71682bf278203fc78f412380061484034880b0a3a142c75f8143002218ec75e8e891fe63f847f7802f01de1b8c00084771f964d840458257127624dc86988d5112625344cc947f1ee24a0409b82bf17ee127c40180b71f360cc416588eb1e96240488a912a820f1dfc290880b0fb61c0439689b7133a26d44c9868f057e2744300866e804f290c3d3806910163ad475b8eb31cb63ae43ed802718f60a5c756917f22664b3207fc64504b618ac35990cd13361c9405ac99312a5018e03483a30072419c31587dd06520a1474c82911daa0b1c77780b5002208a4031893f0ece000407f86b3134211dc44895fe81ff1a2423b8ee4816b00e419483a320ce0a4477782851daa191412d80691d320b1c68187dd0c562af477080ff083210c4939966d0e4a05ac3bc876f040e459c48d89250d0e06e40cc8f031126237c11480630a82447c05a406380d200e42e0822906520a1474c8ed50522018a07fd2c11dc1018e77793510ece21c4770404786da1a3c2de80ff2d2a148c0c9885b000603fcb4a81550b7a148c1c98493032213045f1855522fe34bcace83a310d2526c02482972cae054c0c68129005656c4367806302f2011c18140ffab3a055407480ff2ce616f408340ff882e16f424980ff0a02048c9ed86112501) (q (ReplayFast.packedGroup 6 0x68415f928514861e9c5fe8069008e032a0b2c0111d023ad40b282bf0d1e3e9414293511e41059603482bf01960554b1696cb021105867558ebd1cb6159475041498022396a0a0c069058e54dc5f08ebc81e7396c1638e7481c73bcc7318eef0a923b8206ec28508c63b52065c0830d5203da041c04318ea024c6238083019615cc60e835917fd032e0498c47010631ec1af8bfe810703dc0498c47010629c448a88990196010c63a85a7168e08ec0718c6701ba30742b78a99068e133403788e718b9038e726806f04bd03760498c47008631d42d38b47010603dc0b486e701c62a62065c0f70126311c422804318ea169c5a38a75010629cc1ab8a71122223cc0658c7b01ba00041b58c1d0ea22ffcac28161099a31747198a012562015c054864e81c7133462e40dd8086584c63a40cb80865a9463a4093808648bc63a407fa3ae0872021c07f0ae200440218c1d0126038c07980cb00fe2ffc2c885d7168e241421280dd18cd03ce049859100fe175cb6391270342241410e846524221634286926081c7024c2c88043183a01fc2eb88e1168e24142128c6717fe03740d0804109260386060849081bb05a403f808301ee0d5c1ba8c4721e61b9c4888c5d11e620249788c32812701fc04180f70992024c1ab837513e5024e041824301ee1324ae9897b214a25dc882807f10865b1c0d08b47028621cc5ca80930e3e529461983a329f5024e5ca80f71086020c26482430bae29d45398c4723d20e8c524814101c22f0a021c07f0bae020c07b84c902e20dbc8ca819f168e06146378093188e037410d80110342010402180e32b0a47a2071c591026e5024060c465038d010e03f91950266050c6238b47030a31bcadc8a7701ee210c04184c9014e010c0eb85912b0a4c2c060922b05022f0a06ec36f02e200440d1409386de3eca03fcc7b00fe024c2aa86f902fa232c2748c6f030a2d1c1b5819e80ff31ec60e807f06b62ffa03fcc1d18f6175c03f8bc301ba311c10e815f23ae03cc13b825106e2038c0d78f7f02d2159c63340e38aaa1be488081fb01c5037603f8bc318f61d4407b80830992090c2eb81490046244448686f911e605cc06e821301b20d0c8888c5c81bb020c07b84c9004615544e683f11086090c53a8a7306822b54037802f1b422d1c5ff80a903a205840f9816501b901fe63d80f71086020c26482430bae29d453986bd01ae01fc623814906820cbc56a89b125be24343328667058a442c4808245100901fe04180d718f6175c07b81b10aaa1be40b9825106e242dc0d1819f02b601bc03f918d0b221b4448241b181ee1af43a883f11086020c264824314ea29cca5782390e9e5aac4bc89750cca199c4e181750f1e1a1c37f90cc8127020c07b84c918f652bc4c0891712ea442c12181b121e608e4623866306ca21bc5e180d7012620120d8c357010603dc2648c7b295e25ec4d58975221606c406b8805039702c441e41b1978621bc0df41af8ea2020c07b84c9295e25e447985d7068609a40af418581ee020c2ca818524720f145ff4185810603dc26488432cca25d448081cb0bae29d45398b9500a62f0c10e86d901e6475c912829918664b9490c40538992210cb32897b135642944ba8901221626040d7859504861af406b8185100a447c117893d26ea50e402986450c4a06c20ead547043902c6331809384d2066a02ec0cf01ee01a40228ebf0042002c00096470c9205dc3718fa90c5a08340069295229e3fca005c00100d2034c00581c51f51002e2aa81d500163a1414282d88017000403483570dc60a14005944f1d7e017473492f51cc50176019881d13923ca404987dd1e2d002e00086e30c5a07947218033103a249448e89c91d42224c4c981010ce2277c265805d001652dc05841d580d218b400082bf0042074c14281d503b60796734966f1cb5076e01988010c024aea0eace851d720e6c79241d380d218b400086e30c923ae443b857b12e5073e28a8026838b143c28a81c3822601820cfc24702b2067a04ac1671681000e00180948373000c0f841b5800606d204bc003012d059e001816682c7000c0b14041800601020afc00302bd0576001815c833b000c1644141800605020ccc0030d3106560018b90825f000c0974129800604a2088c003022105fe00186ee8217000c08541798006079a0b6c00329d905ae00188b6829f000c572414d80065642063c003018d052e00186da8293000c418412780062d72091c0032af102de00195148123000ca64408f80062172046c003163d0176001805c80e7000c5e740598e8a01ca01acebf006a0db4001818f00b200d42908049050a062c467907326e211a4255807981fa53fa039c3db109e05b201ac371032601640ac8521250a14341428073006a0ab40e1837722624492039d2e528f60f942bc403582b2063c02c958500920a1431c8377266644943878153006a089ca7f4059a50a14340ac80590302062c1b5837106ee424c8928521278a1c3c28f807300f24d348d9907280f3056402c83710a420a140c78a4907ca4cca039cd59184e59e202cc0730a3e148402c40738a3e14841b68003056a124a02cd1b120e501462869132809b004400aceb51d72396c0288ea1009a220c4438ebd124a390c75580150a123aca028c0591d66396c75c80730a123ad472d8cdb1d56) (ReplayFast.packedGroup 6 0x32e2c8877d015902ee02a80f717d601a4018859117f20bd4655835707461f842ae8b2080ab03dc5fc8beb007748fc021403183aa02b4018803b17be49ac0188bf901ee446c4c0891700762f7c0aa8b0f015a2fac89f91fb0746032c5e9403b80622fe407b911b1302245c0568055161e49fc01d4055815a2fe407b911b006228644bb89a5220a25d416a82431086017491f8beb24d23494b288bd317fa0e8c3da80552c9e4d9486390bd0e9a1d2c840403b97d602b406681bb13f22f4a018cbf901ee01740718beb227e27341ab835d07462ff405d80ad01d600c42b8803a81cb446c4bb89a5220a25d448082431086593c9b28533218e4454055812503c238ea02ac9011086593c3da911526ca09941db805481c702b4b2882cb00fd01568638729226a1c0c13a402f82a22c52002d5d312ea442c4be86bd23b651144218d3b127a447c383802f11a60dfc1c0800500aa1dd41b0878727e5032e153805681870f34b2840ad801a2dba046c6870f661edc866403d807a02343e28b1680f705cc0cf40718d7a0904422909911462a544868625042a28ca02ed61302d5015e01082d280ab1af406b83f303de06aa023c7931b8e0f92018ca49294a046200dc01b000100b600681948037027c7d4401988f2351a006c2bf001a3afc00c801b005a064c0c1818d2106542c940860f0336507c0718cf0805b00441ab802d10b6032c034402d801a3afc00c8513005a0afc006815907d21f4475f801b250a050c08e817d00664a041ab8df700d2202cafe8431124a248448e8887131e264c24984912cae1eac7dc8ef91f7900b615f800d250a006c75f816500d2046c1638f971f36032c3c081550211006e00682bf2935003615f868f00620afc016944f28ea01a40068285003603ccb5a862d041a015478b82c71d41006e01882bf005a18e4a279475001a0dac133801b21220dc4142801909fe061c0cb851107c62df41f487f30fde2af402b80190a22055c0b28069057e011c73b8fa92a323aac7d18f191ec23e9c801862505ca1c2c48c81d9028e331c10186a3113a160c7ce404780321554034862d030a049430e804701ca076472d4047a67e4d440568ea0801b00640348edd1eea39cc316820d0a220034875861c8063004415f868f006206841428371003201a415f80cb02aa03a40619332806300c4148800b00d2032c26082bf0aaa00b42b7804706e2381a02bce631dc24d4476a4031a9de00b47ba91731f0e3b74034821d1b9e032c7ae8e510ace50a4b4a402d86ae00b402f8357044200440168069057e00c402e80cb090e513c3234031805a011415f96f6805b01a4016807b006201c402b811b9d520d5c15f80cb02aa5764061405780d2006400880f30aaa0d5c1638f970c4a073cb5a928b01ee032c99f8f170dc60554aec80ad2b92078c042403180d200b408d807b0062015c163814880af00c40088e74806300640348057006204b47cb862522ca1e040958f9a825b00c402b801900d20b1ca9b862522ca5554095c20d0a2a5ad208dcedf058e3a6203dc02d02ca0d5c3d1832b17ad01c675682c71f1500b615f868f005a00640ab801100f62af403e807121ce04ac08d407182ca2564034812d2a3204ac038412d92b22044ab0813080e33aac7b08f190276015443e889d00e202b4872402d802201ec0168168823704b473b407b80d255bc095813900f618d431d86391dc23bcc6d9811a827301bc149817c80f755bc095806906ae01ec777802d02720474779811b92ce046a03dc3571b5e55bc0958edb02ca006415f89591daa460c19b807b01221bb4408850305da19441c882b90de217b4094407b9cc656d403d417d802201a415f8e6321ce3a14942812b023a3a2473887810636046a0b4c11d02d2439c095812c82d30d5c0138d5d023a01a4405816502d210bc49288a7196e05f486f812b1ed905f60a18d0b041a00e48c241699d72342c75e412dad4239c208ec357004e05947d495191f5a04ac3c096c11ec100b60b28019057e18e48a785110d1e0a2c01681692a323aac7708fa71ec20c640928cb7113a0474869894709fe3e8c24e812d1f3e0de48aa416980d218b41ab82bf052e0064288914f005a1a3c88c8925110e05a4731933f0f5656d41a58ee282d3059400c851100d20afc8a7802d22322494453862d0c720a2c65b8ea51ce23dac0ec92f682cb15c400c411b8c56006408d89bb1246050621784310066396a08dc62b26f21cc4aa887db09f63daa071c2e107f5006615f80192936108c00cc16906d605a415f868f00220a1407192850c7244bc909826706ee0dc400c801b2122046c1f181412262570c3a34141857e05048dc82b9082e4f120a0c06902be3744065411b857e0b04b3a8e270c36581a071c2bf02d20a14008868f00d2059408d817d157a038cb5a80f308622494443807700aa050478b40e380d20afc347801102ca0604071812b2cbe437c2a490e681c72af408d80692c3a06140718f29004a529c4d440e3886224744c98d630d52038c9a881ff1d11061673893511e250606a8c8fad1cee3ea4770812b13b63d820bec011057e05a43478165050a05640c0818b25020dc4307817d07d206147558fad1cee3c647d4802f00aa458410f41858fa20614b2f90df25c2439a0c2c2bf07f616d40af417dad6a050499941698022)))) (q (q (ReplayFast.packedGroup 6 0x49c10b4073a8f638d484940678956062202ece811f4a0a144dc84631e41010e26493df12fa02c201fc251012a5c0a011d3ed073a086c6a04007800e01ec5d74007800e2c1c11e802306da020c00383fd00460db436b8005007e019c07b884506be100448789a50e5627ac021891511322444476890d07da28445098bb7098e4ac487b809300b9010e69e8bba807f0db402180f7007e2c2c5e88073178a34f45e4859700ed01ce42292ff122626ac48a89411132090426389fd256234dc87b822300f9008e0218bc1000e00145de835f01ee010c0338a71122a25f417a84c9139a16440118845012e2c1c5dc966500e62eea04bc0f700ce13244e6859114e20ff405081c724a62eda02ec0a901560174199409384221cac1af8a71122223b41dd884515aa073419940078086169c003815500462f32003c5a70086001c5de4043812603dc1fe800d00ce2d8c8348b07247e010c3a082ef021e44fc2ca88791775024eb528bbc80f7349466b8023245e2ef203bd0d1121e269448a890b11660f0c54789eb2a86050c39084dd0ade2dfc54c407388ca4822016c0c12411008e041800780ce025c003802d24fe008a016c00700e6025c5d98023000a0ef489f87e51955008e0068b66800f001c04b824302b203dc264802300f602b49ef8981122e00b403b8569235901de016807b17524ff4002402d82b2091c0b88ab71595008e07b8357000a2ebc39584c9048620e41f691ad05ea273432d8093121a1f543b9809c800f025c93f802d06e201ec93f824310721324052802327be4774b4d897912ee25ec4068955134a42944d586e50172029c4a1810501aa01bc003807719a221f40b9800d124e2d7c5b293f90a8502e61fc820507461fa203dc55500f62ee2056c0d1269236bc2aa806f03b9008e052927f02b2008c3548b6116be58ec00240a582b205c453d853900de2adc2aa8230812f025c583409d8dbe05d204bc0f7012e48fc5d74097800a03dcb3f9199175a030c5b14095805243ba03ec6bb215d01e600b807c8093130402486b1000a005c01082cb051219e469295b9091a362c01084c1057e005c04b900a8093449c8e296c7034213040b68635065606d484b836d034a52844098792802f012400b842280930a440ab80170ae212e40b68005009201d4025c651035101263478157012a13f4287934d0d1e18cc1488571000a033c0ab8017009600e48338075079a0f4c1c686c9029e123c00084570092031a025c63305260a442b8816d0e22005c6d7804b08ee582a03ac9690071012e00b8633052636bc0bc401780ea0a4404e86330a2e0a4c02084b902da024400b85f5212d005e002851d00961484119807906da34d400b96c72492204c0234079809608740a98078813b194c0dc4079825e5b1203ac6550371005e00b9411005236ba027cf931fc61f84034404981060014a2f872b060900ae0e384690956054ca7f4029832615bc28b8ebf002201d42898079043a0214a86849500561db411580830a3201a409e802901e900ae0a1851300ea004428b8ebf010a124c24880c1098201a407b86e102b208742558cf1034e11a40c680fd0392146404e80490056013ca7f950d04f62f5c739820d1ee9027600693530ffa0f341d18905171e291457d40758322064c03c8f8300ea145c7d48ebf098201a431681411242247c4c7899d0a2601e47f58da9001a140428c8fdd1fe62744380868d18521a1c342830881173e7c73b8eab1f3a1a2404585fe80f3144c28b8011051201d40248ebf0ade08740228491095611a40c68078812b0f54ace4093845a16ea042c0450925017ea0485a901c1017607c81f302424a0a02ac2d5037e02e2029c095010901160f681c68047008c6a7403d8a3241fa01dc24d238100c6259809c80470dc402f8023005f056443d402386e2031402280a5081e0e7a002c005004648bc5f54023867203dc02e824107fa00141b68023005e287c5f986bb01b2169c58a958521a2478c4fe8111122a02ac0548899121625044739207094a1eac43e90d30366165c12b402f800a0db40414023a212001619c8023000a00c405680f7001a2fe45d28a21143e2fdc029802e804700142de805517d603dc5fc887917fa008c5f9925910121194a0184e90cd2043c6554023800a21e45fe85bd0fa200c402a8beb17f203dc02e84950046071c053848f174a115c44d935a804703644218ad503d61e2450b400581ee2fe402a8beb0076008c018805517d62fe412180f7108601745818b2111164bfc5388a49000a1f842c88b1b26ea1bac4d789410079008e056802306ae2082011c05517d601745fc8023139a15540654055815a49ac049805523e502c635e88dd135e1c1c05886e880ab02b407b805d24fe59441b883cd00aa1af405d88dd135e072c38340bb80ba2fe44be90c3162901560188bf901ee01745818ba10b320392018c0ad0062015493f80bb17f2166458a40bb80aa02b405d83db012502ee056805500ae0a6493f926917f20174935963e80ab02b40108bf900aa02ec0aa9713006102ee02a80310b2204fc0568a81280612440e085091a5e10dc4c4405581ee2fac0568069006216445fc824300aa02ec06687e123f224544a080e31636098c130803d112e1f8c6ce8988807b115c232803c81c702ec2aa80ad01f600c2066c5551642) (q (ReplayFast.packedGroup 6 0x7c131828b059603d4288851502ae0084008800b00720f6c2058ca1278a341408584a9092100e6007851502ae0e8c0348011004200c427f8261050a007c131828b059603d40058039023e54342888abd0aaa0374028804d0921014603482bf0fa20db40aa821d00a61254af6853d24e6178c3458ea2809b32849e2814f021612a46824039803e144428a804506da17b49e280d51a0900c6018800f02ae004414b8515000a0984131802101ee006cb2880570aaa1c8400f84ff0a22534424885c12cae1a740518037168a2cc4040835f296900c6007815700220a5c28a82630042007c165828b01be00c48a883db082a04b2018c021001e145400f85110922055c131828b00220a5c16580df01ee006c018836d0fe61fbc39e821d1052019a018c00f02ae008400f82630a2a004414b80f7003614449e287470246053c386870f1a36001c25480e2804b098413190c10bee082a007c025001e0014010801100c6419ca7a8291050a5b4404e9392804b003c00280210022007c01c81a1052200941ed83d9079a00c4b64806d01061cac45d40318072007c02f808309821cacb1088ba804b0044002800f03420a14148803900d218ac1658021003e00c40288001024e034c012804d00f63a12028c01103420d5c034803905960e8c00f84c109062dfc08780512182082c1ea83350106517c038813c80a301a416584770df6120c26080390746007c15f8af9282602a43ed89d106da03c44cc81c703b2434c24a8ed9276a3b92018c011000a003c0d08285052200e4034862b05960e8c01082bf157a047c06e805d0efe0324960807d01d609ba007c01100a20a440058021000a01441428031052200440318edf1e2e022428784fd08ee003c7c8408980c63b7c31780691cea202c03ccf89014e26e2018c2cb07460144142829106ae0014010803106f20f3408283d507a601e428784fd08ee15bc04440718e5601c2044c2bf038e02acb7f407980d200e4260801f157a047c04c8083015217a43958115279a3e9a018c05106e201e423b84fd0a1e0b2c028828504c200840088089006201fa044c36d0bda17bc1d4856307ca3d343e7803a8063001403482cb00f211dc37d801100a20a440e2850f101600e41d184c106ae155401082bf038e125404c87d1148e1acc029899921a623f40188af90112504a04cc01f010602a4a2f872b0805022614e81d91dc900c6010836b006101e61658051050a09841318021002201e406b80fb01b203ac063811101d203340b18475103e13dc2d1407980a20a441d1800500d2047c0108abd00720a1403c83db06ca102c204808301b61cac0924079800a0144148806900720e8c26083570042007c06e807901120db42f685ef01520ea407e9412811300e419080691016004415f81c7008a1254295853d21822be42f18f6080f311e420b969880a3001403c81cf00420044028805f803603da028c5550982001413080210022007c01c806900c601d48338089023e026476e80e71d4e35d47ba8f3522a20f6c20a83cd017e22ea024c0d72ab6032a00fc01f004201243cc879700a219e434a90fe80930144014801f0522135c144801102b6001403480170cc60aec0418d2502b2054cb5283a70142521c08487db266601240954051800a007c211804182ae01e200fc37700820ddc00f401b857e074c00d401f820615c4010819b00a259a43d3962d04c6004428f873b0236007c02f8492803f007c07c405f8a3e0874094805f20e61254255853d0312241413f8e288237046c08e807e80a31e9c00892cd0eba01440d0412d843a1254288805f120a14f2020c041020504ae07b86bd152a511462040c99cee032478c409d80d2018c01c94f5013a3b7c12c8e74824f00040348ed902ee398c1368e98808f00443c996d5008d04969a793cd294d02260108357057e009c01c9067157a0c9c18d82cb1cc63a640448ee081cf3dd476e8069057e3e1c83382cb024a3cd43e880e6823f00840088da91f2e0b2c08f40dd957a00447318e991dc2037421741238042048a092c021004e419c091c2cb244e49dc8db407d8efe0fcc921842b18121f4c3eb8925123e1804320863f0c8a077c449899d0d5e39a475088db006601f2090cfa91d0a2d3c792411f9f523ae47778e85023e3d1a02acf831f0e009c9218f74804b1cac348802500c21dfc3b38e8080630b54018400780aa001a03fc07f000d04760f48006823705bc00341198402001a088c15f000d043e0ce800682170b540cc41099312001a082cb77000d03f616a810a81f728e400340f985aa2a3207ad381000d03cea6f800681d74cec00340e99872001a072c2e3000d038e16a814a81c34da400340db85aa06f206cd10d000d035e979800681ab0b5409140d190de001a067d2cb000d03364f1800681970bb400340c785d2001a062c2b3000d030e155800681770aa400340b985d6001a059c2d5057901c607b807124f1000e47788ed12fa24441ff8b311882000c861402b82b6124c042802b092102ae1f2934d120902a604180f728be1f6c878406d81061cac0ae403b8b7236241cc806d0075029e2318e7480fb01f440240a581ee1b8c000409d802e03bc0304097802e070a04ad2df1661024e1c490268063061c1c58197046e00c42b38e53173101f606b80db016501ee080927880ef) (ReplayFast.packedGroup 6 0x1fcc3f78659043a008424884670e29002e001959d00060db403487d10012056c005818f001e004c030851d014a34bc0a9812e8027002400582850042063c001836d005616f4001400f85960084001815500120db4005818b031e0f5410e849500d2202c3e88029057e003c28580610a3a00c4052917f2d1e054c9278477104e500c37d8d7103921acc31e80871332266c869899327ee19bc3bf8fca801f0084001836d0b7a0212005c00306da007c1ed87b907aa0e8c0aa87d1001200a40a18a4324f205745a28c4518e630c400081ad2a9e2a7402a85911bb22f5c8bf80c1026e48c2001c01f000600140058291042e08cc00f82630016140c148816d0006015c004815b009617dc84b400b8006001402b826300420044004802902b6007c0078521006a1434a5993c50336147c00580f7010601a402786a70076004c3f08c60802739d47cb8ea9020e3e2a007c003000a00440048029010601a405e880b0a3a004c142800f11f6045c3ee810d1d11004e00980090006001404180bd0a3a03dc03480ef013e4a3c00f88ff00ae0044014815b0336290c119801904d204cc3ee801d01c9004e07b8005000601a404180ef013e000400480bd0a3a202c010801100520afc23c8013050a003c47d811707921f7475e92011f95004e001800500ae098c004819b04660094003c02902b60eb4061800a8007004c14482cb00120a14010801104d2000c1d18029003e01a407b88ff0106009c290850d224a006c71786fd098200cc01d803900fe00f4003403b9eee110c2988f7c807300e47d48e8509d63ee201cc0f70d7a0fcc35386a1003e1e245369279003a260c38387d50c821812019cfa51fca3ad47a18fb50c863482013c003001200a400982890022020c07b801f11fe01a41658285004209a41d180271486006c26080190fb6007408c807e803b007c93c80f70d7a02c4383897d2216446c4868c7325fe11ba00ccfbd1f5a3fa47c38ff31d1200cc1df40138026002400f803500ee066a009c00500d20b2c13180210022000c004815b003e03840098663002e140c0b0863d01ee020c35e86a10d4e0054395872714da0074356801f24f203dc2c88018802b3ef47d68f291d12016c09840138012056c13182cb01c20fcc00280690042000c1d18143003e066c405835701ee23fc04186bd0d420054285851d0226045413780a504b611dc0094015800a01a4004801102b6098c16580e100420e8c01c8507002900e600480f70d421af40cd835710160fcc0a1801f1c5e00e43958727024229b41378982807338bc7de8fad1e963ca41998fe10c96050412e88eb0e0a46ea01bc01f00ed0066a1c85b318e5000e00180090052056c00f803500ee066c28683ad01d6054c0724003801200a40ad800300d64b34ae4865f0042098c14282cb01d6037ca9583ad02660bfca2692e301da11cca904003874600240ad8143003e001403480110042098c165881101c2066c40583f306ae000c00c850b012e034c00084770df603dc47f80830d7a045412d8645002700dc7f78ebd06663f847e588eb0e0a004a01bc01f0e561c9c537898280633fa405a8eb4803301a40418015827a04541d393510d59000e1ab801f1022008400883a30012050c0fe851d01ee006c26083710b66020c050809900060cca007cfa51fd23a047f28f210e5620ba005c3ad259a02ec77d40098032003c28d80170016008400880f70012015ca6885c1053200dc0d08357050a0054018836d00b202540884031802a004400580210032003c284800929a206841428263000a007c220857906e2521a00ac0210032003c28d800929a21704018836d1682059c00a80008063008400c800f0a360024a6885c1006e03dc03480170022020c00a908d0fc2328a00ac0110016008400c800f0a36142400494d10b8206841428357006e015c14c80f700ca012496f96511661002600c800f0a12002c13082630042007c2a88031050a005401c836d0e7a087469f87911846002201cc015003e154416585090a3600443a3870f00760874611803908d2173201cc011007100ee0088d350076011a01cc21d184644bc8a09170802b0b2c00a836d0fe61fbc39e821d19c634fcb3d8620802b0b2c00f855101e600c428d80f700d2005c00882bf01061a9c01c8001024e034c324801523de04040574039a78a004423b80d51a0a053412991748063004407f40198062015c005800f04c60084008801f04420a4414280f7003600e424888cd0d3a00641b6929b010a014201cc5bd0016003c002826300620884142801f08821d1ca93870f007215e4b28808307620ef49ab9535290d00e600880310042003c0058221050a0a4400f9527278a03dc00d80650092035468285eb2ca2023a018c031050a007c0078077074601a4008800b023e543401080f700362af4130826301ba005401c88cd06da055402e821d010a124424a853d08d2119c06081d904d620fc5a04039803e01dc1d180690022047c14582cb0fee03cc65093c50072341408584a9095a125447e808b12362a4a01cc5eb029900c600881a1001700e40188285001e001401096510022055c0058515157a015c026836d008a1444248929b1a8e1a74028c6610e29013607b8069010609c435394871cea01e478b40458a2a14440224039801e00c427f8261050a))) (q (ReplayFast.packedGroup 4 0x436f86250066009c00e8013003600540108023267a164427a8665009a00b4046800e80ab00240188055001a002400881a1004a290c0104055801200440d08031004a1e9a004c5710011000e001809280a7000c1f4405180060f9a027c0030289013600183128097000c1dc404980060652023c00317a901160018a9a8083000c0bf403d80062bf201dc0032b6d00e60018afa806f000c8a740358006507a019c003171500c600195d68057000c3474027800655ea012c0032509008e0018b788043000c5c9401f80062e7200ec0031419006e0018a0a8033000c5bd401780062e6a00ac0030bf5004e0018b84801f000c5c6400b80062e3a004c003001a05fc2aa8b012b6d001e01480408007007c004815b0052000c1b680070dda002c01a80b708b600dc0bd86510caa015c10e81110136404c05990930f86008a005c0070522000cace80032c7a01a400f800712b21bb40b6801700120f54a3c80110042098c1658811002a05840488503069e19445eb87f11f023dd464d8f34800f000c1b680090016148401a819b001e015c003821d0042004c6a3849101361a7438a827f1c31004e004851f0015001e00780570012002c01a819b02b64b34ae4806b0cbe01cc7ab81b72dae04d41318006801f0024005803503361484001836d0fee) (q (ReplayFast.packedGroup 3 0x10c008831b01a206840228f68801300040068003243a213c1b88d25000a007c00b872b001600641ad80091f0d002e0008011007d001e0048fe8800703dc000800d243a213c40b883306e2594469280050aaa00a4003819b0016010c05680d10172000c03a8511278a145410e8047006a159c24a80cf005e33b4966803d0a79002e006800a8013104401b4001800a000400380308003001400085a706da014ca43802b1f12004402785d71f2e00247c982491f360094a6281a0801315bc000c00500d2002402a8011050a0dac1bb8357001a0124020803b004e002c009800102224cf42ee804b152900060068049013e) (ReplayFast.packedGroup 2 0x648bc0004003801a0054000921d109e020c07b8001001a594490e884f000a000c00480070016056402880390286132440b883307460dc41288599218629144be82110162463403791c5017203146a0400b800200341b882511a4a4d242a38cbd0065001e07b8001243a20cc1b88f7f000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35341 : (runProg 6 (evenMask 217) (s35341,get4 s35341 0) p35341).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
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
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4331 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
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
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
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
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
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
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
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
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 23] [30] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6113 := (m.poolC false [9, 23] [30] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6353 := (m.poolC false [23, 27] [30] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6381 := (m.poolC false [23, 43] [30] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h76 h82 h84 h88 h90 h100 h102 h106 h118
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s35341 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3228 u118 118),Z7585,(R u1 Z3 1)⟩,⟨Z718,Z4176,Z718,Z718⟩,⟨(R Z1628 u24 24),(R Z5562 u90 90),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2514 49),(R Z6563 u118 118),(R u49 Z2514 49),(R u49 Z2514 49)⟩⟩,⟨⟨(R u76 Z178 76),Z3353,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z960,Z4644,Z960,Z960⟩,⟨(R u102 Z1959 102),Z5827,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R Z2694 u100 100),(R (R Z6801 u24 24) u88 88),(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨Z366,Z3589,Z366,Z366⟩,⟨Z1259,Z5087,Z1259,Z1259⟩,⟨(R u106 Z2166 106),Z6108,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u49 Z2920 49),Z7125,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u76 Z594 76),Z3764,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1456,(R (R Z5353 u36 36) u100 100),Z1456,Z1456⟩,⟨Z2319,(R (R Z6362 u24 24) u88 88),Z2319,Z2319⟩,⟨Z3086,(R (R Z7508 u24 24) u88 88),Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u127 Z3255 127),(R Z7665 u118 118),(R u65 Z25 65)⟩,⟨(R u79 Z745 79),(R (R (R Z4383 u36 36) u90 90) u100 100),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5648,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6615,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3415,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1046,Z4756,Z1046,Z1046⟩,⟨Z1999,Z5870,Z1999,Z1999⟩,⟨Z2755,(R (R Z6918 u24 24) u88 88),Z2755,Z2755⟩⟩,⟨⟨(R u1 Z408 1),Z3637,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1298,(R Z5114 u90 90),Z1298,Z1298⟩,⟨(R u106 Z2182 106),Z6152,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z2965,(R (R Z7315 u24 24) u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u76 Z615 76),Z3816,(R u76 Z615 76),(R u76 Z615 76)⟩,⟨Z1499,(R Z5419 u90 90),Z1499,Z1499⟩,⟨(R u106 Z2375 106),(R (R Z6384 u24 24) u88 88),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3118,(R (R Z7524 u24 24) u88 88),Z3118,Z3118⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u63 Z3271 63),Z7708,(R u65 Z65 65)⟩,⟨(R u15 Z766 15),Z4468,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1788 u36 36),(R (R Z5713 u36 36) u100 100),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2596 49),(R Z6667 u118 118),(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u102 Z283 102),Z3467,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1084,(R Z4823 u90 90),Z1084,Z1084⟩,⟨Z2030,Z5986,Z2030,Z2030⟩,⟨(R u63 Z2821 63),Z6974,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨Z455,Z3686,Z455,Z455⟩,⟨Z1364,(R (R Z5153 u36 36) u100 100),Z1364,Z1364⟩,⟨Z2212,Z6272,Z2212,Z2212⟩,⟨(R u106 Z3003 106),(R (R Z7405 u24 24) u88 88),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u79 Z657 79),Z3858,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1515,(R (R Z5471 u36 36) u100 100),Z1515,Z1515⟩,⟨(R u106 Z2393 106),Z6408,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u127 Z3153 127),(R (R Z7540 u24 24) u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3318,Z7742,(R u65 Z118 65)⟩,⟨(R u84 (R u82 Z902 82) 84),(R (R Z4573 u36 36) u100 100),(R u84 (R u82 Z902 82) 84),(R u84 (R u82 Z902 82) 84)⟩,⟨(R Z1896 u38 38),(R (R Z5775 u36 36) u100 100),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2645,Z6727,Z2645,Z2645⟩⟩,⟨⟨(R u15 Z320 15),Z3553,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1167,(R (R Z4867 u36 36) u100 100),Z1167,Z1167⟩,⟨(R Z2104 u42 42),(R (R Z6048 u24 24) u88 88),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z2870,(R (R Z7085 u24 24) u88 88),Z2870,Z2870⟩⟩,⟨⟨(R u15 Z524 15),Z3735,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R (R Z1418 u12 12) u20 20),Z5315,(R (R Z1418 u12 12) u20 20),(R (R Z1418 u12 12) u20 20)⟩,⟨(R (R (R Z2268 u12 12) u36 36) u42 42),Z6319,(R (R (R Z2268 u12 12) u36 36) u42 42),(R (R (R Z2268 u12 12) u36 36) u42 42)⟩,⟨(R u127 Z3056 127),(R (R Z7491 u24 24) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z693,Z3884,Z693,Z693⟩,⟨(R Z1547 u90 90),(R Z5521 u90 90),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2476,Z6500,Z2476,Z2476⟩,⟨Z3197,(R (R Z7556 u24 24) u88 88),Z3197,Z3197⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u63 Z3234 63),Z7617,(R u1 Z7 1)⟩,⟨Z722,Z4188,Z722,Z722⟩,⟨Z1644,(R Z5581 u90 90),Z1644,Z1644⟩,⟨(R u49 Z2522 49),Z6576,(R u49 Z2522 49),(R u49 Z2522 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3372,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u84 (R u82 Z1000 82) 84),Z4688,(R u84 (R u82 Z1000 82) 84),(R u84 (R u82 Z1000 82) 84)⟩,⟨(R u102 Z1968 102),Z5835,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u49 Z2706 49),(R (R Z6805 u24 24) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R Z378 u24 24),Z3596,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1277,Z5098,Z1277,Z1277⟩,⟨(R u106 Z2170 106),(R (R Z6116 u24 24) u88 88),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u49 Z2929 49),Z7149,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u76 Z602 76),Z3771,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1478,Z5372,Z1478,Z1478⟩,⟨Z2343,(R (R Z6368 u24 24) u88 88),Z2343,Z2343⟩,⟨Z3091,(R (R Z7512 u24 24) u88 88),Z3091,Z3091⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u127 Z3259 127),(R Z7671 u118 118),(R u65 Z32 65)⟩,⟨(R u79 Z749 79),(R Z4404 u90 90),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1712,Z5660,Z1712,Z1712⟩,⟨(R u49 Z2544 49),Z6631,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨Z249,Z3430,Z249,Z249⟩,⟨Z1052,Z4764,Z1052,Z1052⟩,⟨Z2006,Z5890,Z2006,Z2006⟩,⟨Z2768,(R (R Z6948 u24 24) u88 88),Z2768,Z2768⟩⟩,⟨⟨(R u1 Z421 1),Z3644,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1307,Z5134,Z1307,Z1307⟩,⟨(R u106 Z2186 106),(R Z6163 u118 118),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z2976,(R (R Z7319 u24 24) u88 88),Z2976,Z2976⟩⟩,⟨⟨(R u15 Z619 15),Z3827,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1503,Z5432,Z1503,Z1503⟩,⟨(R u106 (R u102 Z2379 102) 106),(R (R Z6389 u24 24) u88 88),(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨Z3122,(R (R Z7528 u24 24) u88 88),Z3122,Z3122⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R u127 Z3291 127),(R Z7716 u118 118),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u79 Z786 79),Z4496,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1809,Z5747,Z1809,Z1809⟩,⟨(R u49 Z2609 49),(R Z6683 u118 118),(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨Z290,Z3505,Z290,Z290⟩,⟨(R (R Z1102 u18 18) u24 24),Z4832,(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨Z2050,Z6008,Z2050,Z2050⟩,⟨(R u127 Z2834 127),Z6985,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R (R Z482 u12 12) u42 42),Z3699,(R (R Z482 u12 12) u42 42),(R (R Z482 u12 12) u42 42)⟩,⟨Z1381,Z5166,Z1381,Z1381⟩,⟨Z2235,Z6284,Z2235,Z2235⟩,⟨Z3018,(R (R (R Z7409 u24 24) u88 88) u118 118),Z3018,Z3018⟩⟩,⟨⟨Z669,Z3864,Z669,Z669⟩,⟨Z1519,Z5501,Z1519,Z1519⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6419,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3164 127),(R (R (R Z7544 u24 24) u88 88) u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3322,Z7753,(R u65 Z129 65)⟩,⟨Z917,(R (R Z4579 u36 36) u100 100),Z917,Z917⟩,⟨(R u102 Z1901 102),(R (R Z5779 u36 36) u100 100),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R Z2668 u36 36),(R (R Z6765 u24 24) u88 88),(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R u79 Z335 79),Z3561,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1177 u88 88),Z4894,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u106 Z2110 106),Z6063,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R Z2884 u24 24),(R (R Z7089 u24 24) u88 88),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u15 Z531 15),Z3743,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1427,(R Z5327 u90 90),Z1427,Z1427⟩,⟨(R u76 Z2275 76),Z6332,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u127 Z3063 127),(R (R Z7496 u24 24) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z702,(R (R Z4012 u36 36) u100 100),Z702,Z702⟩,⟨(R Z1552 u90 90),(R Z5531 u90 90),(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨Z2491,Z6536,Z2491,Z2491⟩,⟨Z3201,(R (R Z7560 u24 24) u88 88),Z3201,Z3201⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u63 Z3247 63),Z7636,(R u1 Z12 1)⟩,⟨(R u15 Z732 15),(R (R Z4329 u36 36) u100 100),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1655,(R (R Z5598 u36 36) u100 100),Z1655,Z1655⟩,⟨(R u113 Z2527 113),Z6588,(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3378,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u84 (R u82 Z1011 82) 84),Z4708,(R u84 (R u82 Z1011 82) 84),(R u84 (R u82 Z1011 82) 84)⟩,⟨(R (R u102 Z1975 102) u118 118),Z5859,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u49 Z2718 49),Z6852,(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨Z386,Z3616,Z386,Z386⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z5103 u90 90),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R u106 Z2174 106),Z6135,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u113 Z2946 113),(R (R Z7293 u24 24) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u76 Z606 76),Z3793,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1482,(R (R Z5379 u36 36) u100 100),Z1482,Z1482⟩,⟨Z2348,(R (R Z6373 u24 24) u88 88),Z2348,Z2348⟩,⟨Z3095,(R (R Z7516 u24 24) u88 88),Z3095,Z3095⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u127 Z3263 127),(R Z7683 u118 118),(R u1 Z37 1)⟩,⟨(R u79 Z753 79),Z4424,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R Z5670 u36 36) u100 100),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u113 Z2569 113),Z6639,(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R Z269 u38 38),Z3455,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1059,Z4798,Z1059,Z1059⟩,⟨Z2013,Z5955,Z2013,Z2013⟩,⟨(R Z2777 u38 38),(R (R Z6952 u24 24) u88 88),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u65 Z437 65),Z3661,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1313 u18 18),(R (R Z5138 u36 36) u100 100),(R Z1313 u18 18),(R Z1313 u18 18)⟩,⟨Z2191,(R (R Z6238 u24 24) u88 88),Z2191,Z2191⟩,⟨(R Z2988 u42 42),Z7359,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u15 Z630 15),Z3832,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1507,Z5459,Z1507,Z1507⟩,⟨(R u102 Z2383 102),(R (R (R Z6393 u24 24) u88 88) u118 118),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3126 63),(R (R Z7532 u24 24) u88 88),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u127 Z3295 127),Z7724,(R u1 Z89 1)⟩,⟨(R u79 (R u76 Z790 76) 79),Z4512,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R Z1814 u100 100),Z5752,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2622 113),Z6700,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨Z300,Z3521,Z300,Z300⟩,⟨(R u82 Z1119 82),Z4857,(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨(R u102 Z2060 102),Z6028,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u127 Z2846 127),Z7000,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u76 Z486 76),Z3706,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1390,Z5185,Z1390,Z1390⟩,⟨Z2240,(R (R Z6294 u24 24) u88 88),Z2240,Z2240⟩,⟨(R u63 Z3025 63),(R Z7432 u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z680,Z3874,Z680,Z680⟩,⟨Z1530,Z5508,Z1530,Z1530⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6452,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3177,(R (R Z7548 u24 24) u88 88),Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3327,Z7778,(R (R Z162 u12 12) u20 20)⟩,⟨(R Z940 u20 20),(R (R Z4584 u36 36) u100 100),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1912,(R (R Z5783 u36 36) u100 100),Z1912,Z1912⟩,⟨(R (R Z2672 u20 20) u36 36),(R (R Z6793 u24 24) u88 88),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩⟩,⟨⟨(R u79 Z344 79),Z3572,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1235,Z4901,Z1235,Z1235⟩,⟨(R u106 Z2116 106),Z6076,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R Z2906 u118 118),(R (R (R Z7093 u24 24) u88 88) u118 118),(R Z2906 u118 118),(R Z2906 u118 118)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z3749,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u84 (R u76 Z1437 76) 84),(R Z5336 u90 90),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R u106 (R u76 Z2284 76) 106),(R (R Z6350 u24 24) u88 88),(R u106 (R u76 Z2284 76) 106),(R u106 (R u76 Z2284 76) 106)⟩,⟨Z3075,(R (R Z7500 u24 24) u88 88),Z3075,Z3075⟩⟩,⟨⟨Z708,(R Z4135 u90 90),Z708,Z708⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5541 u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2501,Z6547,Z2501,Z2501⟩,⟨Z3213,(R (R (R Z7564 u24 24) u88 88) u118 118),Z3213,Z3213⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u127 Z3251 127),Z7640,(R u65 Z20 65)⟩,⟨(R u15 Z741 15),(R Z4371 u90 90),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5614 u36 36) u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2532 113),Z6603,(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3397,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1023,Z4728,Z1023,Z1023⟩,⟨Z1983,Z5866,Z1983,Z1983⟩,⟨(R u113 Z2743 113),(R (R Z6887 u24 24) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R Z403 u88 88),Z3620,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1291,(R Z5109 u90 90),Z1291,Z1291⟩,⟨(R u106 Z2178 106),Z6143,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u113 Z2955 113),(R (R Z7310 u24 24) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u76 Z611 76),Z3810,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1494,Z5411,Z1494,Z1494⟩,⟨Z2364,(R (R Z6378 u24 24) u88 88),Z2364,Z2364⟩,⟨Z3108,(R (R (R Z7520 u24 24) u88 88) u118 118),Z3108,Z3108⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u63 Z3267 63),Z7693,(R u1 Z44 1)⟩,⟨Z758,Z4452,Z758,Z758⟩,⟨Z1765,Z5707,Z1765,Z1765⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6652,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩⟩,⟨⟨(R Z273 u38 38),Z3462,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R Z1072 u81 81),(R Z4815 u90 90),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨Z2025,Z5972,Z2025,Z2025⟩,⟨(R u63 Z2811 63),(R (R Z6956 u24 24) u88 88),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u65 Z447 65),Z3668,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1349,Z5147,Z1349,Z1349⟩,⟨Z2198,Z6256,Z2198,Z2198⟩,⟨Z2992,(R (R Z7401 u24 24) u88 88),Z2992,Z2992⟩⟩,⟨⟨(R u79 Z646 79),Z3847,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1511,(R (R Z5467 u36 36) u100 100),Z1511,Z1511⟩,⟨(R u102 Z2389 102),(R (R Z6398 u24 24) u88 88),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u63 Z3137 63),(R (R Z7536 u24 24) u88 88),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u127 Z3299 127),Z7729,(R u1 Z103 1)⟩,⟨(R u79 Z794 79),(R (R Z4560 u36 36) u100 100),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1885,(R (R Z5765 u36 36) u100 100),Z1885,Z1885⟩,⟨(R u113 Z2633 113),(R Z6712 u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3536,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1142,(R (R Z4863 u36 36) u100 100),Z1142,Z1142⟩,⟨(R u102 Z2072 102),Z6042,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u127 Z2852 127),(R (R Z7068 u24 24) u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u106 (R u76 Z498 76) 106),Z3725,(R u106 (R u76 Z498 76) 106),(R u106 (R u76 Z498 76) 106)⟩,⟨Z1395,Z5190,Z1395,Z1395⟩,⟨(R (R Z2263 u36 36) u42 42),Z6310,(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨(R u127 Z3045 127),Z7461,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z689,Z3879,Z689,Z689⟩,⟨Z1540,(R Z5516 u90 90),Z1540,Z1540⟩,⟨Z2465,Z6476,Z2465,Z2465⟩,⟨Z3191,(R (R Z7552 u24 24) u88 88),Z3191,Z3191⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),Z3335,Z7826,(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨(R u84 Z950 84),Z4628,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u102 Z1952 102),(R (R Z5787 u36 36) u100 100),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u84 Z2682 84),(R (R Z6797 u24 24) u88 88),(R u84 Z2682 84),(R u84 Z2682 84)⟩⟩,⟨⟨Z354,Z3581,Z354,Z354⟩,⟨Z1241,Z5077,Z1241,Z1241⟩,⟨Z2135,Z6090,Z2135,Z2135⟩,⟨(R Z2910 u88 88),Z7111,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u79 Z555 79),Z3760,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1447,(R (R Z5342 u36 36) u100 100),Z1447,Z1447⟩,⟨Z2303,(R (R Z6356 u24 24) u88 88),Z2303,Z2303⟩,⟨Z3082,(R (R Z7504 u24 24) u88 88),Z3082,Z3082⟩⟩,⟨⟨Z714,(R (R Z4152 u36 36) u100 100),Z714,Z714⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z5547 u36 36) u90 90) u100 100),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2505,Z6555,Z2505,Z2505⟩,⟨(R Z3224 u118 118),Z7571,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3229 u118 118),Z7591,(R u1 Z4 1)⟩,⟨Z719,Z4180,Z719,Z719⟩,⟨Z1629,(R Z5563 u90 90),Z1629,Z1629⟩,⟨(R u49 Z2515 49),(R Z6564 u118 118),(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨(R u84 (R u76 Z181 76) 84),Z3355,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R Z969 u81 81),Z4648,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u102 Z1961 102),Z5828,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨Z2700,(R (R Z6802 u24 24) u88 88),Z2700,Z2700⟩⟩,⟨⟨Z371,Z3591,Z371,Z371⟩,⟨Z1260,(R Z5088 u90 90),Z1260,Z1260⟩,⟨(R u106 Z2167 106),(R (R Z6113 u24 24) u88 88),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u49 Z2921 49),Z7129,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u76 Z595 76),Z3765,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1465,Z5362,Z1465,Z1465⟩,⟨Z2321,(R (R Z6363 u24 24) u88 88),Z2321,Z2321⟩,⟨Z3087,(R (R Z7509 u24 24) u88 88),Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u127 Z3256 127),Z7667,(R u65 Z27 65)⟩,⟨(R u79 Z746 79),(R (R (R Z4384 u36 36) u90 90) u100 100),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5650,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2541,Z6619,Z2541,Z2541⟩⟩,⟨⟨(R u65 Z239 65),Z3417,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1048,Z4757,Z1048,Z1048⟩,⟨Z2001,Z5871,Z2001,Z2001⟩,⟨Z2757,(R (R Z6932 u24 24) u88 88),Z2757,Z2757⟩⟩,⟨⟨(R u1 Z411 1),Z3639,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1300,Z5116,Z1300,Z1300⟩,⟨(R u106 Z2183 106),Z6155,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z2966,(R (R Z7316 u24 24) u88 88),Z2966,Z2966⟩⟩,⟨⟨(R u76 Z616 76),Z3817,(R u76 Z616 76),(R u76 Z616 76)⟩,⟨Z1500,(R Z5420 u90 90),Z1500,Z1500⟩,⟨(R u102 Z2376 102),(R (R Z6386 u24 24) u88 88),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3119,(R (R Z7525 u24 24) u88 88),Z3119,Z3119⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u63 Z3272 63),Z7709,(R u65 Z66 65)⟩,⟨(R u15 Z767 15),(R (R Z4476 u36 36) u100 100),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1789 u36 36),(R (R Z5714 u36 36) u100 100),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2597 49),Z6672,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u102 Z286 102),Z3498,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1085,(R Z4825 u90 90),Z1085,Z1085⟩,⟨Z2038,Z5988,Z2038,Z2038⟩,⟨(R u63 Z2823 63),Z6975,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨Z459,Z3688,Z459,Z459⟩,⟨Z1366,(R (R Z5154 u36 36) u100 100),Z1366,Z1366⟩,⟨Z2214,Z6276,Z2214,Z2214⟩,⟨(R u106 Z3005 106),(R (R Z7406 u24 24) u88 88),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u79 Z658 79),Z3860,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1516,(R (R Z5472 u36 36) u100 100),Z1516,Z1516⟩,⟨(R u102 Z2394 102),Z6410,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3154 127),(R (R Z7541 u24 24) u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3319,Z7743,(R u65 Z126 65)⟩,⟨(R u84 (R u82 Z903 82) 84),(R (R Z4575 u36 36) u100 100),(R u84 (R u82 Z903 82) 84),(R u84 (R u82 Z903 82) 84)⟩,⟨Z1897,(R (R Z5776 u36 36) u100 100),Z1897,Z1897⟩,⟨Z2647,(R (R Z6734 u24 24) u88 88),Z2647,Z2647⟩⟩,⟨⟨(R u79 Z328 79),Z3555,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1168,Z4879,Z1168,Z1168⟩,⟨(R Z2105 u42 42),Z6052,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z2871,(R (R Z7086 u24 24) u88 88),Z2871,Z2871⟩⟩,⟨⟨(R u15 Z525 15),Z3739,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R (R Z1419 u12 12) u20 20),(R (R Z5317 u36 36) u100 100),(R (R Z1419 u12 12) u20 20),(R (R Z1419 u12 12) u20 20)⟩,⟨(R u106 Z2269 106),Z6324,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u127 Z3057 127),(R (R Z7493 u24 24) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z694,Z3885,Z694,Z694⟩,⟨(R Z1548 u90 90),(R (R (R Z5522 u36 36) u90 90) u100 100),(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨Z2477,Z6503,Z2477,Z2477⟩,⟨Z3198,(R (R Z7557 u24 24) u88 88),Z3198,Z3198⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u63 Z3237 63),Z7633,(R u1 Z8 1)⟩,⟨Z723,(R (R Z4273 u36 36) u100 100),Z723,Z723⟩,⟨Z1645,(R Z5583 u90 90),Z1645,Z1645⟩,⟨(R u49 Z2524 49),Z6580,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3373,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u84 Z1005 84),Z4692,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R (R u102 Z1971 102) u118 118),Z5836,(R (R u102 Z1971 102) u118 118),(R (R u102 Z1971 102) u118 118)⟩,⟨(R u49 Z2707 49),Z6818,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R Z379 u24 24),Z3613,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1280,Z5100,Z1280,Z1280⟩,⟨(R u106 Z2171 106),Z6120,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u49 Z2932 49),Z7154,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u76 Z603 76),Z3773,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1479,(R (R Z5376 u36 36) u100 100),Z1479,Z1479⟩,⟨Z2344,(R (R Z6370 u24 24) u88 88),Z2344,Z2344⟩,⟨Z3092,(R (R Z7513 u24 24) u88 88),Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),(R u127 Z3260 127),Z7672,(R (R u65 Z34 65) u81 81)⟩,⟨(R u79 Z750 79),(R Z4408 u90 90),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),Z5662,(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u49 Z2546 49),Z6632,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨Z258,Z3451,Z258,Z258⟩,⟨Z1053,Z4766,Z1053,Z1053⟩,⟨Z2007,(R (R Z5899 u24 24) u88 88),Z2007,Z2007⟩,⟨Z2771,(R (R Z6949 u24 24) u88 88),Z2771,Z2771⟩⟩,⟨⟨(R u1 Z424 1),Z3647,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1309 u18 18),Z5135,(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨(R u106 Z2187 106),(R Z6164 u118 118),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z2978,(R Z7341 u118 118),Z2978,Z2978⟩⟩,⟨⟨(R u15 Z620 15),Z3829,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1504,Z5441,Z1504,Z1504⟩,⟨(R u106 Z2380 106),(R (R Z6390 u24 24) u88 88),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3123,(R (R (R Z7529 u24 24) u88 88) u118 118),Z3123,Z3123⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u127 Z3292 127),Z7717,(R u65 Z70 65)⟩,⟨(R u79 Z787 79),Z4500,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1810,Z5748,Z1810,Z1810⟩,⟨(R u49 Z2610 49),(R Z6684 u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u102 Z291 102),Z3506,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u82 Z1107 82),Z4836,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R (R Z2056 u36 36) u38 38),Z6015,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u127 Z2837 127),Z6988,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R (R Z483 u12 12) u42 42),Z3701,(R (R Z483 u12 12) u42 42),(R (R Z483 u12 12) u42 42)⟩,⟨Z1382,Z5168,Z1382,Z1382⟩,⟨Z2236,(R Z6287 u118 118),Z2236,Z2236⟩,⟨(R u63 Z3019 63),(R (R Z7410 u24 24) u88 88),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z671,Z3866,Z671,Z671⟩,⟨Z1520,Z5504,Z1520,Z1520⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6428,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3165 127),(R (R Z7545 u24 24) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3324,(R Z7766 u118 118),(R u65 Z130 65)⟩,⟨Z934,(R (R Z4580 u36 36) u100 100),Z934,Z934⟩,⟨(R u102 Z1905 102),(R (R Z5780 u36 36) u100 100),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R Z2669 u20 20),Z6775,(R Z2669 u20 20),(R Z2669 u20 20)⟩⟩,⟨⟨(R u79 Z340 79),Z3563,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1179 u88 88),Z4897,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u106 Z2112 106),Z6067,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R Z2885 u24 24),(R (R Z7090 u24 24) u88 88),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R Z536 u12 12),Z3745,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u84 (R u76 Z1428 76) 84),(R Z5328 u90 90),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨(R u76 Z2278 76),Z6336,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3068,(R (R Z7497 u24 24) u88 88),Z3068,Z3068⟩⟩,⟨⟨Z703,Z4032,Z703,Z703⟩,⟨Z1553,(R (R (R Z5532 u36 36) u90 90) u100 100),Z1553,Z1553⟩,⟨Z2494,Z6539,Z2494,Z2494⟩,⟨Z3203,(R (R Z7561 u24 24) u88 88),Z3203,Z3203⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u127 Z3248 127),Z7637,(R u1 Z15 1)⟩,⟨(R u15 Z735 15),(R (R Z4331 u36 36) u100 100),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1656 u88 88),Z5605,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2528 113),(R Z6595 u118 118),(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3380,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u84 (R u82 Z1012 82) 84),Z4712,(R u84 (R u82 Z1012 82) 84),(R u84 (R u82 Z1012 82) 84)⟩,⟨(R (R u102 Z1976 102) u118 118),Z5863,(R (R u102 Z1976 102) u118 118),(R (R u102 Z1976 102) u118 118)⟩,⟨(R u49 Z2719 49),Z6859,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z390,Z3617,Z390,Z390⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z5104 u90 90),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R u106 Z2175 106),Z6136,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u113 Z2947 113),(R (R Z7307 u24 24) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u76 Z607 76),Z3794,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1490,(R (R Z5380 u36 36) u100 100),Z1490,Z1490⟩,⟨Z2351,(R (R Z6374 u24 24) u88 88),Z2351,Z2351⟩,⟨Z3096,(R (R Z7517 u24 24) u88 88),Z3096,Z3096⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3264,Z7684,(R u1 Z39 1)⟩,⟨(R u79 Z754 79),(R (R Z4432 u36 36) u100 100),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z5671 u36 36) u100 100),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u113 Z2570 113),Z6643,(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R Z270 u38 38),Z3456,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1063,(R (R Z4803 u36 36) u100 100),Z1063,Z1063⟩,⟨Z2016,Z5956,Z2016,Z2016⟩,⟨(R Z2778 u38 38),(R (R Z6953 u24 24) u88 88),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u65 Z440 65),Z3663,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1314 u18 18),Z5144,(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨Z2192,(R (R Z6240 u24 24) u88 88),Z2192,Z2192⟩,⟨(R Z2989 u42 42),(R (R Z7398 u24 24) u88 88),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u15 Z631 15),Z3842,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1508,Z5462,Z1508,Z1508⟩,⟨(R u106 (R u102 Z2385 102) 106),(R (R (R Z6394 u24 24) u88 88) u118 118),(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨(R u63 Z3127 63),(R (R Z7533 u24 24) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u127 Z3296 127),Z7726,(R u1 Z90 1)⟩,⟨(R u79 (R u76 Z791 76) 79),(R (R Z4513 u36 36) u100 100),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R Z1815 u100 100),(R (R Z5762 u36 36) u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2623 113),(R Z6702 u118 118),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u15 Z302 15),Z3524,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R (R Z1126 u88 88) u118 118),Z4858,(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨Z2064,Z6031,Z2064,Z2064⟩,⟨(R u127 Z2847 127),Z7018,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u106 (R u76 Z489 76) 106),Z3716,(R u106 (R u76 Z489 76) 106),(R u106 (R u76 Z489 76) 106)⟩,⟨Z1392,Z5187,Z1392,Z1392⟩,⟨Z2241,(R (R Z6296 u24 24) u88 88),Z2241,Z2241⟩,⟨(R u63 Z3031 63),Z7436,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z682,Z3875,Z682,Z682⟩,⟨Z1534,(R Z5509 u90 90),Z1534,Z1534⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6460,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3182,(R (R Z7549 u24 24) u88 88),Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3328,Z7819,(R (R Z163 u12 12) u36 36)⟩,⟨(R Z941 u20 20),(R (R Z4585 u36 36) u100 100),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1913,(R (R Z5784 u36 36) u100 100),Z1913,Z1913⟩,⟨(R (R Z2673 u20 20) u36 36),(R (R Z6794 u24 24) u88 88),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩⟩,⟨⟨(R u79 Z346 79),Z3575,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1236,Z4902,Z1236,Z1236⟩,⟨(R u106 Z2119 106),Z6079,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R (R Z2907 u88 88) u118 118),(R (R Z7094 u24 24) u88 88),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z3756,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u84 Z1438 84),(R Z5339 u90 90),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u76 Z2287 76),(R (R Z6352 u24 24) u88 88),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3079,(R (R Z7501 u24 24) u88 88),Z3079,Z3079⟩⟩,⟨⟨Z709,(R Z4136 u90 90),Z709,Z709⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5543 u36 36) u90 90) u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2502,Z6548,Z2502,Z2502⟩,⟨Z3216,(R (R Z7565 u24 24) u88 88),Z3216,Z3216⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 Z3252 127),(R Z7641 u118 118),(R u65 Z21 65)⟩,⟨(R u79 Z742 79),(R Z4372 u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5615 u36 36) u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2534 113),Z6607,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3399,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1025,Z4731,Z1025,Z1025⟩,⟨Z1984,Z5867,Z1984,Z1984⟩,⟨(R u113 Z2744 113),Z6889,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z404 u88 88),Z3632,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1292,(R Z5110 u90 90),Z1292,Z1292⟩,⟨(R u106 Z2179 106),Z6144,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u113 Z2956 113),(R (R Z7311 u24 24) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u76 Z612 76),Z3811,(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1495,Z5413,Z1495,Z1495⟩,⟨(R (R Z2369 u38 38) u42 42),(R (R Z6380 u24 24) u88 88),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3111,(R (R Z7521 u24 24) u88 88),Z3111,Z3111⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u63 Z3268 63),Z7697,(R u65 Z62 65)⟩,⟨(R u15 Z760 15),Z4456,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1783,(R (R Z5709 u36 36) u100 100),Z1783,Z1783⟩,⟨(R u113 (R u82 Z2577 82) 113),Z6656,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩⟩,⟨⟨(R u102 Z277 102),Z3463,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R Z1074 u81 81),(R (R (R Z4816 u36 36) u90 90) u100 100),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z2027,(R (R Z5974 u24 24) u88 88),Z2027,Z2027⟩,⟨(R u63 Z2814 63),(R (R (R Z6957 u24 24) u88 88) u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z449 65),Z3670,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1350,(R (R Z5149 u36 36) u100 100),Z1350,Z1350⟩,⟨Z2203,Z6260,Z2203,Z2203⟩,⟨(R u106 Z2994 106),(R (R Z7402 u24 24) u88 88),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u79 Z647 79),Z3848,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1512,(R (R Z5468 u36 36) u100 100),Z1512,Z1512⟩,⟨Z2390,(R (R Z6399 u24 24) u88 88),Z2390,Z2390⟩,⟨(R u63 Z3140 63),(R (R (R Z7537 u24 24) u88 88) u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u127 Z3300 127),(R Z7730 u118 118),(R u1 Z104 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4565 u36 36) u100 100),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1892 u38 38),(R (R Z5766 u36 36) u100 100),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2634 113),(R (R Z6717 u24 24) u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u15 Z314 15),Z3540,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R Z1150 u24 24),(R (R Z4864 u36 36) u100 100),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R Z2081 u100 100),(R (R Z6045 u24 24) u88 88),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2855,(R (R Z7082 u24 24) u88 88),Z2855,Z2855⟩⟩,⟨⟨(R u106 (R u76 Z500 76) 106),Z3726,(R u106 (R u76 Z500 76) 106),(R u106 (R u76 Z500 76) 106)⟩,⟨Z1398,Z5191,Z1398,Z1398⟩,⟨(R (R (R Z2264 u12 12) u36 36) u42 42),Z6311,(R (R (R Z2264 u12 12) u36 36) u42 42),(R (R (R Z2264 u12 12) u36 36) u42 42)⟩,⟨(R u127 Z3049 127),(R Z7472 u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z690,Z3880,Z690,Z690⟩,⟨Z1541,(R Z5517 u90 90),Z1541,Z1541⟩,⟨Z2466,(R Z6487 u118 118),Z2466,Z2466⟩,⟨Z3194,(R (R Z7553 u24 24) u88 88),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R (R (R Z167 u12 12) u20 20) u36 36),Z3341,Z7831,(R (R (R Z167 u12 12) u20 20) u36 36)⟩,⟨(R u84 Z951 84),Z4636,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u102 Z1954 102),(R (R Z5788 u36 36) u100 100),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u84 Z2686 84),(R (R Z6798 u24 24) u88 88),(R u84 Z2686 84),(R u84 Z2686 84)⟩⟩,⟨⟨Z357,Z3582,Z357,Z357⟩,⟨Z1242,(R (R Z5078 u36 36) u100 100),Z1242,Z1242⟩,⟨(R u106 Z2163 106),Z6091,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R (R Z2911 u88 88) u118 118),Z7114,(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩⟩,⟨⟨(R u79 Z556 79),Z3761,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1452,Z5348,Z1452,Z1452⟩,⟨Z2304,(R (R Z6358 u24 24) u88 88),Z2304,Z2304⟩,⟨Z3083,(R (R Z7505 u24 24) u88 88),Z3083,Z3083⟩⟩,⟨⟨Z715,Z4160,Z715,Z715⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z5548 u36 36) u90 90) u100 100),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2509 49),Z6556,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R Z3225 u118 118),Z7575,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u63 Z3232 63),Z7594,(R u1 Z5 1)⟩,⟨Z720,Z4181,Z720,Z720⟩,⟨(R Z1630 u24 24),(R Z5577 u90 90),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2518 49),Z6566,(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨(R u84 (R u76 Z184 76) 84),Z3357,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R u84 (R u82 Z998 82) 84),Z4676,(R u84 (R u82 Z998 82) 84),(R u84 (R u82 Z998 82) 84)⟩,⟨(R u102 Z1963 102),Z5833,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u49 Z2701 49),(R (R Z6803 u24 24) u88 88),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R Z376 u24 24),Z3593,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1273,Z5091,Z1273,Z1273⟩,⟨(R u106 Z2168 106),(R (R Z6114 u24 24) u88 88),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u49 Z2926 49),Z7134,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u76 Z600 76),Z3767,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨Z1470,(R (R Z5363 u36 36) u100 100),Z1470,Z1470⟩,⟨Z2339,(R (R Z6364 u24 24) u88 88),Z2339,Z2339⟩,⟨Z3088,(R (R (R Z7510 u24 24) u88 88) u118 118),Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u127 Z3257 127),Z7668,(R u65 Z28 65)⟩,⟨(R u79 Z747 79),(R Z4392 u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5653 u36 36) u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2542 49),(R Z6623 u118 118),(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨Z244,Z3418,Z244,Z244⟩,⟨Z1049,(R (R Z4758 u36 36) u100 100),Z1049,Z1049⟩,⟨Z2002,Z5872,Z2002,Z2002⟩,⟨Z2762,(R (R Z6946 u24 24) u88 88),Z2762,Z2762⟩⟩,⟨⟨(R u1 Z414 1),Z3641,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1301,Z5127,Z1301,Z1301⟩,⟨(R u106 Z2184 106),Z6156,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨Z2969,(R (R Z7317 u24 24) u88 88),Z2969,Z2969⟩⟩,⟨⟨(R u76 Z617 76),Z3823,(R u76 Z617 76),(R u76 Z617 76)⟩,⟨Z1501,(R (R (R Z5421 u36 36) u90 90) u100 100),Z1501,Z1501⟩,⟨Z2377,(R (R Z6387 u24 24) u88 88),Z2377,Z2377⟩,⟨Z3120,(R (R Z7526 u24 24) u88 88),Z3120,Z3120⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R u63 Z3273 63),Z7712,(R u82 (R u65 Z67 65) 82)⟩,⟨(R u15 Z768 15),Z4484,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1791,(R (R Z5715 u36 36) u100 100),Z1791,Z1791⟩,⟨(R u49 Z2598 49),Z6675,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u102 Z288 102),Z3500,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1086,Z4827,Z1086,Z1086⟩,⟨Z2039,Z5992,Z2039,Z2039⟩,⟨(R u63 Z2824 63),Z6978,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z465,Z3691,Z465,Z465⟩,⟨Z1369,(R (R Z5155 u36 36) u100 100),Z1369,Z1369⟩,⟨Z2217,Z6279,Z2217,Z2217⟩,⟨(R u106 Z3008 106),(R (R Z7407 u24 24) u88 88),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u79 Z659 79),Z3861,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1517,Z5486,Z1517,Z1517⟩,⟨Z2401,Z6412,Z2401,Z2401⟩,⟨(R u127 Z3162 127),(R (R Z7542 u24 24) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3320,Z7745,(R u65 Z127 65)⟩,⟨(R u84 (R u82 Z906 82) 84),(R (R Z4576 u36 36) u100 100),(R u84 (R u82 Z906 82) 84),(R u84 (R u82 Z906 82) 84)⟩,⟨(R u102 Z1899 102),(R (R Z5777 u36 36) u100 100),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2652,Z6737,Z2652,Z2652⟩⟩,⟨⟨(R u79 Z331 79),Z3557,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1171,Z4881,Z1171,Z1171⟩,⟨(R Z2107 u42 42),Z6054,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R Z2882 u24 24),(R (R Z7087 u24 24) u88 88),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R u15 Z529 15),Z3741,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R u84 Z1425 84),Z5321,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u106 Z2271 106),Z6326,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u127 Z3061 127),(R (R Z7494 u24 24) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z695,Z3886,Z695,Z695⟩,⟨(R Z1549 u90 90),(R Z5528 u90 90),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨Z2478,Z6508,Z2478,Z2478⟩,⟨Z3199,(R (R Z7558 u24 24) u88 88),Z3199,Z3199⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u63 Z3238 63),Z7634,(R u1 Z9 1)⟩,⟨(R u15 Z728 15),(R (R Z4275 u36 36) u100 100),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1653 u88 88),(R Z5585 u90 90),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2525 113),Z6584,(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3375,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u84 Z1006 84),Z4696,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R (R u102 Z1973 102) u118 118),Z5853,(R (R u102 Z1973 102) u118 118),(R (R u102 Z1973 102) u118 118)⟩,⟨(R u49 Z2712 49),Z6821,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨Z380,Z3614,Z380,Z380⟩,⟨(R (R Z1282 u81 81) u90 90),Z5101,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R u106 Z2172 106),Z6131,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u113 Z2940 113),Z7155,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u76 Z604 76),Z3774,(R u76 Z604 76),(R u76 Z604 76)⟩,⟨Z1480,(R (R Z5377 u36 36) u100 100),Z1480,Z1480⟩,⟨Z2345,(R (R Z6371 u24 24) u88 88),Z2345,Z2345⟩,⟨Z3093,(R (R Z7514 u24 24) u88 88),Z3093,Z3093⟩⟩⟩,⟨⟨⟨Z35,(R u127 Z3261 127),(R Z7676 u118 118),Z35⟩,⟨(R u79 Z751 79),(R Z4419 u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R Z5668 u36 36) u100 100),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u49 Z2547 49),Z6635,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨Z261,Z3452,Z261,Z261⟩,⟨Z1057,Z4767,Z1057,Z1057⟩,⟨Z2009,Z5934,Z2009,Z2009⟩,⟨(R Z2774 u38 38),(R (R Z6950 u24 24) u88 88),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u1 Z426 1),Z3649,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1310 u18 18),Z5136,(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨(R u106 Z2188 106),Z6168,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R Z2986 u42 42),Z7349,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u15 Z621 15),Z3830,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1505,(R (R Z5444 u36 36) u100 100),Z1505,Z1505⟩,⟨(R u106 Z2381 106),(R (R Z6391 u24 24) u88 88),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3124,(R (R Z7530 u24 24) u88 88),Z3124,Z3124⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R u127 Z3293 127),Z7719,(R u82 (R u65 Z71 65) 82)⟩,⟨(R u79 Z788 79),Z4504,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1812 u100 100),Z5750,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2619,Z6688,Z2619,Z2619⟩⟩,⟨⟨(R u102 Z293 102),Z3517,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u82 Z1108 82),(R (R Z4849 u36 36) u100 100),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u102 Z2058 102),(R Z6023 u118 118),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u127 Z2840 127),Z6989,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z484 u42 42),Z3703,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1388,Z5180,Z1388,Z1388⟩,⟨Z2237,(R Z6288 u118 118),Z2237,Z2237⟩,⟨(R u63 Z3023 63),Z7423,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z676,Z3868,Z676,Z676⟩,⟨Z1528,Z5505,Z1528,Z1528⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6448,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3166 127),(R (R Z7546 u24 24) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨Z139,Z3325,Z7767,Z139⟩,⟨Z935,(R (R Z4581 u36 36) u100 100),Z935,Z935⟩,⟨(R u102 Z1906 102),(R (R Z5781 u36 36) u100 100),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R (R Z2670 u20 20) u36 36),(R (R Z6779 u24 24) u88 88),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩⟩,⟨⟨(R u79 Z341 79),Z3566,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1180 u88 88),Z4899,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u106 Z2113 106),Z6068,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z2891,(R (R Z7091 u24 24) u88 88),Z2891,Z2891⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z3746,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u84 Z1429 84),(R Z5329 u90 90),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u106 Z2280 106),(R Z6343 u118 118),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3071,(R (R Z7498 u24 24) u88 88),Z3071,Z3071⟩⟩,⟨⟨Z705,Z4036,Z705,Z705⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5538 u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2497,Z6542,Z2497,Z2497⟩,⟨Z3209,(R (R (R Z7562 u24 24) u88 88) u118 118),Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u127 Z3249 127),Z7638,(R u1 Z18 1)⟩,⟨(R u15 Z738 15),(R (R Z4332 u36 36) u100 100),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R Z1657 u88 88),(R (R Z5609 u36 36) u100 100),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2530 113),(R Z6596 u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3392,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u84 Z1016 84),Z4716,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1977,Z5864,Z1977,Z1977⟩,⟨(R u113 Z2738 113),Z6870,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R Z400 u88 88),Z3618,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R Z1287 u81 81),(R (R (R Z5105 u36 36) u90 90) u100 100),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u106 Z2176 106),Z6139,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u113 Z2952 113),(R (R Z7308 u24 24) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u76 Z609 76),Z3797,(R u76 Z609 76),(R u76 Z609 76)⟩,⟨Z1491,(R (R Z5381 u36 36) u100 100),Z1491,Z1491⟩,⟨Z2352,(R (R Z6375 u24 24) u88 88),Z2352,Z2352⟩,⟨Z3097,(R (R Z7518 u24 24) u88 88),Z3097,Z3097⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u63 Z3265 63),(R Z7685 u118 118),(R u1 Z40 1)⟩,⟨(R u79 Z755 79),Z4440,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u106 (R u102 Z1755 102) 106),Z5683,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u113 (R u82 Z2571 82) 113),(R Z6647 u118 118),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩⟩,⟨⟨(R Z271 u38 38),Z3458,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R Z1070 u81 81),Z4811,(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨Z2022,Z5959,Z2022,Z2022⟩,⟨(R Z2779 u38 38),(R (R Z6954 u24 24) u88 88),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u65 Z441 65),Z3665,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1341,Z5145,Z1341,Z1341⟩,⟨Z2193,Z6244,Z2193,Z2193⟩,⟨(R Z2990 u42 42),(R (R Z7399 u24 24) u88 88),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u15 Z634 15),Z3843,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1509,Z5463,Z1509,Z1509⟩,⟨(R u106 Z2386 106),(R (R (R Z6395 u24 24) u88 88) u118 118),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u63 Z3128 63),(R (R Z7534 u24 24) u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u127 Z3297 127),Z7727,(R u1 Z91 1)⟩,⟨(R u79 Z792 79),(R (R Z4515 u36 36) u100 100),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1817,(R (R Z5763 u36 36) u100 100),Z1817,Z1817⟩,⟨(R u113 Z2624 113),(R Z6703 u118 118),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3525,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1129,(R (R Z4860 u36 36) u100 100),Z1129,Z1129⟩,⟨(R u102 Z2070 102),Z6039,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u127 Z2849 127),(R (R Z7054 u24 24) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u106 Z492 106),Z3719,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1393,Z5188,Z1393,Z1393⟩,⟨Z2242,Z6304,Z2242,Z2242⟩,⟨(R u63 Z3036 63),Z7445,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z684,Z3876,Z684,Z684⟩,⟨Z1535,(R Z5510 u90 90),Z1535,Z1535⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6463,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3185,(R (R (R Z7550 u24 24) u88 88) u118 118),Z3185,Z3185⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3331,Z7824,(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z948 84),(R (R Z4587 u36 36) u100 100),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1923,(R (R Z5785 u36 36) u100 100),Z1923,Z1923⟩,⟨Z2678,(R (R Z6795 u24 24) u88 88),Z2678,Z2678⟩⟩,⟨⟨Z349,Z3578,Z349,Z349⟩,⟨Z1238,Z4903,Z1238,Z1238⟩,⟨Z2121,Z6083,Z2121,Z2121⟩,⟨(R (R Z2908 u88 88) u118 118),Z7104,(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩⟩,⟨⟨(R u79 Z550 79),Z3758,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u76 Z1439 76),Z5340,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2295,(R (R Z6353 u24 24) u88 88),Z2295,Z2295⟩,⟨Z3080,(R (R Z7502 u24 24) u88 88),Z3080,Z3080⟩⟩,⟨⟨Z711,Z4140,Z711,Z711⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R (R Z5545 u36 36) u90 90) u100 100),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2503,Z6551,Z2503,Z2503⟩,⟨Z3219,(R (R (R Z7566 u24 24) u88 88) u118 118),Z3219,Z3219⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u127 Z3253 127),Z7642,(R u65 Z23 65)⟩,⟨(R u79 Z743 79),(R Z4376 u90 90),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5616 u36 36) u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2535 113),Z6611,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3412,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1032,Z4732,Z1032,Z1032⟩,⟨Z1989,Z5868,Z1989,Z1989⟩,⟨(R u113 Z2745 113),Z6894,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z405 u88 88),Z3633,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1294,(R Z5111 u90 90),Z1294,Z1294⟩,⟨(R u106 Z2180 106),Z6147,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u113 Z2958 113),(R (R Z7313 u24 24) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u76 Z613 76),Z3813,(R u76 Z613 76),(R u76 Z613 76)⟩,⟨Z1496,Z5414,Z1496,Z1496⟩,⟨(R (R Z2370 u38 38) u42 42),(R (R Z6381 u24 24) u88 88),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3113,(R (R Z7522 u24 24) u88 88),Z3113,Z3113⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u63 Z3269 63),Z7701,(R u65 Z63 65)⟩,⟨(R u15 Z761 15),Z4460,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1786 u36 36),(R (R Z5711 u36 36) u100 100),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2594,Z6659,Z2594,Z2594⟩⟩,⟨⟨Z281,Z3464,Z281,Z281⟩,⟨(R Z1075 u81 81),(R Z4818 u90 90),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2028,(R (R Z5976 u24 24) u88 88),Z2028,Z2028⟩,⟨(R u63 Z2815 63),(R (R Z6958 u24 24) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z450 65),Z3680,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1351,(R (R Z5151 u36 36) u100 100),Z1351,Z1351⟩,⟨Z2204,Z6264,Z2204,Z2204⟩,⟨(R u106 Z2997 106),(R (R Z7403 u24 24) u88 88),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u79 Z648 79),Z3849,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1513,(R (R Z5469 u36 36) u100 100),Z1513,Z1513⟩,⟨(R u106 (R u102 Z2391 102) 106),(R (R Z6400 u24 24) u88 88),(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨(R u127 Z3151 127),(R (R Z7538 u24 24) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3316,Z7731,(R u65 Z115 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4568 u36 36) u100 100),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1893 u38 38),(R (R Z5767 u36 36) u100 100),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2635 113),Z6720,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3542,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R Z1153 u24 24),(R (R Z4865 u36 36) u100 100),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2083,(R (R Z6046 u24 24) u88 88),Z2083,Z2083⟩,⟨Z2859,(R (R Z7083 u24 24) u88 88),Z2859,Z2859⟩⟩,⟨⟨(R u106 Z503 106),Z3729,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1401,Z5192,Z1401,Z1401⟩,⟨(R (R Z2265 u12 12) u42 42),Z6312,(R (R Z2265 u12 12) u42 42),(R (R Z2265 u12 12) u42 42)⟩,⟨(R u127 Z3050 127),(R (R Z7489 u24 24) u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z691,Z3881,Z691,Z691⟩,⟨Z1542,(R Z5518 u90 90),Z1542,Z1542⟩,⟨Z2467,Z6492,Z2467,Z2467⟩,⟨Z3195,(R (R Z7554 u24 24) u88 88),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3351,(R Z7846 u118 118),(R u76 Z172 76)⟩,⟨(R u84 Z952 84),Z4637,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u102 Z1955 102),Z5823,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u84 Z2688 84),(R (R Z6799 u24 24) u88 88),(R u84 Z2688 84),(R u84 Z2688 84)⟩⟩,⟨⟨Z360,Z3586,Z360,Z360⟩,⟨Z1248,Z5083,Z1248,Z1248⟩,⟨(R u106 Z2164 106),(R Z6095 u118 118),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z2912,(R Z7116 u118 118),Z2912,Z2912⟩⟩,⟨⟨(R u79 Z557 79),Z3762,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1454,Z5350,Z1454,Z1454⟩,⟨Z2313,(R (R Z6360 u24 24) u88 88),Z2313,Z2313⟩,⟨Z3084,(R (R Z7506 u24 24) u88 88),Z3084,Z3084⟩⟩,⟨⟨Z716,Z4168,Z716,Z716⟩,⟨Z1606,(R (R (R Z5549 u36 36) u90 90) u100 100),Z1606,Z1606⟩,⟨(R u49 Z2510 49),Z6558,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3226,(R Z7576 u118 118),Z3226,Z3226⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u63 Z3233 63),Z7615,(R u1 Z6 1)⟩,⟨Z721,Z4184,Z721,Z721⟩,⟨(R Z1631 u24 24),(R Z5578 u90 90),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2521 49),Z6568,(R u49 Z2521 49),(R u49 Z2521 49)⟩⟩,⟨⟨Z194,Z3359,Z194,Z194⟩,⟨(R u84 (R u82 Z999 82) 84),Z4680,(R u84 (R u82 Z999 82) 84),(R u84 (R u82 Z999 82) 84)⟩,⟨(R u102 Z1965 102),Z5834,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u49 Z2705 49),(R (R (R Z6804 u24 24) u88 88) u118 118),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R Z377 u24 24),Z3595,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1274,(R (R Z5092 u36 36) u100 100),Z1274,Z1274⟩,⟨(R u106 Z2169 106),(R (R Z6115 u24 24) u88 88),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u49 Z2927 49),Z7142,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u76 Z601 76),Z3769,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨Z1471,Z5371,Z1471,Z1471⟩,⟨Z2342,(R (R Z6366 u24 24) u88 88),Z2342,Z2342⟩,⟨Z3090,(R (R Z7511 u24 24) u88 88),Z3090,Z3090⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u127 Z3258 127),Z7670,(R u65 Z30 65)⟩,⟨(R u79 Z748 79),(R Z4400 u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5659,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2543 49),Z6628,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨Z247,Z3420,Z247,Z247⟩,⟨Z1051,Z4763,Z1051,Z1051⟩,⟨Z2004,Z5882,Z2004,Z2004⟩,⟨Z2764,(R (R Z6947 u24 24) u88 88),Z2764,Z2764⟩⟩,⟨⟨(R u1 Z415 1),Z3642,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1304,(R (R Z5128 u36 36) u100 100),Z1304,Z1304⟩,⟨(R u106 Z2185 106),Z6159,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨Z2972,(R (R (R Z7318 u24 24) u88 88) u118 118),Z2972,Z2972⟩⟩,⟨⟨Z618,Z3826,Z618,Z618⟩,⟨Z1502,(R Z5430 u90 90),Z1502,Z1502⟩,⟨Z2378,(R (R Z6388 u24 24) u88 88),Z2378,Z2378⟩,⟨Z3121,(R (R Z7527 u24 24) u88 88),Z3121,Z3121⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u63 Z3274 63),Z7714,(R u65 Z68 65)⟩,⟨(R u79 (R u76 Z785 76) 79),Z4492,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1808,(R (R Z5716 u36 36) u100 100),Z1808,Z1808⟩,⟨(R u49 Z2607 49),Z6676,(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨(R u102 Z289 102),Z3501,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1096,(R (R Z4828 u36 36) u100 100),Z1096,Z1096⟩,⟨Z2040,Z5996,Z2040,Z2040⟩,⟨(R u63 Z2826 63),(R Z6980 u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z3697,(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,⟨Z1371,(R (R Z5156 u36 36) u100 100),Z1371,Z1371⟩,⟨Z2223,Z6280,Z2223,Z2223⟩,⟨(R Z3013 u90 90),(R (R Z7408 u24 24) u88 88),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u79 Z660 79),Z3863,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1518,Z5499,Z1518,Z1518⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6416,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3163 127),(R (R Z7543 u24 24) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3321,Z7751,(R u65 Z128 65)⟩,⟨(R (R u82 (R Z915 u81 81) 82) u90 90),(R (R Z4577 u36 36) u100 100),(R (R u82 (R Z915 u81 81) 82) u90 90),(R (R u82 (R Z915 u81 81) 82) u90 90)⟩,⟨(R u102 Z1900 102),(R (R Z5778 u36 36) u100 100),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2658,Z6744,Z2658,Z2658⟩⟩,⟨⟨(R u79 Z334 79),Z3560,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1176 u88 88),Z4882,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z2108 u42 42),Z6056,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R Z2883 u24 24),(R (R Z7088 u24 24) u88 88),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u15 Z530 15),Z3742,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u76 Z1426 76),Z5325,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u106 (R u76 Z2272 76) 106),Z6328,(R u106 (R u76 Z2272 76) 106),(R u106 (R u76 Z2272 76) 106)⟩,⟨(R u127 Z3062 127),(R (R Z7495 u24 24) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z697,Z3980,Z697,Z697⟩,⟨(R Z1551 u90 90),(R Z5529 u90 90),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨Z2479,Z6522,Z2479,Z2479⟩,⟨Z3200,(R (R (R Z7559 u24 24) u88 88) u118 118),Z3200,Z3200⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u63 Z3241 63),Z7635,(R u1 Z10 1)⟩,⟨(R u15 Z731 15),(R (R Z4276 u36 36) u100 100),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1654 u88 88),Z5587,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2526 113),Z6587,(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨(R u1 Z212 1),Z3376,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u84 (R u82 Z1010 82) 84),Z4700,(R u84 (R u82 Z1010 82) 84),(R u84 (R u82 Z1010 82) 84)⟩,⟨(R (R u102 Z1974 102) u118 118),Z5856,(R (R u102 Z1974 102) u118 118),(R (R u102 Z1974 102) u118 118)⟩,⟨(R u49 Z2713 49),Z6835,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨Z383,Z3615,Z383,Z383⟩,⟨(R (R Z1283 u81 81) u90 90),(R Z5102 u90 90),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R u106 Z2173 106),Z6132,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u113 Z2943 113),(R Z7170 u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u76 Z605 76),Z3791,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1481,(R (R Z5378 u36 36) u100 100),Z1481,Z1481⟩,⟨Z2347,(R (R Z6372 u24 24) u88 88),Z2347,Z2347⟩,⟨Z3094,(R (R Z7515 u24 24) u88 88),Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u127 Z3262 127),(R Z7680 u118 118),(R u1 Z36 1)⟩,⟨(R u79 Z752 79),(R Z4420 u90 90),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5669 u36 36) u100 100),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2549 49),Z6636,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨Z268,Z3454,Z268,Z268⟩,⟨Z1058,(R (R Z4789 u36 36) u100 100),Z1058,Z1058⟩,⟨Z2010,Z5954,Z2010,Z2010⟩,⟨(R Z2776 u38 38),(R (R Z6951 u24 24) u88 88),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u65 Z434 65),Z3651,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1311,Z5137,Z1311,Z1311⟩,⟨Z2189,Z6236,Z2189,Z2189⟩,⟨Z2987,Z7350,Z2987,Z2987⟩⟩,⟨⟨(R u15 Z622 15),Z3831,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1506,(R (R Z5454 u36 36) u100 100),Z1506,Z1506⟩,⟨(R u102 Z2382 102),(R (R Z6392 u24 24) u88 88),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3125 63),(R (R Z7531 u24 24) u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩⟩,⟨⟨⟨Z88,(R u127 Z3294 127),Z7723,Z88⟩,⟨(R u79 (R u76 Z789 76) 79),Z4508,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R Z1813 u100 100),Z5751,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2621 113),(R Z6695 u118 118),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨Z294,Z3519,Z294,Z294⟩,⟨Z1110,Z4855,Z1110,Z1110⟩,⟨(R u102 Z2059 102),(R Z6024 u118 118),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u127 Z2841 127),Z6998,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R (R Z485 u12 12) u42 42),Z3704,(R (R Z485 u12 12) u42 42),(R (R Z485 u12 12) u42 42)⟩,⟨Z1389,Z5184,Z1389,Z1389⟩,⟨Z2238,Z6292,Z2238,Z2238⟩,⟨(R u63 Z3024 63),Z7426,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z678,Z3873,Z678,Z678⟩,⟨Z1529,Z5506,Z1529,Z1529⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6450,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3175,(R (R Z7547 u24 24) u88 88),Z3175,Z3175⟩⟩⟩,⟨⟨⟨Z141,Z3326,(R Z7768 u118 118),Z141⟩,⟨(R Z938 u20 20),(R (R Z4583 u36 36) u100 100),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u102 Z1907 102),(R (R Z5782 u36 36) u100 100),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R (R Z2671 u20 20) u36 36),Z6781,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩⟩,⟨⟨(R u79 Z343 79),Z3569,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1181,Z4900,Z1181,Z1181⟩,⟨(R u106 Z2115 106),Z6071,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z2902,(R (R Z7092 u24 24) u88 88),Z2902,Z2902⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z3747,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u76 Z1430 76),(R (R (R Z5330 u36 36) u90 90) u100 100),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u106 (R u76 Z2281 76) 106),Z6348,(R u106 (R u76 Z2281 76) 106),(R u106 (R u76 Z2281 76) 106)⟩,⟨Z3073,(R (R (R Z7499 u24 24) u88 88) u118 118),Z3073,Z3073⟩⟩,⟨⟨Z706,Z4047,Z706,Z706⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5539 u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2498,Z6544,Z2498,Z2498⟩,⟨Z3210,(R (R Z7563 u24 24) u88 88),Z3210,Z3210⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u127 Z3250 127),Z7639,(R u65 Z19 65)⟩,⟨(R u15 Z739 15),Z4356,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1659,(R (R Z5613 u36 36) u100 100),Z1659,Z1659⟩,⟨(R u113 Z2531 113),Z6600,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3395,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R u84 Z1021 84) u88 88),Z4720,(R (R u84 Z1021 84) u88 88),(R (R u84 Z1021 84) u88 88)⟩,⟨Z1978,Z5865,Z1978,Z1978⟩,⟨(R u113 Z2739 113),Z6880,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R Z402 u88 88),Z3619,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1289,(R Z5107 u90 90),Z1289,Z1289⟩,⟨(R u106 Z2177 106),Z6140,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u113 Z2953 113),(R (R Z7309 u24 24) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u76 Z610 76),Z3799,(R u76 Z610 76),(R u76 Z610 76)⟩,⟨Z1492,Z5408,Z1492,Z1492⟩,⟨Z2358,(R (R Z6376 u24 24) u88 88),Z2358,Z2358⟩,⟨Z3099,(R (R Z7519 u24 24) u88 88),Z3099,Z3099⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u63 Z3266 63),(R Z7687 u118 118),(R u1 Z42 1)⟩,⟨(R u79 Z757 79),Z4448,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u106 (R u102 Z1756 102) 106),Z5700,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R u113 Z2575 113),(R Z6648 u118 118),(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R Z272 u38 38),Z3460,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1071 u81 81),(R Z4813 u90 90),(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨Z2024,Z5968,Z2024,Z2024⟩,⟨Z2806,(R (R Z6955 u24 24) u88 88),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z446 65),Z3666,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1343,Z5146,Z1343,Z1343⟩,⟨Z2197,Z6252,Z2197,Z2197⟩,⟨(R Z2991 u42 42),(R (R Z7400 u24 24) u88 88),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u79 Z645 79),Z3845,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1510,(R (R Z5465 u36 36) u100 100),Z1510,Z1510⟩,⟨(R u102 Z2388 102),(R (R (R Z6396 u24 24) u88 88) u118 118),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u63 Z3136 63),(R (R Z7535 u24 24) u88 88),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u127 Z3298 127),(R Z7728 u118 118),(R u1 Z92 1)⟩,⟨(R u79 Z793 79),(R (R Z4516 u36 36) u100 100),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1871,(R (R Z5764 u36 36) u100 100),Z1871,Z1871⟩,⟨(R u113 Z2632 113),(R Z6710 u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3531,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1141,(R (R Z4862 u36 36) u100 100),Z1141,Z1141⟩,⟨(R u102 Z2071 102),Z6040,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u127 Z2850 127),Z7065,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u76 Z496 76),Z3722,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1394,Z5189,Z1394,Z1394⟩,⟨Z2248,Z6306,Z2248,Z2248⟩,⟨(R u63 Z3037 63),(R Z7451 u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z688,Z3878,Z688,Z688⟩,⟨Z1536,(R (R (R Z5511 u36 36) u90 90) u100 100),Z1536,Z1536⟩,⟨Z2454,Z6464,Z2454,Z2454⟩,⟨Z3188,(R (R Z7551 u24 24) u88 88),Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z3333,(R Z7825 u118 118),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨(R u84 Z949 84),(R (R Z4588 u36 36) u100 100),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R u102 Z1951 102),(R (R Z5786 u36 36) u100 100),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u84 Z2680 84),(R (R Z6796 u24 24) u88 88),(R u84 Z2680 84),(R u84 Z2680 84)⟩⟩,⟨⟨Z353,Z3579,Z353,Z353⟩,⟨Z1239,(R Z5074 u90 90),Z1239,Z1239⟩,⟨Z2128,Z6087,Z2128,Z2128⟩,⟨(R (R Z2909 u88 88) u118 118),Z7107,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R u79 Z551 79),Z3759,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u84 (R u76 Z1440 76) 84),Z5341,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨Z2300,(R (R Z6354 u24 24) u88 88),Z2300,Z2300⟩,⟨Z3081,(R (R Z7503 u24 24) u88 88),Z3081,Z3081⟩⟩,⟨⟨Z712,Z4144,Z712,Z712⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z5546 u36 36) u90 90) u100 100),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2504,Z6552,Z2504,Z2504⟩,⟨Z3222,Z7567,Z3222,Z3222⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u127 Z3254 127),Z7645,(R u65 Z24 65)⟩,⟨(R u79 Z744 79),(R (R (R Z4381 u36 36) u90 90) u100 100),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5628,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2537 113),Z6612,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3413,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1044,(R Z4754 u90 90),Z1044,Z1044⟩,⟨Z1990,Z5869,Z1990,Z1990⟩,⟨(R Z2750 u118 118),Z6898,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨Z406,Z3635,Z406,Z406⟩,⟨Z1295,(R Z5112 u90 90),Z1295,Z1295⟩,⟨(R u106 Z2181 106),Z6148,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z2961,(R (R Z7314 u24 24) u88 88),Z2961,Z2961⟩⟩,⟨⟨(R u76 Z614 76),Z3814,(R u76 Z614 76),(R u76 Z614 76)⟩,⟨Z1497,(R Z5418 u90 90),Z1497,Z1497⟩,⟨(R (R Z2373 u38 38) u42 42),(R (R Z6382 u24 24) u88 88),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨Z3116,(R (R Z7523 u24 24) u88 88),Z3116,Z3116⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R u63 Z3270 63),Z7702,(R u82 (R u65 Z64 65) 82)⟩,⟨(R u15 Z762 15),Z4464,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1787 u36 36),(R (R Z5712 u36 36) u100 100),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2595 49),Z6660,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u102 Z282 102),Z3465,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1076,(R Z4822 u90 90),Z1076,Z1076⟩,⟨Z2029,Z5980,Z2029,Z2029⟩,⟨(R u63 Z2820 63),Z6971,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u65 Z452 65),Z3684,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1356,(R (R Z5152 u36 36) u100 100),Z1356,Z1356⟩,⟨Z2210,Z6268,Z2210,Z2210⟩,⟨Z3002,(R (R Z7404 u24 24) u88 88),Z3002,Z3002⟩⟩,⟨⟨(R u79 Z656 79),Z3854,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1514,(R (R Z5470 u36 36) u100 100),Z1514,Z1514⟩,⟨(R u106 (R u102 Z2392 102) 106),Z6404,(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨(R u127 Z3152 127),(R (R Z7539 u24 24) u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3317,Z7738,(R u65 Z116 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4572 u36 36) u100 100),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1894 u38 38),(R (R Z5774 u36 36) u100 100),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2636 113),Z6721,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3543,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R Z1154 u24 24),(R (R Z4866 u36 36) u100 100),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2099,(R (R Z6047 u24 24) u88 88),Z2099,Z2099⟩,⟨Z2860,(R (R Z7084 u24 24) u88 88),Z2860,Z2860⟩⟩,⟨⟨Z512,Z3733,Z512,Z512⟩,⟨Z1407,Z5314,Z1407,Z1407⟩,⟨(R (R (R Z2266 u12 12) u36 36) u42 42),Z6316,(R (R (R Z2266 u12 12) u36 36) u42 42),(R (R (R Z2266 u12 12) u36 36) u42 42)⟩,⟨(R u127 Z3051 127),(R (R Z7490 u24 24) u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z692,Z3882,Z692,Z692⟩,⟨Z1546,(R Z5520 u90 90),Z1546,Z1546⟩,⟨Z2475,Z6496,Z2475,Z2475⟩,⟨Z3196,(R (R (R Z7555 u24 24) u88 88) u118 118),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z175 76) 84),Z3352,(R Z7852 u118 118),(R u84 (R u76 Z175 76) 84)⟩,⟨(R u84 Z953 84),Z4640,(R u84 Z953 84),(R u84 Z953 84)⟩,⟨(R u102 Z1957 102),Z5824,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u84 Z2691 84),(R (R Z6800 u24 24) u88 88),(R u84 Z2691 84),(R u84 Z2691 84)⟩⟩,⟨⟨Z364,Z3587,Z364,Z364⟩,⟨Z1254,Z5084,Z1254,Z1254⟩,⟨(R u106 Z2165 106),Z6107,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u49 Z2917 49),Z7121,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u76 Z593 76),Z3763,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1455,Z5352,Z1455,Z1455⟩,⟨Z2318,(R (R Z6361 u24 24) u88 88),Z2318,Z2318⟩,⟨Z3085,(R (R Z7507 u24 24) u88 88),Z3085,Z3085⟩⟩,⟨⟨Z717,Z4172,Z717,Z717⟩,⟨(R Z1627 u24 24),(R (R (R Z5550 u36 36) u90 90) u100 100),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2511 49),(R Z6562 u118 118),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R Z3227 u118 118),Z7581,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35341 ok35341)
