import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s38041 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3350935) (lf 6272640672762163413028) (lf 57349)) (node (lf 10773348921001831055364) (lf 6862963493724590800912) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12175256455500754599946) (lf 819749696624312364) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 70926084186193) (lf 1004400584444756004) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 13624500363) (lf 3309933) (lf 127554758180906) (lf 13624500363)) (node (lf 129204361732267) (lf 783718697226534936) (lf 129204361732267) (lf 129204361732267)) (node (lf 51132995624981) (lf 864791190456238134) (lf 51132995624981) (lf 51132995624981)) (node (lf 8121131113) (lf 1099000916571226162) (lf 8121131113) (lf 8121131113))) (node (node (lf 12013723795) (lf 783715955829489692) (lf 990889780730888242) (lf 12013723795)) (node (lf 133602945163411) (lf 1080981565829988376) (lf 133602945163411) (lf 133602945163411)) (node (lf 1826911) (lf 1117005965339295822) (lf 1826911) (lf 1826911)) (node (lf 974959) (lf 630578719991365640) (lf 974959) (lf 974959))) (node (node (lf 85837127663781805736230924) (lf 1080969474624847936) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 33539064487963) (lf 9298140883638609985564) (lf 33539064487963) (lf 33539064487963)) (node (lf 15638257833) (lf 105012487913480) (lf 15638257833) (lf 15638257833)) (node (lf 3522833) (lf 93467883945996) (lf 3522833) (lf 3522833)))) (node (node (node (lf 872488965) (lf 3244363) (lf 11006509092) (lf 872488965)) (node (lf 127005875314855) (lf 837748701971038224) (lf 127005875314855) (lf 127005875314855)) (node (lf 14832722061) (lf 927836087681400876) (lf 14832722061) (lf 14832722061)) (node (lf 7852679251) (lf 1004403883113906214) (lf 7852679251) (lf 7852679251))) (node (node (lf 10537246859) (lf 3449251) (lf 127555295051826) (lf 10537246859)) (node (lf 59926403964965) (lf 94563637493784) (lf 59926403964965) (lf 59926403964965)) (node (lf 1108007568553853078) (lf 9298276005921082507318) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1153058410315186360) (lf 909835989198389318) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10537312403) (lf 981877088682983464) (lf 1098979471933276216) (lf 10537312403)) (node (lf 1098979476094877844) (lf 7600815248872875294748) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 942183) (lf 1135024762163740756) (lf 942183) (lf 942183)) (node (lf 9445859000902036996286) (lf 8560027915313891016712) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 778267) (lf 138549404860500) (lf 778267) (lf 778267)) (node (lf 68723570860077) (lf 783718699776720936) (lf 68723570860077) (lf 68723570860077)) (node (lf 16040943819) (lf 1004396184787566604) (lf 16040943819) (lf 16040943819)) (node (lf 3490079) (lf 801717703512834060) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11208351879) (lf 3178841) (lf 945846087204700196) (lf 11208351879)) (node (lf 31338833158153) (lf 981863889644453904) (lf 31338833158153) (lf 31338833158153)) (node (lf 999912930287337614) (lf 1080958476085887020) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 68727597867093) (lf 12348809272) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 11745239183) (lf 95668450910254) (lf 14764703804) (lf 11745239183)) (node (lf 1062944631225090188) (lf 927841584031383576) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1794139) (lf 963872581281824826) (lf 1794139) (lf 1794139)) (node (lf 2072701) (lf 1004423676739420234) (lf 2072701) (lf 2072701))) (node (node (lf 18143619751945) (lf 1135001675037114412) (lf 945864778902454332) (lf 18143619751945)) (node (lf 135801968418983) (lf 7084369465202851627036) (lf 135801968418983) (lf 135801968418983)) (node (lf 7852564517) (lf 1135024762163822678) (lf 7852564517) (lf 7852564517)) (node (lf 17249018049) (lf 120955406614536) (lf 17249018049) (lf 17249018049))) (node (node (lf 1826959) (lf 783705503086870544) (lf 1826959) (lf 1826959)) (node (lf 11806208975238779568160) (lf 8043645199630836695080) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 139104396091627) (lf 945832893937762316) (lf 139104396091627) (lf 139104396091627)) (node (lf 3309867) (lf 990868890009960460) (lf 3309867) (lf 3309867)))) (node (node (node (lf 9740061028098951421956) (lf 3514795) (lf 120957419880486) (lf 9740061028098951421956)) (node (lf 128104447385737) (lf 9298239956233342550032) (lf 128104447385737) (lf 128104447385737)) (node (lf 102158438020456222141603906) (lf 963865983540953134) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7986798647) (lf 14967079004) (lf 7986798647) (lf 7986798647))) (node (node (lf 79724190736521) (lf 92369915805720) (lf 14764703824) (lf 79724190736521)) (node (lf 1071961176664260750) (lf 1080969471201902616) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 68725987057755) (lf 1080969471202066496) (lf 68725987057755) (lf 68725987057755)) (node (lf 141304224719085) (lf 1062972121699680338) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12550627475) (lf 981884785264377910) (lf 1062970465587003452) (lf 12550627475)) (node (lf 66524279021593) (lf 9150449837458353291292) (lf 66524279021593) (lf 66524279021593)) (node (lf 9076870068535266164902) (lf 860277697908342792) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3227913) (lf 1044909887320621064) (lf 3227913) (lf 3227913))) (node (node (lf 105563922071696) (lf 8043483056850111528976) (lf 105563922071696) (lf 105563922071696)) (node (lf 12027736546106338197510) (lf 963862685677174824) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7449927759) (lf 1004411578487455764) (lf 7449927759) (lf 7449927759)) (node (lf 3359031) (lf 101165002326036) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 548869) (lf 3473729) (lf 747687703466000420) (lf 548869)) (node (lf 1368103) (lf 774698307187736592) (lf 1368103) (lf 1368103)) (node (lf 15772278987) (lf 837764094328520748) (lf 15772278987) (lf 15772278987)) (node (lf 13577380161132323242064) (lf 1004413778584485924) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 15944059559941) (lf 3457393) (lf 828755793951522858) (lf 15944059559941)) (node (lf 102816082649227) (lf 927833887449874456) (lf 102816082649227) (lf 102816082649227)) (node (lf 7852433429) (lf 927841584434233398) (lf 7852433429) (lf 7852433429)) (node (lf 113643749955258445950943288) (lf 1004418177973239864) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14161436819) (lf 927831143905607708) (lf 8560199075189475590194) (lf 14161436819)) (node (lf 12416606357) (lf 1117012562409111576) (lf 12416606357) (lf 12416606357)) (node (lf 778319) (lf 9150548944137946316878) (lf 778319) (lf 778319)) (node (lf 2105583) (lf 81372987424776) (lf 2105583) (lf 2105583))) (node (node (lf 121506840682645) (lf 981897979403911246) (lf 121506840682645) (lf 121506840682645)) (node (lf 94905178124558541550665754) (lf 9298239962830412316700) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16712016041) (lf 1004418174752014344) (lf 16712016041) (lf 16712016041)) (node (lf 3277077) (lf 8707628891700623392780) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2483134469) (lf 3457359) (lf 129753378816036) (lf 2483134469)) (node (lf 6715398561535624495238) (lf 864770298930003984) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1941645) (lf 963864884029325356) (lf 1941645) (lf 1941645)) (node (lf 7718199347) (lf 1044926379995160614) (lf 7718199347) (lf 7718199347))) (node (node (lf 11611021453) (lf 3391869) (lf 108863999754296) (lf 11611021453)) (node (lf 33538124849165) (lf 1116987273641295896) (lf 33538124849165) (lf 33538124849165)) (node (lf 5839167513) (lf 8855301948771138011194) (lf 5839167513) (lf 5839167513)) (node (lf 8389615675) (lf 122608834707526) (lf 8389615675) (lf 8389615675))) (node (node (lf 1677910023) (lf 1134999476013858856) (lf 8560199078488010473528) (lf 1677910023)) (node (lf 31339772796967) (lf 9297915703657241051164) (lf 31339772796967) (lf 31339772796967)) (node (lf 1925351) (lf 1135026961187029076) (lf 1925351) (lf 1925351)) (node (lf 8658067553) (lf 747672308961034248) (lf 8658067553) (lf 8658067553))) (node (node (lf 1319063) (lf 119857706958938) (lf 1319063) (lf 1319063)) (node (lf 68723839311901) (lf 819747496795750440) (lf 68723839311901) (lf 68723839311901)) (node (lf 15772246187) (lf 14966423564) (lf 15772246187) (lf 15772246187)) (node (lf 3227941) (lf 8560090967907697573900) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13356032135) (lf 3293529) (lf 1044925280483409956) (lf 13356032135)) (node (lf 10920724715757726105608) (lf 1134986279256752144) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 62128917192783) (lf 9298239971626505338924) (lf 62128917192783) (lf 62128917192783)) (node (lf 13724918087124272316500) (lf 1826876) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 11745222791) (lf 774708755769425936) (lf 13288210502) (lf 11745222791)) (node (lf 1433647) (lf 1080963973643681816) (lf 1433647) (lf 1433647)) (node (lf 104576584825608357357961290) (lf 1135009369001033786) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 68727329366109) (lf 1099000918181838922) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 3825475609) (lf 864786790262095907) (lf 945866977925742652) (lf 3825475609)) (node (lf 9076653869361651826838) (lf 9150404801462079504412) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7047274567) (lf 1117012562409160794) (lf 7047274567) (lf 7047274567)) (node (lf 3187075) (lf 801715504489578504) (lf 3187075) (lf 3187075))) (node (node (lf 2214830097) (lf 927820693310210064) (lf 2214830097) (lf 2214830097)) (node (lf 11806492703664705568800) (lf 9298023796645367906344) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 139104127639725) (lf 1044912086343999500) (lf 139104127639725) (lf 139104127639725)) (node (lf 3457325) (lf 9002920912068589207564) (lf 3457325) (lf 3457325)))) (node (node (node (lf 92368641532038) (lf 3260771) (lf 828753594928267302) (lf 92368641532038)) (node (lf 1044928033423917192) (lf 783712100156669976) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 120410953375891) (lf 1116988373153251374) (lf 120410953375891) (lf 120410953375891)) (node (lf 16712130775) (lf 15838576735) (lf 16712130775) (lf 16712130775))) (node (node (lf 79724123619464) (lf 102265520603160) (lf 127557442535506) (lf 79724123619464)) (node (lf 32439284424723) (lf 963883575726948376) (lf 32439284424723) (lf 32439284424723)) (node (lf 68725718605853) (lf 9150548936441364922432) (lf 68725718605853) (lf 68725718605853)) (node (lf 9445872513900345131228) (lf 1062972122370768988) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14698373275) (lf 1135007172595253302) (lf 990907372917112912) (lf 14698373275)) (node (lf 12416639145) (lf 927827291588378652) (lf 12416639145) (lf 12416639145)) (node (lf 66528037642281) (lf 12818907144) (lf 66528037642281) (lf 66528037642281)) (node (lf 3391755) (lf 81373255860236) (lf 3391755) (lf 3391755))) (node (node (lf 352291) (lf 9297861653864642740240) (lf 352291) (lf 352291)) (node (lf 13893165191) (lf 1080956277062631464) (lf 13893165191) (lf 13893165191)) (node (lf 16175194343) (lf 122605479264276) (lf 16175194343) (lf 16175194343)) (node (lf 3522871) (lf 9932767252) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162439) (lf 765702101975515172) (lf 77978150488493595035746308)) (node (lf 56628540153895) (lf 783705505637187600) (lf 56628540153895) (lf 56628540153895)) (node (lf 15772246155) (lf 9297996777246626889772) (lf 15772246155) (lf 15772246155)) (node (lf 141303419347177) (lf 1004418176631062564) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 9887580933094851559428) (lf 3178869) (lf 1062942977796046890) (lf 9887580933094851559428)) (node (lf 6862972516324592599178) (lf 1080956277062172696) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7986667591) (lf 9298086854736732602422) (lf 7986667591) (lf 7986667591)) (node (lf 141303956283625) (lf 122608834625596) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 15944596496389) (lf 1116982328255512604) (lf 8707854092572713254962) (lf 15944596496389)) (node (lf 16443138197) (lf 138546787385368) (lf 16443138197) (lf 16443138197)) (node (lf 6510321745) (lf 1117005965339394126) (lf 6510321745) (lf 6510321745)) (node (lf 2056431) (lf 8117233999950018412552) (lf 2056431) (lf 2056431))) (node (node (lf 990879889489084564) (lf 117658683621460) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1126004372998078634) (lf 7600833269868454576168) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 8255283307) (lf 1062954524547579912) (lf 8255283307) (lf 8255283307)) (node (lf 3408153) (lf 108861046964236) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1543577607) (lf 3260753) (lf 7453313358275015016484) (lf 1543577607)) (node (lf 8486322024707295297670) (lf 9298023783451228373008) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535523139655) (lf 1116987273641623596) (lf 44535523139655) (lf 44535523139655)) (node (lf 16443662515) (lf 14966669354) (lf 16443662515) (lf 16443662515))) (node (node (lf 1140973575) (lf 3539325) (lf 120958627840056) (lf 1140973575)) (node (lf 11068316684945203691532) (lf 864786790262095896) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 8120967253) (lf 927843784262795322) (lf 8120967253) (lf 8120967253)) (node (lf 16980599019) (lf 1044943972181205062) (lf 16980599019) (lf 16980599019))) (node (node (lf 5838921751) (lf 864785697394393132) (lf 1062950674377605176) (lf 5838921751)) (node (lf 65424633258007) (lf 774704904257503260) (lf 65424633258007) (lf 65424633258007)) (node (lf 1925283) (lf 1117024657037197396) (lf 1925283) (lf 1925283)) (node (lf 8658034753) (lf 8560054936911655288840) (lf 8658034753) (lf 8658034753))) (node (node (lf 1269911) (lf 136350381572192) (lf 1269911) (lf 1269911)) (node (lf 516155) (lf 9297978760649094119464) (lf 516155) (lf 516155)) (node (lf 62129722712109) (lf 122604942229516) (lf 62129722712109) (lf 62129722712109)) (node (lf 3162407) (lf 7453313345080875483148) (lf 3162407) (lf 3162407)))) (node (node (node (lf 22541129293831) (lf 3539291) (lf 765703200144965670) (lf 22541129293831)) (node (lf 101716168335525) (lf 981863890047156240) (lf 101716168335525) (lf 101716168335525)) (node (lf 1513271053890756686) (lf 819750796135940142) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16712114419) (lf 14966931530) (lf 16712114419) (lf 16712114419))) (node (node (lf 1187857) (lf 864780748316999696) (lf 129755660517446) (lf 1187857)) (node (lf 11142328850567594852390) (lf 102260219002904) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 138003542139091) (lf 927847081992372288) (lf 138003542139091) (lf 138003542139091)) (node (lf 114852675792889672658419772) (lf 120952655151184) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 3959660571) (lf 981880387217866798) (lf 120952453726268) (lf 3959660571)) (node (lf 35737953558553) (lf 837755299040804892) (lf 35737953558553) (lf 35737953558553)) (node (lf 16577798375) (lf 1117024657037197408) (lf 16577798375) (lf 16577798375)) (node (lf 3260675) (lf 828737102253850632) (lf 3260675) (lf 3260675))) (node (node (lf 4362346521) (lf 79171279847440) (lf 4362346521) (lf 4362346521)) (node (lf 140750441922720) (lf 9150512894450206359592) (lf 140750441922720) (lf 140750441922720)) (node (lf 16175177901) (lf 1004392886789505044) (lf 16175177901) (lf 16175177901)) (node (lf 3506479) (lf 8707854071681992327180) (lf 3506479) (lf 3506479)))) (node (node (node (lf 5033517067) (lf 3211625) (lf 1044926379994873894) (lf 5033517067)) (node (lf 1400875) (lf 927827290380009496) (lf 1400875) (lf 1400875)) (node (lf 119861130453138) (lf 1116988373153349678) (lf 119861130453138) (lf 119861130453138)) (node (lf 16577781975) (lf 16376389748) (lf 16577781975) (lf 16577781975))) (node (node (lf 1204243) (lf 5637693464) (lf 129757136912476) (lf 1204243)) (node (lf 11289920815357025861650) (lf 1135020364117164056) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 68725718556701) (lf 1135012667535917120) (lf 68725718556701) (lf 68725718556701)) (node (lf 1139548161054703836) (lf 1099008066416705644) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 51129237020685) (lf 102265520914490) (lf 9003074085033454960744) (lf 51129237020685)) (node (lf 136901614297257) (lf 963856087936303132) (lf 136901614297257) (lf 136901614297257)) (node (lf 13282196222757368004648) (lf 860288693024784392) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3244301) (lf 6272631652368769122316) (lf 3244301) (lf 3244301))) (node (node (lf 1400995) (lf 7084306408210998558736) (lf 1400995) (lf 1400995)) (node (lf 1035945575865442438) (lf 9298275998224501112872) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16040943791) (lf 1062954525352886292) (lf 16040943791) (lf 16040943791)) (node (lf 3326265) (lf 134150351650836) (lf 3326265) (lf 3326265))))) (node (node (node (node (lf 1204363) (lf 3293511) (lf 101166076067876) (lf 1204363)) (node (lf 100617059377319) (lf 819734303461523472) (lf 100617059377319) (lf 100617059377319)) (node (lf 1053962173398212746) (lf 8855301941074556616748) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 140753663541484) (lf 1099000915631702052) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 9887652997286160605188) (lf 3309941) (lf 108863597101106) (lf 9887652997286160605188)) (node (lf 8633913991695749628042) (lf 819749693805658136) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 135804116164759) (lf 1080963973644025910) (lf 135804116164759) (lf 135804116164759)) (node (lf 1153058410315284712) (lf 122609640030268) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10182981046451145187346) (lf 819747502097350696) (lf 101160438956088) (lf 10182981046451145187346)) (node (lf 16443023509) (lf 6346436651858344083484) (lf 16443023509) (lf 16443023509)) (node (lf 876645) (lf 981902372551442516) (lf 876645) (lf 876645)) (node (lf 2023647) (lf 6789140484234552836104) (lf 2023647) (lf 2023647))) (node (node (lf 270363) (lf 131948912214051) (lf 270363) (lf 270363)) (node (lf 35738222026797) (lf 8855211866882985787432) (lf 35738222026797) (lf 35738222026797)) (node (lf 16040960235) (lf 1004384090159480844) (lf 16040960235) (lf 16040960235)) (node (lf 3522845) (lf 120955675049996) (lf 3522845) (lf 3522845)))) (node (node (node (lf 9597689991) (lf 3195219) (lf 9002839860469435924516) (lf 9597689991)) (node (lf 57727112241189) (lf 8855364976076177129488) (lf 57727112241189) (lf 57727112241189)) (node (lf 131405532717255) (lf 9150548925446248644652) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846315699) (lf 1062954526829281322) (lf 16846315699) (lf 16846315699))) (node (node (lf 3154239495) (lf 3506559) (lf 13288128572) (lf 3154239495)) (node (lf 130303739125901) (lf 1116988373152940056) (lf 130303739125901) (lf 130303739125901)) (node (lf 1549304248956272724) (lf 102261024522298) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 16846315707) (lf 111063492853834) (lf 16846315707) (lf 16846315707))) (node (node (lf 14429642887) (lf 94568939520044) (lf 9003002001051137835064) (lf 14429642887)) (node (lf 101717107957927) (lf 7084333436405832597532) (lf 101717107957927) (lf 101717107957927)) (node (lf 7852597349) (lf 9150566962934502342742) (lf 7852597349) (lf 7852597349)) (node (lf 17249050873) (lf 108860778528776) (lf 17249050873) (lf 17249050873))) (node (node (lf 1237135) (lf 1135043456478969976) (lf 1237135) (lf 1237135)) (node (lf 1564859) (lf 9297996775047603634216) (lf 1564859) (lf 1564859)) (node (lf 13429734148749317144620) (lf 909804096918732812) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3457321) (lf 9002839847275296391180) (lf 3457321) (lf 3457321)))) (node (node (node (lf 9739988966106397196292) (lf 3375457) (lf 108862791794726) (lf 9739988966106397196292)) (node (lf 128105521160359) (lf 1080943082923098128) (lf 128105521160359) (lf 128105521160359)) (node (lf 1728595) (lf 864786791604420654) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 1826896) (lf 2023543) (lf 2023543))) (node (node (lf 44532435656713) (lf 1116982327450206224) (lf 127556905664586) (lf 44532435656713)) (node (lf 131403384971431) (lf 927847081589604376) (lf 131403384971431) (lf 131403384971431)) (node (lf 9224371956933029609626) (lf 9298086860234290741312) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 114852675792886373586534460) (lf 129757338239056) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10537361555) (lf 1135002774548742190) (lf 990907372917112892) (lf 10537361555)) (node (lf 66524279136281) (lf 7600923335263932383260) (lf 66524279136281) (lf 66524279136281)) (node (lf 16040911015) (lf 105013293342740) (lf 16040911015) (lf 16040911015)) (node (lf 3326211) (lf 74772159889416) (lf 3326211) (lf 3326211))) (node (node (lf 6510092321) (lf 6862891436130552741904) (lf 6510092321) (lf 6510092321)) (node (lf 680003) (lf 92365419872296) (lf 680003) (lf 680003)) (node (lf 7584211051) (lf 1004400583371014164) (lf 7584211051) (lf 7584211051)) (node (lf 3227955) (lf 91269397528596) (lf 3227955) (lf 3227955)))) (node (node (node (lf 11476770955) (lf 3178861) (lf 101166478721066) (lf 11476770955)) (node (lf 90068884478223274941366282) (lf 1080949679992307736) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6241820755) (lf 837769592691966006) (lf 6241820755) (lf 6241820755)) (node (lf 2039929) (lf 122607492530226) (lf 2039929) (lf 2039929))) (node (node (lf 10134659219) (lf 136350381572120) (lf 134156257230956) (lf 10134659219)) (node (lf 12550824083) (lf 131948912214040) (lf 12550824083) (lf 12550824083)) (node (lf 14832853149) (lf 963883575726997582) (lf 14832853149) (lf 14832853149)) (node (lf 1056863) (lf 76974940848136) (lf 1056863) (lf 1056863))) (node (node (lf 85837127537679366701088780) (lf 105564055699520) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 136902151184553) (lf 1116978477548601372) (lf 136902151184553) (lf 136902151184553)) (node (lf 16175145191) (lf 1004411577682149384) (lf 16175145191) (lf 16175145191)) (node (lf 3375377) (lf 8117306059743079727116) (lf 3375377) (lf 3375377))) (node (node (lf 55528357437477) (lf 8855193839290336739344) (lf 55528357437477) (lf 55528357437477)) (node (lf 1908873) (lf 783720899605282860) (lf 1908873) (lf 1908873)) (node (lf 8855513644349823500462) (lf 1004393987374891044) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3506491) (lf 8560181044298291658772) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 90117) (lf 3375425) (lf 91270471270436) (lf 90117)) (node (lf 10773348923200854310916) (lf 7084324422609508073488) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12175328513094792527882) (lf 9150404810258172526636) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 111225898279995991999184976) (lf 860288694903832612) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 7453250302387237781643) (lf 3342701) (lf 129753781469226) (lf 7453250302387237781643)) (node (lf 102815948431499) (lf 819747494782369816) (lf 102815948431499) (lf 102815948431499)) (node (lf 64327135158293) (lf 8855301946572114755638) (lf 64327135158293) (lf 64327135158293)) (node (lf 66528306077753) (lf 1004411580903374904) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14161207443) (lf 819744752848519196) (lf 1044932977064640562) (lf 14161207443)) (node (lf 133603213598867) (lf 1117010363385823256) (lf 133603213598867) (lf 133603213598867)) (node (lf 794719) (lf 1135020364117213262) (lf 794719) (lf 794719)) (node (lf 115457138689183988937637950) (lf 8117197971152999383048) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 86322065875085) (lf 1116998271643877440) (lf 86322065875085) (lf 86322065875085)) (node (lf 67624059232307) (lf 1080949679992864796) (lf 67624059232307) (lf 67624059232307)) (node (lf 16712081641) (lf 122604673957896) (lf 16712081641) (lf 16712081641)) (node (lf 3178773) (lf 6789167508031340363788) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1409359877) (lf 3293515) (lf 115459727441956) (lf 1409359877)) (node (lf 100617059360903) (lf 9150422809263519252496) (lf 100617059360903) (lf 100617059360903)) (node (lf 15906463885) (lf 8855364991469339918380) (lf 15906463885) (lf 15906463885)) (node (lf 7852679219) (lf 1004411579695415334) (lf 7852679219) (lf 7852679219))) (node (node (lf 11610988683) (lf 3187075) (lf 129754318340146) (lf 11610988683)) (node (lf 33538124898317) (lf 963864884028997656) (lf 33538124898317) (lf 33538124898317)) (node (lf 9076798001593970114710) (lf 7600923351756606799930) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153058410180968632) (lf 909835982755938374) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 10470203538) (lf 92369916264488) (lf 8560181064089500958776) (lf 10470203538)) (node (lf 134152365310100) (lf 756690504942682140) (lf 134152365310100) (lf 134152365310100)) (node (lf 942187) (lf 119853210615892) (lf 942187) (lf 942187)) (node (lf 2105473) (lf 6272640657369000624136) (lf 2105473) (lf 2105473))) (node (node (lf 188431) (lf 117658683703382) (lf 188431) (lf 188431)) (node (lf 68723570860061) (lf 783718700582027304) (lf 68723570860061) (lf 68723570860061)) (node (lf 16040943787) (lf 9395757068) (lf 16040943787) (lf 16040943787)) (node (lf 3522847) (lf 7453286323483111211020) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13355835527) (lf 3211609) (lf 990882084149493796) (lf 13355835527)) (node (lf 57728185999397) (lf 79171280338960) (lf 57728185999397) (lf 57728185999397)) (node (lf 1071978770998050958) (lf 1116987273641721900) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 112434676557187077582389332) (lf 14966784056) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 13892722831) (lf 89619861536784) (lf 15570108476) (lf 13892722831)) (node (lf 129753983303820) (lf 100061195714584) (lf 129753983303820) (lf 129753983303820)) (node (lf 51133398278219) (lf 981886979791339578) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727732084829) (lf 1044946171204460618) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 31337759285257) (lf 1135001672419401772) (lf 1044943972181000252) (lf 31337759285257)) (node (lf 7010591510958326464662) (lf 819740899725983772) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1892455) (lf 9150666042126304673878) (lf 1892455) (lf 1892455)) (node (lf 17248952513) (lf 127552476479496) (lf 17248952513) (lf 17248952513))) (node (node (lf 8191210140627507527822) (lf 819734300642705424) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 11806492703664705601592) (lf 864783493874843688) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16175177963) (lf 1004418175020449804) (lf 16175177963) (lf 16175177963)) (node (lf 3326251) (lf 1044912086343712780) (lf 3326251) (lf 3326251)))) (node (node (node (lf 9731907719) (lf 3539297) (lf 127554489745446) (lf 9731907719)) (node (lf 128105521160329) (lf 9298275985030361579536) (lf 128105521160329) (lf 128105521160329)) (node (lf 102158438002440724053245970) (lf 981880382318870574) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7986667575) (lf 15570821224) (lf 7986667575) (lf 7986667575))) (node (node (lf 88520417976457) (lf 94568939094040) (lf 15570108496) (lf 88520417976457)) (node (lf 1071961176664227982) (lf 1116998268757737496) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 53332555816989) (lf 1116998268757901376) (lf 53332555816989) (lf 53332555816989)) (node (lf 141304224719069) (lf 1098993770618060882) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14698111123) (lf 100066497658934) (lf 1098999263142838332) (lf 14698111123)) (node (lf 11511308765289750265880) (lf 9298023790048298139676) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1908841) (lf 1004392885984198664) (lf 1908841) (lf 1908841)) (node (lf 3260681) (lf 1062924286098538504) (lf 3260681) (lf 3260681))) (node (node (lf 1335331) (lf 702640713149677584) (lf 1335331) (lf 1335331)) (node (lf 12027736550504384708614) (lf 8855401018067335692328) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7449927727) (lf 909808494965243924) (lf 7449927727) (lf 7449927727)) (node (lf 3424567) (lf 9932603412) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 90119) (lf 3506497) (lf 8560036937906308562980) (lf 90119)) (node (lf 30239724216359) (lf 8855211853688846254096) (lf 30239724216359) (lf 30239724216359)) (node (lf 13893197963) (lf 837764095133827116) (lf 13893197963) (lf 13893197963)) (node (lf 13577380161132323209296) (lf 105014366961700) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 24740957921293) (lf 3482023) (lf 909820588183748650) (lf 24740957921293)) (node (lf 129205167055019) (lf 92364614205464) (lf 129205167055019) (lf 129205167055019)) (node (lf 64327672045589) (lf 927841585239539766) (lf 64327672045589) (lf 64327672045589)) (node (lf 136905775554793) (lf 1044936275599810616) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 7748434236364146507923) (lf 981874339434151964) (lf 8707773027779420438578) (lf 7748434236364146507923)) (node (lf 16443187379) (lf 1135026961187029016) (lf 16443187379) (lf 16443187379)) (node (lf 1827035) (lf 981897974907617358) (lf 1827035) (lf 1827035)) (node (lf 2105567) (lf 666607515668217864) (lf 2105567) (lf 2105567))) (node (node (lf 121506572181645) (lf 113260637192270) (lf 121506572181645) (lf 121506572181645)) (node (lf 94905178124558541550600218) (lf 9298275991627431346204) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1117024664621465768) (lf 990866691188293640) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3293461) (lf 97865930522636) (lf 3293461) (lf 3293461)))) (node (node (node (lf 2483200005) (lf 3490127) (lf 134151425392676) (lf 2483200005)) (node (lf 8486322024707362447522) (lf 864770299735310352) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 15906611341) (lf 981879282807242796) (lf 15906611341) (lf 15906611341)) (node (lf 16577896691) (lf 1062972118746890278) (lf 16577896691) (lf 16577896691))) (node (node (lf 11611119757) (lf 3416479) (lf 111063023042616) (lf 11611119757)) (node (lf 59927477723173) (lf 1135001672419213336) (lf 59927477723173) (lf 59927477723173)) (node (lf 8120967255) (lf 9150449853951027707962) (lf 8120967255) (lf 8120967255)) (node (lf 8255332411) (lf 1004418178912763974) (lf 8255332411) (lf 8255332411))) (node (node (lf 3691192343) (lf 783720904101576748) (lf 8707773031077955321912) (lf 3691192343)) (node (lf 65424767508519) (lf 7600833263271384809500) (lf 65424767508519) (lf 65424767508519)) (node (lf 1990887) (lf 131948912312404) (lf 1990887) (lf 1990887)) (node (lf 8658067521) (lf 747672310303211528) (lf 8658067521) (lf 8658067521))) (node (node (lf 1319055) (lf 1080983768276009050) (lf 1319055) (lf 1319055)) (node (lf 68723570745373) (lf 819747497601056808) (lf 68723570745373) (lf 68723570745373)) (node (lf 9224444023324234301610) (lf 1004400582834143244) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3260709) (lf 8707664920497642422284) (lf 3260709) (lf 3260709)))) (node (node (node (lf 7305658333200028598407) (lf 3342681) (lf 8707854084876131860516) (lf 7305658333200028598407)) (node (lf 10920940896786378440740) (lf 963849491537641488) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 53331750412305) (lf 9298276000423524368428) (lf 53331750412305) (lf 53331750412305)) (node (lf 13724936101522781798484) (lf 13289119814) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 13892706439) (lf 783715955024183312) (lf 115462009143366) (lf 13892706439)) (node (lf 25841409253391) (lf 1116992771199516696) (lf 25841409253391) (lf 25841409253391)) (node (lf 104576584825608357357961242) (lf 9150666026733141884986) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727329366077) (lf 115461539381328) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 3825410057) (lf 864786796906020910) (lf 1044946171204288572) (lf 3825410057)) (node (lf 9076653868811560468630) (lf 7084387479601361141788) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7047274535) (lf 1135026961187078234) (lf 7047274535) (lf 7047274535)) (node (lf 3195139) (lf 7453286321284087955464) (lf 3195139) (lf 3195139))) (node (node (lf 4362346525) (lf 79170474541072) (lf 4362346525) (lf 4362346525)) (node (lf 106115624272032) (lf 927833887852838952) (lf 106115624272032) (lf 106115624272032)) (node (lf 15906726061) (lf 1062972117002059788) (lf 15906726061) (lf 15906726061)) (node (lf 3359023) (lf 990868890010124300) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1138699) (lf 3309923) (lf 8560118003799113007142) (lf 1138699)) (node (lf 8560118005452542083208) (lf 819740897712504856) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 133605092909203) (lf 1135002771931168814) (lf 133605092909203) (lf 133605092909203)) (node (lf 16712130743) (lf 15839518828) (lf 16712130743) (lf 16712130743))) (node (node (lf 87970662170764) (lf 105564055535640) (lf 129756465823826) (lf 87970662170764)) (node (lf 63225878470707) (lf 113256140750872) (lf 63225878470707) (lf 63225878470707)) (node (lf 68725987057749) (lf 981890278326222912) (lf 68725987057749) (lf 68725987057749)) (node (lf 1153060609606975724) (lf 1099000919389798492) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1286173) (lf 864793393975787578) (lf 1062970465587003472) (lf 1286173)) (node (lf 16711622839) (lf 8855364982673246896156) (lf 16711622839) (lf 16711622839)) (node (lf 13282196226605860044900) (lf 14966390792) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3457291) (lf 666609716033650700) (lf 3457291) (lf 3457291))) (node (node (lf 417827) (lf 6346436645261274316816) (lf 417827) (lf 417827)) (node (lf 15503909063) (lf 1116985074618466344) (lf 15503909063) (lf 15503909063)) (node (lf 16175194319) (lf 1004418175557320724) (lf 16175194319) (lf 16175194319)) (node (lf 3178809) (lf 120956211920916) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1138823) (lf 3211591) (lf 8117333094534983532580) (lf 1138823)) (node (lf 30239724199943) (lf 783705506442493968) (lf 30239724199943) (lf 30239724199943)) (node (lf 129207314800843) (lf 7600923344060025405484) (lf 129207314800843) (lf 129207314800843)) (node (lf 1153054011731837160) (lf 990882084351082532) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 9887652990688889487364) (lf 3195253) (lf 8707854088174666743850) (lf 9887652990688889487364)) (node (lf 8633913991695816810658) (lf 1116985074618007576) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 47834326425623) (lf 100062001266742) (lf 47834326425623) (lf 47834326425623)) (node (lf 141303956283577) (lf 122609103093820) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 46731190542357) (lf 1134996726765027356) (lf 8707908135768241799218) (lf 46731190542357)) (node (lf 12416491669) (lf 1117024657037197336) (lf 12416491669) (lf 12416491669)) (node (lf 8657838173) (lf 1135020364117311566) (lf 8657838173) (lf 8657838173)) (node (lf 2056415) (lf 6125057697579801018376) (lf 2056415) (lf 2056415))) (node (node (lf 990879889489084556) (lf 6443139107) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1126004372998078618) (lf 774711500521963560) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7315742795) (lf 1062972116733624328) (lf 7315742795) (lf 7315742795)) (node (lf 3424537) (lf 111060070252556) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2617319431) (lf 3293521) (lf 828752496758816804) (lf 2617319431)) (node (lf 1384489) (lf 927820693713305616) (lf 1384489) (lf 1384489)) (node (lf 100949364644900102929465414) (lf 1135001672419541036) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16577880275) (lf 891817740988891178) (lf 16577880275) (lf 16577880275))) (node (node (lf 3154255887) (lf 3359103) (lf 127555697705016) (lf 3154255887)) (node (lf 11068532865973856059404) (lf 95663149137944) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 6510256153) (lf 9298086856935755857978) (lf 6510256153) (lf 6510256153)) (node (lf 16980599003) (lf 1062958376529264710) (lf 16980599003) (lf 16980599003))) (node (node (lf 12282159251) (lf 927836092177694764) (lf 8117513249515194957880) (lf 12282159251)) (node (lf 93696104730989123407855654) (lf 8855211860285916020764) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1990819) (lf 1135039055815114836) (lf 1990819) (lf 1990819)) (node (lf 8657969249) (lf 97865662087176) (lf 8657969249) (lf 8657969249))) (node (node (lf 1269903) (lf 138549404860512) (lf 1269903) (lf 1269903)) (node (lf 516151) (lf 7084387486198430908456) (lf 516151) (lf 516151)) (node (lf 62129722662957) (lf 891817738975625228) (lf 62129722662957) (lf 62129722662957)) (node (lf 3227943) (lf 7748461250260765179916) (lf 3227943) (lf 3227943)))) (node (node (node (lf 22541666164743) (lf 3277149) (lf 97867675353126) (lf 22541666164743)) (node (lf 92919941079177) (lf 8855419019271705673744) (lf 92919941079177) (lf 92919941079177)) (node (lf 1513262256791076880) (lf 9150404811357684154414) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16980549875) (lf 655423) (lf 16980549875) (lf 16980549875))) (node (node (lf 9346855575561) (lf 927831143100301328) (lf 134153707094086) (lf 9346855575561)) (node (lf 11142328850567594852366) (lf 102261024309272) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 9224371956933029675210) (lf 927847082797678656) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 114852675792889672658288700) (lf 122610311200848) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 6107144219) (lf 95668451147822) (lf 127550328799292) (lf 6107144219)) (node (lf 66524816023607) (lf 8855274910680699322396) (lf 66524816023607) (lf 66524816023607)) (node (lf 15638257863) (lf 1135039055815114848) (lf 15638257863) (lf 15638257863)) (node (lf 3285391) (lf 8117396129536604045320) (lf 3285391) (lf 3285391))) (node (node (lf 6509830169) (lf 1080943082922508304) (lf 6509830169) (lf 6509830169)) (node (lf 1153027620231119008) (lf 9298086847040151207976) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16980484269) (lf 1004393986301149204) (lf 16980484269) (lf 16980484269)) (node (lf 3522863) (lf 90169885884436) (lf 3522863) (lf 3522863)))) (node (node (node (lf 80396297311661228071944203) (lf 3228009) (lf 1062940778772791334) (lf 80396297311661228071944203)) (node (lf 32438747504683) (lf 85767544340504) (lf 32438747504683) (lf 32438747504683)) (node (lf 133055269986450) (lf 1135002771931267118) (lf 133055269986450) (lf 133055269986450)) (node (lf 16577781943) (lf 1004411580500721714) (lf 16577781943) (lf 16577781943))) (node (node (lf 3422724115) (lf 117658683621400) (lf 134155183489116) (lf 3422724115)) (node (lf 12550856883) (lf 117653516222488) (lf 12550856883) (lf 12550856883)) (node (lf 12839492374438441861204) (lf 9150666030031676768320) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 1153060609204256988) (lf 5460866824533992112136) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 51131384569877) (lf 1080966176089964602) (lf 51131384569877) (lf 51131384569877)) (node (lf 12953526441) (lf 981870486714220572) (lf 12953526441) (lf 12953526441)) (node (lf 13282196226605860044840) (lf 1004403881100640264) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3260685) (lf 90169349013516) (lf 3260685) (lf 3260685))) (node (node (lf 1466531) (lf 7600815242275805528080) (lf 1466531) (lf 1466531)) (node (lf 1908935) (lf 6862972516317008347180) (lf 1908935) (lf 1908935)) (node (lf 16040911055) (lf 1062930883168428052) (lf 16040911055) (lf 16040911055)) (node (lf 3359035) (lf 7453286327881157722132) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1335435) (lf 3342663) (lf 11006345252) (lf 1335435)) (node (lf 96218610196615) (lf 8855256889685120040976) (lf 96218610196615) (lf 96218610196615)) (node (lf 1810635) (lf 9150449846254446313516) (lf 1810635) (lf 1810635)) (node (lf 140753663541480) (lf 12819152934) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 86321394720907) (lf 3342709) (lf 111062620389426) (lf 86321394720907)) (node (lf 1417261) (lf 837764092583575576) (lf 1417261) (lf 1417261)) (node (lf 1108007568553951430) (lf 1116992771199860790) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9445854497302812360888) (lf 122610311200828) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10182981044251920580612) (lf 837761900606865448) (lf 990893079265771576) (lf 10182981044251920580612)) (node (lf 101167016476820) (lf 6715371533333206204444) (lf 101167016476820) (lf 101167016476820)) (node (lf 942181) (lf 117654187327572) (lf 942181) (lf 942181)) (node (lf 2023615) (lf 738665109706276872) (lf 2023615) (lf 2023615))) (node (node (lf 270351) (lf 131952334995540) (lf 270351) (lf 270351)) (node (lf 35738222026781) (lf 9150359772062875484200) (lf 35738222026781) (lf 35738222026781)) (node (lf 16846266603) (lf 1004392886252634124) (lf 16846266603) (lf 16846266603)) (node (lf 3359007) (lf 127552744914956) (lf 3359007) (lf 3359007)))) (node (node (node (lf 10134560903) (lf 3277139) (lf 891802890870947876) (lf 10134560903)) (node (lf 31338833174537) (lf 9150512881256066826256) (lf 31338833174537) (lf 31338833174537)) (node (lf 113813078204559) (lf 981879283209945132) (lf 113813078204559) (lf 113813078204559)) (node (lf 16309182643) (lf 1062972119015325738) (lf 16309182643) (lf 16309182643))) (node (node (lf 5301985295) (lf 3539327) (lf 13556596796) (lf 5301985295)) (node (lf 130303739076749) (lf 1135002771930857496) (lf 130303739076749) (lf 130303739076749)) (node (lf 1549291054145634328) (lf 1080966172667183162) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 16846250203) (lf 122609103142986) (lf 16846250203) (lf 16846250203))) (node (node (lf 14429905047) (lf 1080958479508570156) (lf 8707908139066776682552) (lf 14429905047)) (node (lf 101717107859607) (lf 783712102706954268) (lf 101717107859607) (lf 101717107859607)) (node (lf 7047258149) (lf 9298140915524447191126) (lf 7047258149) (lf 7047258149)) (node (lf 17249050865) (lf 111059801817096) (lf 17249050865) (lf 17249050865))) (node (node (lf 1564823) (lf 702640708586242064) (lf 1564823) (lf 1564823)) (node (lf 1564855) (lf 7600923341861002149928) (lf 1564855) (lf 1564855)) (node (lf 13429788193594314407980) (lf 1004413776973873164) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3162411) (lf 909804095509331980) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9740061023700435124228) (lf 3408225) (lf 111061815083046) (lf 9740061023700435124228)) (node (lf 128104447402121) (lf 1116971880478933008) (lf 128104447402121) (lf 128104447402121)) (node (lf 50033618231379) (lf 864786792409727022) (lf 50033618231379) (lf 50033618231379)) (node (lf 8121147447) (lf 14094426194) (lf 8121147447) (lf 8121147447))) (node (node (lf 10035172900632860393480) (lf 1134996725959720976) (lf 129755928952906) (lf 10035172900632860393480)) (node (lf 131403384971407) (lf 105558753935384) (lf 131403384971407) (lf 131403384971407)) (node (lf 9224371956382669815962) (lf 963875879145603136) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139105067245805) (lf 134155384815696) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10537361547) (lf 837769597188259894) (lf 1044950569250865212) (lf 10537361547)) (node (lf 35737953443865) (lf 864776895999770652) (lf 35737953443865) (lf 35737953443865)) (node (lf 16577781959) (lf 860264503768612872) (lf 16577781959) (lf 16577781959)) (node (lf 3350935) (lf 1044909887320457224) (lf 3350935) (lf 3350935))) (node (node (lf 10805813393) (lf 7084252365015470014480) (lf 10805813393) (lf 10805813393)) (node (lf 1630279) (lf 1080956277062533160) (lf 1630279) (lf 1630279)) (node (lf 7584211047) (lf 860288693830090772) (lf 7584211047) (lf 7584211047)) (node (lf 3277107) (lf 8560036929110215540756) (lf 3277107) (lf 3277107)))) (node (node (node (lf 11476787339) (lf 3195245) (lf 11408998442) (lf 11476787339)) (node (lf 90068884532266470469812234) (lf 1116978477548142616) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 7852433491) (lf 9150422830154240180278) (lf 7852433491) (lf 7852433491)) (node (lf 66528440393833) (lf 1004418177570586674) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10403094675) (lf 138549404860440) (lf 828760191998033970) (lf 10403094675)) (node (lf 16308986035) (lf 136347495596056) (lf 16308986035) (lf 16308986035)) (node (lf 139103053766813) (lf 981897974504915022) (lf 139103053766813) (lf 139103053766813)) (node (lf 1007735) (lf 6567671468958578475016) (lf 1007735) (lf 1007735))) (node (node (lf 85837127663781805736280084) (lf 963875884313002048) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1116998273120780456) (lf 1134992876326518812) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 132506789404841) (lf 909832137216704520) (lf 132506789404841) (lf 132506789404841)) (node (lf 3440913) (lf 6272640659568023879692) (lf 3440913) (lf 3440913))) (node (node (lf 10773096719422698307588) (lf 9150341744470226436112) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 15570878600) (lf 9297942734051098345516) (lf 15570878600) (lf 15570878600)) (node (lf 1974385) (lf 12819136548) (lf 1974385) (lf 1974385)) (node (lf 3522875) (lf 990873288056635412) (lf 3522875) (lf 3522875)))))) (node (node (node (node (node (lf 155653) (lf 3408193) (lf 6789149506826970382372) (lf 155653)) (node (lf 11611218085) (lf 7600833256674315042832) (lf 11611218085) (lf 11611218085)) (node (lf 12175328519691862294538) (lf 7084387488397454164012) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 13577380161132323242088) (lf 1004411579561197604) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1155085) (lf 3285391) (lf 134151828045866) (lf 1155085)) (node (lf 129205167038635) (lf 837761893560287256) (lf 129205167038635) (lf 129205167038635)) (node (lf 7852499029) (lf 9150449851752004452406) (lf 7852499029) (lf 7852499029)) (node (lf 8121131065) (lf 1004413779926663224) (lf 8121131065) (lf 8121131065))) (node (node (lf 12013756563) (lf 837759151358033948) (lf 1062947375842558002) (lf 12013756563)) (node (lf 8929061901273685835922) (lf 1135024762163740696) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 778331) (lf 963883576398102606) (lf 778331) (lf 778331)) (node (lf 2105595) (lf 9002641686692668473352) (lf 2105595) (lf 2105595))) (node (node (lf 121506572230805) (lf 1135012670153392192) (lf 121506572230805) (lf 121506572230805)) (node (lf 32439015923739) (lf 1116978477548699676) (lf 32439015923739) (lf 32439015923739)) (node (lf 136905372803241) (lf 945860934235734024) (lf 136905372803241) (lf 136905372803241)) (node (lf 3195157) (lf 765688906493804556) (lf 3195157) (lf 3195157)))) (node (node (node (lf 2483101701) (lf 3342667) (lf 120957285662756) (lf 2483101701)) (node (lf 127005875364007) (lf 9297996761853464100880) (lf 127005875364007) (lf 127005875364007)) (node (lf 1941725) (lf 9150512896649229615148) (lf 1941725) (lf 1941725)) (node (lf 7986896947) (lf 1004418176765280294) (lf 7986896947) (lf 7986896947))) (node (node (lf 95118293082253) (lf 3219847) (lf 134152364916786) (lf 95118293082253)) (node (lf 59927477723179) (lf 94564442800152) (lf 59927477723179) (lf 59927477723179)) (node (lf 6510272597) (lf 864793388674187322) (lf 6510272597) (lf 6510272597)) (node (lf 2056315) (lf 1004413780866187334) (lf 2056315) (lf 2056315))) (node (node (lf 1237015) (lf 1080956280485314600) (lf 9002902921859335503928) (lf 1237015)) (node (lf 134152767963284) (lf 756690505747988508) (lf 134152767963284) (lf 134152767963284)) (node (lf 876611) (lf 1080983764853276756) (lf 876611) (lf 876611)) (node (lf 8658067577) (lf 91268592222216) (lf 8658067577) (lf 8658067577))) (node (node (lf 86441664369572614215221262) (lf 1080981569252753494) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 35738221912093) (lf 9150368779262130241576) (lf 35738221912093) (lf 35738221912093)) (node (lf 16846250187) (lf 12818939916) (lf 16846250187) (lf 16846250187)) (node (lf 3178789) (lf 801717704855011340) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11208417415) (lf 3227993) (lf 1044925280483246116) (lf 11208417415)) (node (lf 57727112224777) (lf 1080943082922999824) (lf 57727112224777) (lf 57727112224777)) (node (lf 1071978770998018190) (lf 1135001672419639340) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 13724936103172250681444) (lf 1564732) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 11745222795) (lf 734172510832263184) (lf 15838576700) (lf 11745222795)) (node (lf 1062944631225090188) (lf 963870381587218456) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 67626206978123) (lf 9298140900131284402234) (lf 67626206978123) (lf 67626206978123)) (node (lf 68727732019261) (lf 1062960575552520266) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1677893641) (lf 819750800632234030) (lf 1062958370958917692) (lf 1677893641)) (node (lf 9076653869361651925158) (lf 819740900531290140) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7449944167) (lf 9298276023513268551766) (lf 7449944167) (lf 7449944167)) (node (lf 1157563659344281792) (lf 129751499767816) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 1318945) (lf 837748699420622864) (lf 1318945) (lf 1318945)) (node (lf 96718788228421268288241696) (lf 8855301938875533361192) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 132507057873069) (lf 990868890211549196) (lf 132507057873069) (lf 132507057873069)) (node (lf 3375405) (lf 1062926485121630220) (lf 3375405) (lf 3375405)))) (node (node (node (lf 11342520455) (lf 3162467) (lf 129753513033766) (lf 11342520455)) (node (lf 828755251310133384) (lf 756690501989793816) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 102158438020455122562727954) (lf 95663954755630) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16712130803) (lf 15571083368) (lf 16712130803) (lf 16712130803))) (node (node (lf 720655664502898824) (lf 95668450738200) (lf 15838576720) (lf 720655664502898824)) (node (lf 8781505959233624260750) (lf 1135012667535654936) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 68725718605909) (lf 1135012667535818816) (lf 68725718605909) (lf 68725718605909)) (node (lf 141304224653533) (lf 1099000918718709842) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 12550627467) (lf 1080963977066709046) (lf 1062977062656868412) (lf 12550627467)) (node (lf 11511308769138242289688) (lf 927827290783072284) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 66528037642343) (lf 1004393985495842824) (lf 66528037642343) (lf 66528037642343)) (node (lf 3293449) (lf 8707908112678497615880) (lf 3293449) (lf 3293449))) (node (node (lf 303139) (lf 8855139796094808195088) (lf 303139) (lf 303139)) (node (lf 14430101703) (lf 981877084186689576) (lf 14430101703) (lf 14430101703)) (node (lf 7449731119) (lf 1004413777510744084) (lf 7449731119) (lf 7449731119)) (node (lf 3473719) (lf 108861583835156) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 155655) (lf 3522881) (lf 93469494558756) (lf 155655)) (node (lf 56628003282983) (lf 9150359758868735950864) (lf 56628003282983) (lf 56628003282983)) (node (lf 15772377291) (lf 8855274919476792344620) (lf 15772377291) (lf 15772377291)) (node (lf 13577380161132188991568) (lf 122606553006116) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 24740957888517) (lf 3506545) (lf 93463857561642) (lf 24740957888517)) (node (lf 129204361715851) (lf 963862685005709336) (lf 129204361715851) (lf 129204361715851)) (node (lf 1761367) (lf 8855364996966898057270) (lf 1761367) (lf 1761367)) (node (lf 136905775554745) (lf 1062972119954849848) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1220629) (lf 89620667432988) (lf 990889780731052082) (lf 1220629)) (node (lf 12013838485) (lf 131948912312344) (lf 12013838485) (lf 12013838485)) (node (lf 1827031) (lf 9298140911126400680014) (lf 1827031) (lf 1827031)) (node (lf 2105535) (lf 7453151213295266594824) (lf 2105535) (lf 2105535))) (node (node (lf 720662262378037388) (lf 1080977171206242382) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 138001260044443) (lf 6715389554328785485864) (lf 138001260044443) (lf 138001260044443)) (node (lf 1925227) (lf 1004423672310235144) (lf 1925227) (lf 1925227)) (node (lf 3326229) (lf 101164465455116) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1105927) (lf 3211601) (lf 828752495416639524) (lf 1105927)) (node (lf 8486285992611741450374) (lf 8855301925681393827856) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 129757137682572) (lf 94564443127852) (lf 129757137682572) (lf 129757137682572)) (node (lf 16846332147) (lf 1099000915765919782) (lf 16846332147) (lf 16846332147))) (node (node (lf 774704907479523466) (lf 3473789) (lf 12348686392) (lf 774704907479523466)) (node (lf 59926403915789) (lf 819750793317302296) (lf 59926403915789) (lf 59926403915789)) (node (lf 6510272537) (lf 9298023806540972556346) (lf 6510272537) (lf 6510272537)) (node (lf 8255135803) (lf 990900776048754758) (lf 8255135803) (lf 8255135803))) (node (node (lf 5838675991) (lf 819749701120606252) (lf 9002920936257845018680) (lf 5838675991)) (node (lf 30239992635415) (lf 774704903452196892) (lf 30239992635415) (lf 30239992635415)) (node (lf 1892515) (lf 136347495694420) (lf 1892515) (lf 1892515)) (node (lf 8658034801) (lf 8560036922513145774088) (lf 8658034801) (lf 8658034801))) (node (node (lf 1564833) (lf 1135026963804553306) (lf 1564833) (lf 1564833)) (node (lf 11658900734477227884572) (lf 8855256902879259574312) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 1941613) (lf 860288693293219852) (lf 1941613) (lf 1941613)) (node (lf 3309861) (lf 828739301277106188) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1122313) (lf 3391835) (lf 9003056033251550101540) (lf 1122313)) (node (lf 10920940896786378440712) (lf 8855401004873196158992) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 62127843434513) (lf 7084369475098456277038) (lf 62127843434513) (lf 62127843434513)) (node (lf 13724936103172250566740) (lf 14966898758) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 13892968591) (lf 819744752043212816) (lf 120959567364166) (lf 13892968591)) (node (lf 61026049810471) (lf 1135007169977434136) (lf 61026049810471) (lf 61026049810471)) (node (lf 104576584825608357357895706) (lf 9298239979323086733370) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68727329235005) (lf 122609640030288) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 84626873552489231146975240) (lf 864786790463569966) (lf 1062960569982206012) (lf 84626873552489231146975240)) (node (lf 1515577) (lf 7600896313666168111132) (lf 1515577) (lf 1515577)) (node (lf 6912794663) (lf 9150666044325327929434) (lf 6912794663) (lf 6912794663)) (node (lf 3219847) (lf 8117369107938839773192) (lf 3219847) (lf 3219847))) (node (node (lf 6509830173) (lf 963849490866044944) (lf 6509830173) (lf 6509830173)) (node (lf 140750441922744) (lf 927833888658145320) (lf 140750441922744) (lf 140750441922744)) (node (lf 16980517101) (lf 1099000914021089292) (lf 16980517101) (lf 16980517101)) (node (lf 3408175) (lf 1062926485121794060) (lf 3408175) (lf 3408175)))) (node (node (node (lf 2885787659) (lf 3342691) (lf 91264834306086) (lf 2885787659)) (node (lf 1044936279962468488) (lf 837755296490422296) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 133605361344659) (lf 963865984212058158) (lf 133605361344659) (lf 133605361344659)) (node (lf 16577880279) (lf 16376127604) (lf 16577880279) (lf 16577880279))) (node (node (lf 87970662170760) (lf 5637431320) (lf 134154512400466) (lf 87970662170760)) (node (lf 11289668611578869858322) (lf 1080977167783411736) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 53332555767837) (lf 1080969471202164800) (lf 53332555767837) (lf 53332555767837)) (node (lf 1153060609606975708) (lf 1062977068226936936) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 51129237069837) (lf 927843788759089210) (lf 1062977062656868432) (lf 51129237069837)) (node (lf 106115288719529) (lf 9150512887853136592924) (lf 106115288719529) (lf 106115288719529)) (node (lf 108807751488355205487820840) (lf 860285394489851912) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3178765) (lf 8117234002149041668108) (lf 3178765) (lf 3178765))) (node (node (lf 1351843) (lf 6715371526736136437776) (lf 1351843) (lf 1351843)) (node (lf 14430036103) (lf 1134999473396383784) (lf 14430036103) (lf 14430036103)) (node (lf 16175194287) (lf 1004423673115541524) (lf 16175194287) (lf 16175194287)) (node (lf 3211577) (lf 127553281785876) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1204359) (lf 3227975) (lf 8707628904894762926116) (lf 1204359)) (node (lf 56628540203047) (lf 9150368766067990708240) (lf 56628540203047) (lf 56628540203047)) (node (lf 129206509461643) (lf 864785692092792876) (lf 129206509461643) (lf 129206509461643)) (node (lf 1153054011731837160) (lf 1004423674189283364) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 9887652997286160605194) (lf 3228021) (lf 101167015591986) (lf 9887652997286160605194)) (node (lf 8633859947400709554314) (lf 1134999473395925016) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 135804116164807) (lf 1080963973643927606) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905641238713) (lf 6375997500) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10182728842672787832836) (lf 774711505823563816) (lf 891813885987225656) (lf 10182728842672787832836)) (node (lf 16443187365) (lf 1135039055815114776) (lf 16443187365) (lf 16443187365)) (node (lf 106390194929471084095471648) (lf 9150666037728258162766) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2056383) (lf 6272631650169745866760) (lf 2056383) (lf 2056383))) (node (node (lf 990878240020267148) (lf 10939531348) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1126004372998013082) (lf 7895981175048344272936) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 7315742763) (lf 1098983321566609416) (lf 7315742763) (lf 7315742763)) (node (lf 3391773) (lf 9395896332) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4764803079) (lf 3342673) (lf 8560118002699601379364) (lf 4764803079)) (node (lf 31338833174565) (lf 7896134284241535614992) (lf 31338833174565) (lf 31338833174565)) (node (lf 100949364644900102929465358) (lf 963864884700430380) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16577880243) (lf 105014769614890) (lf 16577880243) (lf 16577880243))) (node (node (lf 5301739535) (lf 3383707) (lf 129754720993336) (lf 5301739535)) (node (lf 95119232770189) (lf 95663954444312) (lf 95119232770189) (lf 95119232770189)) (node (lf 8120868889) (lf 963872580610719802) (lf 8120868889) (lf 8120868889)) (node (lf 16980598971) (lf 1062972120894373958) (lf 16980598971) (lf 16980598971))) (node (node (lf 14429642899) (lf 963864889196724268) (lf 8560280143281303289912) (lf 14429642899)) (node (lf 93696104730989123407855638) (lf 9150359765465805717532) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 133056612319394) (lf 1135043453861691476) (lf 133056612319394) (lf 133056612319394)) (node (lf 8657969217) (lf 101164197019656) (lf 8657969217) (lf 8657969217))) (node (node (lf 1564827) (lf 1117024659922944112) (lf 1564827) (lf 1564827)) (node (lf 516143) (lf 837761895305265192) (lf 516143) (lf 516143)) (node (lf 68727060930605) (lf 1004411577950584844) (lf 68727060930605) (lf 68727060930605)) (node (lf 3309863) (lf 8117396131735627300876) (lf 3309863) (lf 3309863)))) (node (node (node (lf 22541666230281) (lf 3342685) (lf 101166210285606) (lf 22541666230281)) (node (lf 128104447402149) (lf 9150566924451595370512) (lf 128104447402149) (lf 128104447402149)) (node (lf 1513271052884099088) (lf 837765193840148526) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16980582645) (lf 1564752) (lf 16980582645) (lf 16980582645))) (node (node (lf 44531361898505) (lf 89619862126608) (lf 13556645962) (lf 44531361898505)) (node (lf 11142328850567594819598) (lf 1116994970222805016) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8191345281055680184474) (lf 8855365002464456196160) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 114852675792889672121417788) (lf 129755190755408) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 3959644171) (lf 1080959579020197934) (lf 129749620490300) (lf 3959644171)) (node (lf 31339772715033) (lf 9150422815860589019164) (lf 31339772715033) (lf 31339772715033)) (node (lf 15638257831) (lf 1135043453861691488) (lf 15638257831) (lf 15638257831)) (node (lf 3293443) (lf 8560117987306438590472) (lf 3293443) (lf 3293443))) (node (node (lf 4362346513) (lf 1116971880478343184) (lf 4362346513) (lf 4362346513)) (node (lf 581699) (lf 963862685006069800) (lf 581699) (lf 581699)) (node (lf 1135039063399415980) (lf 12819005460) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3162419) (lf 738671708118220820) (lf 3162419) (lf 3162419)))) (node (node (node (lf 9597722763) (lf 3309929) (lf 1044926379995037734) (lf 9597722763)) (node (lf 32438613270539) (lf 981870486713761816) (lf 32438613270539) (lf 32438613270539)) (node (lf 133055538421906) (lf 9150666020136072118318) (lf 133055538421906) (lf 133055538421906)) (node (lf 16577650871) (lf 1004413779524010034) (lf 16577650871) (lf 16577650871))) (node (node (lf 5570207763) (lf 10939531288) (lf 129757942218856) (lf 5570207763)) (node (lf 12282388627) (lf 119852807913496) (lf 12282388627) (lf 12282388627)) (node (lf 12839366271999406669852) (lf 9298239982621621616704) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 1056891) (lf 6051162634893771505672) (lf 1056891) (lf 1056891))) (node (node (lf 51131384569869) (lf 1135009371618508858) (lf 51131384569869) (lf 51131384569869)) (node (lf 16711688377) (lf 85768350105628) (lf 16711688377) (lf 16711688377)) (node (lf 13282196226605860028456) (lf 105012487749640) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3293453) (lf 738667308729532428) (lf 3293453) (lf 3293453))) (node (node (lf 1351717) (lf 756683907872915472) (lf 1351717) (lf 1351717)) (node (lf 1630345) (lf 7084333445201925619756) (lf 1630345) (lf 1630345)) (node (lf 16040911023) (lf 1062972117538930708) (lf 16040911023) (lf 16040911023)) (node (lf 3391803) (lf 8117396136133673811988) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1335443) (lf 3162443) (lf 108862657576996) (lf 1335443)) (node (lf 127005338443943) (lf 9150404794865009737744) (lf 127005338443943) (lf 127005338443943)) (node (lf 1941707) (lf 9298023798844391161900) (lf 1941707) (lf 1941707)) (node (lf 140753663525096) (lf 14966636582) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 9731940491) (lf 3252619) (lf 11946033202) (lf 9731940491)) (node (lf 33538124898341) (lf 864785690750451736) (lf 33538124898341) (lf 33538124898341)) (node (lf 999917328870719638) (lf 1135007169977778230) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1153058410315284664) (lf 129757338239036) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10182981046450943836164) (lf 864783498371137576) (lf 1044936275599523896) (lf 10182981046450943836164)) (node (lf 134152768077988) (lf 6862945485923151052828) (lf 134152768077988) (lf 134152768077988)) (node (lf 827459) (lf 1080981565829988436) (lf 827459) (lf 827459)) (node (lf 1958111) (lf 738665111048454152) (lf 1958111) (lf 1958111))) (node (node (lf 778273) (lf 131948912214083) (lf 778273) (lf 778273)) (node (lf 68723839311931) (lf 9297933724652820332584) (lf 68723839311931) (lf 68723839311931)) (node (lf 15906726091) (lf 1004393985764278284) (lf 15906726091) (lf 15906726091)) (node (lf 3408159) (lf 129751768203276) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11208302727) (lf 3293523) (lf 909817289648865316) (lf 11208302727)) (node (lf 57728185999399) (lf 9298086833846011674640) (lf 57728185999399) (lf 57728185999399)) (node (lf 131405532684431) (lf 8855419034664868462636) (lf 131405532684431) (lf 131405532684431)) (node (lf 9224480056519836713138) (lf 12819251250) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9731956875) (lf 92369916026920) (lf 655420) (lf 9731956875)) (node (lf 95119165653132) (lf 837769590141796376) (lf 95119165653132) (lf 95119165653132)) (node (lf 1549304248285167640) (lf 1116994970223018042) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 16846250171) (lf 1004418179181199434) (lf 16846250171) (lf 16846250171))) (node (node (lf 13745439023113) (lf 1116987276527599660) (lf 9003074058645175894072) (lf 13745439023113)) (node (lf 135802102669479) (lf 783712103512260636) (lf 135802102669479) (lf 135802102669479)) (node (lf 7852630117) (lf 1080981565830070358) (lf 7852630117) (lf 7852630117)) (node (lf 17249050817) (lf 9127460872) (lf 17249050817) (lf 17249050817))) (node (node (lf 1826967) (lf 756683904919994384) (lf 1826967) (lf 1826967)) (node (lf 1564847) (lf 864783493069537320) (lf 1564847) (lf 1564847)) (node (lf 13429788191944845590572) (lf 105012756348940) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3244331) (lf 76971183144972) (lf 3244331) (lf 3244331)))) (node (node (node (lf 9740061028098481635332) (lf 3473761) (lf 11140726822) (lf 9740061028098481635332)) (node (lf 101716168319113) (lf 1134986279256850448) (lf 101716168319113) (lf 101716168319113)) (node (lf 63228026216531) (lf 9150449847353957941294) (lf 63228026216531) (lf 63228026216531)) (node (lf 7986896951) (lf 14966997074) (lf 7986896951) (lf 7986896951))) (node (node (lf 10035389081661512728588) (lf 89620666875928) (lf 134153975529546) (lf 10035389081661512728588)) (node (lf 855780147877691534) (lf 963875879145439256) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1810525) (lf 981890277923520576) (lf 1810525) (lf 1810525)) (node (lf 139105067245789) (lf 1004423677276291154) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 12550643867) (lf 864791194952532022) (lf 1062964968028782652) (lf 12550643867)) (node (lf 66524816023593) (lf 864776896805077020) (lf 66524816023593) (lf 66524816023593)) (node (lf 16577781927) (lf 860268901815189512) (lf 16577781927) (lf 16577781927)) (node (lf 3178761) (lf 1062924286098374664) (lf 3178761) (lf 3178761))) (node (node (lf 12953329821) (lf 7600761199080276983824) (lf 12953329821) (lf 12953329821)) (node (lf 12027736550504854511682) (lf 1116985074618368040) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7584211023) (lf 828743701672427540) (lf 7584211023) (lf 7584211023)) (node (lf 3309875) (lf 93468420816916) (lf 3309875) (lf 3309875)))) (node (node (node (lf 11476885643) (lf 3244397) (lf 11409162282) (lf 11476885643)) (node (lf 102816082665643) (lf 1134992876326060056) (lf 102816082665643) (lf 102816082665643)) (node (lf 5704933397) (lf 7600923349557583544374) (lf 5704933397) (lf 5704933397)) (node (lf 66528440295481) (lf 1062954527366152242) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 12013707411) (lf 756694358065217564) (lf 909824986230259762) (lf 12013707411)) (node (lf 16308920467) (lf 138546787287064) (lf 16308920467) (lf 16308920467)) (node (lf 16980353181) (lf 113256140800078) (lf 16980353181) (lf 16980353181)) (node (lf 1007727) (lf 630578718649188360) (lf 1007727) (lf 1007727))) (node (node (lf 85837127663781805736280076) (lf 981890282822516800) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1531963) (lf 963856088607408156) (lf 1531963) (lf 1531963)) (node (lf 16712016103) (lf 909801897895477256) (lf 16712016103) (lf 16712016103)) (node (lf 3457297) (lf 91268860657676) (lf 3457297) (lf 3457297))) (node (node (lf 10773348923201055662114) (lf 9297915697060171284496) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 1663051) (lf 7084369473998944649260) (lf 1663051) (lf 1663051)) (node (lf 62129856946257) (lf 14966620196) (lf 62129856946257) (lf 62129856946257)) (node (lf 3178813) (lf 1062930883168305172) (lf 3178813) (lf 3178813)))))) (node (node (node (node (node (lf 286725) (lf 3440961) (lf 747687702123823140) (lf 286725)) (node (lf 94569275629730) (lf 774698306382430224) (lf 94569275629730) (lf 94569275629730)) (node (lf 14698537163) (lf 7600896322462261133356) (lf 14698537163) (lf 14698537163)) (node (lf 13577312605488510992464) (lf 909817291058266148) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 15944059559947) (lf 3375473) (lf 801734196187250730) (lf 15944059559947)) (node (lf 129204227498123) (lf 864783491727163416) (lf 129204227498123) (lf 129204227498123)) (node (lf 6241820693) (lf 9298023804341949300790) (lf 6241820693) (lf 6241820693)) (node (lf 8121032761) (lf 122607895183416) (lf 8121032761) (lf 8121032761))) (node (node (lf 14161240211) (lf 864780749122306076) (lf 909824986633027634) (lf 14161240211)) (node (lf 12416606373) (lf 119853210615832) (lf 12416606373) (lf 12416606373)) (node (lf 778327) (lf 8855401038958056620110) (lf 778327) (lf 778327)) (node (lf 2105591) (lf 6051198663690790535176) (lf 2105591) (lf 2105591))) (node (node (lf 88521223348365) (lf 113260637093966) (lf 88521223348365) (lf 88521223348365)) (node (lf 67623924949035) (lf 1134992876326617116) (lf 67623924949035) (lf 67623924949035)) (node (lf 16175145129) (lf 945830694914506760) (lf 16175145129) (lf 16175145129)) (node (lf 3227925) (lf 8117333081340843999244) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1409392645) (lf 3359055) (lf 127554355527716) (lf 1409392645)) (node (lf 127005875298439) (lf 7600923328666862616592) (lf 127005875298439) (lf 127005875298439)) (node (lf 1810573) (lf 9298086849239174463532) (lf 1810573) (lf 1810573)) (node (lf 8255332403) (lf 1004423674323501094) (lf 8255332403) (lf 8255332403))) (node (node (lf 10537279629) (lf 3375485) (lf 12348522552) (lf 10537279629)) (node (lf 59926403964941) (lf 1080958476085461016) (lf 59926403964941) (lf 59926403964941)) (node (lf 8120885333) (lf 864793389479493690) (lf 8120885333) (lf 8120885333)) (node (lf 8389615707) (lf 108864469598278) (lf 8389615707) (lf 8389615707))) (node (node (lf 1677910035) (lf 1116985077504344104) (lf 8117477220718175928376) (lf 1677910035)) (node (lf 1499191) (lf 9150341751067296202780) (lf 1499191) (lf 1499191)) (node (lf 106994141370981130044981282) (lf 1117012562409111636) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658067569) (lf 6789149491433807593480) (lf 8658067569) (lf 8658067569))) (node (node (lf 1319067) (lf 1117010366271782998) (lf 1319067) (lf 1319067)) (node (lf 68723839311917) (lf 7084369471799921393704) (lf 68723839311917) (lf 68723839311917)) (node (lf 16846250155) (lf 9396019212) (lf 16846250155) (lf 16846250155)) (node (lf 3195173) (lf 8117369110137863028748) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13355901063) (lf 3277145) (lf 1062939679261163556) (lf 13355901063)) (node (lf 57728185999369) (lf 1116971880478834704) (lf 57728185999369) (lf 57728185999369)) (node (lf 8781650092016033906830) (lf 9150666019036560490540) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13724936103172250681428) (lf 778300) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 13892706443) (lf 756694357259911184) (lf 16375513148) (lf 13892706443)) (node (lf 129753983254668) (lf 100062001020952) (lf 129753983254668) (lf 129753983254668)) (node (lf 51133398212635) (lf 1116994970223116346) (lf 51133398212635) (lf 51133398212635)) (node (lf 70926889558109) (lf 1062972121162809418) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 3825410069) (lf 837765199141748782) (lf 111056043720764) (lf 3825410069)) (node (lf 9076653869361651925142) (lf 8855256896282189807644) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7986815079) (lf 1080983764853325914) (lf 7986815079) (lf 7986815079)) (node (lf 3162371) (lf 134149546344456) (lf 3162371) (lf 3162371))) (node (node (lf 2214830105) (lf 864770297587499024) (lf 2214830105) (lf 2214830105)) (node (lf 11806492703664705601568) (lf 9150449844055423057960) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16980484331) (lf 1004423672578670604) (lf 16980484331) (lf 16980484331)) (node (lf 3391789) (lf 8117477196528920117260) (lf 3391789) (lf 3391789)))) (node (node (node (lf 11342585993) (lf 3228003) (lf 134151559610406) (lf 11342585993)) (node (lf 1044936279962468516) (lf 774704900767711256) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 133605361377491) (lf 1080959575597416494) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712130791) (lf 15839256684) (lf 16712130791) (lf 16712130791))) (node (node (lf 720655664502898824) (lf 100066497314840) (lf 16375513168) (lf 720655664502898824)) (node (lf 1466419) (lf 113255335444504) (lf 1466419) (lf 1466419)) (node (lf 51133398294557) (lf 963875879816708160) (lf 51133398294557) (lf 51133398294557)) (node (lf 139104664527069) (lf 1044956066809110620) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 14698111115) (lf 1116992774085738550) (lf 1099005860212703292) (lf 14698111115)) (node (lf 12953526455) (lf 8043708243428550230044) (lf 12953526455) (lf 12953526455)) (node (lf 66528037642341) (lf 860280996443275272) (lf 66528037642341) (lf 66528037642341)) (node (lf 3326217) (lf 6051198665889813790732) (lf 3326217) (lf 3326217))) (node (node (lf 319523) (lf 9150287701274697891856) (lf 319523) (lf 319523)) (node (lf 15503843527) (lf 9298140890235679752232) (lf 15503843527) (lf 15503843527)) (node (lf 16175194347) (lf 105013293219860) (lf 16175194347) (lf 16175194347)) (node (lf 3506487) (lf 111060607123476) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 155659) (lf 3547567) (lf 765702100633337892) (lf 155659)) (node (lf 30239321546759) (lf 9297933711458680799248) (lf 30239321546759) (lf 30239321546759)) (node (lf 14698504331) (lf 9150422824656682041388) (lf 14698504331) (lf 14698504331)) (node (lf 132507192107241) (lf 945860936114782244) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 80999653353768227677749252) (lf 3539313) (lf 990885382684377130) (lf 80999653353768227677749252)) (node (lf 129205167022219) (lf 92365419511832) (lf 129205167022219) (lf 129205167022219)) (node (lf 5839151175) (lf 9150512902146787754038) (lf 5839151175) (lf 5839151175)) (node (lf 136905775456441) (lf 1099000916973879352) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 15944596496403) (lf 1080953531236483100) (lf 8560280139982768406578) (lf 15944596496403)) (node (lf 16443138213) (lf 136347495694360) (lf 16443138213) (lf 16443138213)) (node (lf 1827023) (lf 1080977167783559246) (lf 1827023) (lf 1827023)) (node (lf 2056439) (lf 666607517010395144) (lf 2056439) (lf 2056439))) (node (node (lf 8117288054694580748428) (lf 1135020366734786638) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 855786745484361882) (lf 7084324435803647606824) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7449976939) (lf 1044909887320743944) (lf 7449976939) (lf 7449976939)) (node (lf 3375385) (lf 9395732492) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1006706695) (lf 3244369) (lf 7305739405685070168100) (lf 1006706695)) (node (lf 8486322021408760414342) (lf 9150449830861283524624) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1695823) (lf 1080958476085788716) (lf 1695823) (lf 1695823)) (node (lf 16443662547) (lf 12819185706) (lf 16443662547) (lf 16443662547))) (node (node (lf 1171471) (lf 3506557) (lf 115461069619256) (lf 1171471)) (node (lf 59927477723149) (lf 837765192095219736) (lf 59927477723149) (lf 59927477723149)) (node (lf 8120885273) (lf 927843783457488954) (lf 8120885273) (lf 8120885273)) (node (lf 16980599027) (lf 1004423676470984774) (lf 16980599027) (lf 16980599027))) (node (node (lf 3691175955) (lf 837764099630121004) (lf 990893079265935416) (lf 3691175955)) (node (lf 65424633258023) (lf 8043555121041219354652) (lf 65424633258023) (lf 65424633258023)) (node (lf 1990891) (lf 138546787385428) (lf 1990891) (lf 1990891)) (node (lf 8658034785) (lf 93467615510536) (lf 8658034785) (lf 8658034785))) (node (node (lf 1826977) (lf 131952334995552) (lf 1826977) (lf 1826977)) (node (lf 532543) (lf 9150404808059149271080) (lf 532543) (lf 532543)) (node (lf 68727060930667) (lf 1004403881369075724) (lf 68727060930667) (lf 68727060930667)) (node (lf 3326245) (lf 7305739392490930634764) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13745036271623) (lf 3490139) (lf 93469628776486) (lf 13745036271623)) (node (lf 10920940896786378424328) (lf 9150548910053085855760) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 62128917192721) (lf 819750795330633774) (lf 62128917192721) (lf 62128917192721)) (node (lf 139104933028083) (lf 13557555274) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 7600842263877932630150) (lf 837759150552727568) (lf 127556637229126) (lf 7600842263877932630150)) (node (lf 11142112669538808283150) (lf 864793387331960856) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 121510733439179) (lf 9298276008120105762874) (lf 121510733439179) (lf 121510733439179)) (node (lf 68726792364093) (lf 120959097602128) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1269787) (lf 95668451049518) (lf 115454224498748) (lf 1269787)) (node (lf 35737953558569) (lf 837755298235498524) (lf 35737953558569) (lf 35737953558569)) (node (lf 16040927463) (lf 9298276025712291807322) (lf 16040927463) (lf 16040927463)) (node (lf 3227907) (lf 8560090965708674318344) (lf 3227907) (lf 3227907))) (node (node (lf 2214797329) (lf 981863889643962384) (lf 2214797329) (lf 2214797329)) (node (lf 1153027620231119008) (lf 8855364989270316662824) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 139104396091565) (lf 860277698713649172) (lf 139104396091565) (lf 139104396091565)) (node (lf 3457327) (lf 8560280119092047478796) (lf 3457327) (lf 3457327)))) (node (node (node (lf 5033271307) (lf 3178857) (lf 990883183661121574) (lf 5033271307)) (node (lf 1044936279962452104) (lf 864776894657298456) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 133055538446547) (lf 1080959575597514798) (lf 133055538446547) (lf 133055538446547)) (node (lf 16577880247) (lf 16375513183) (lf 16577880247) (lf 16577880247))) (node (node (lf 87970662154376) (lf 10939432984) (lf 127558113624156) (lf 87970662154376)) (node (lf 11289920813158002606098) (lf 1117005965339246616) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 68725987057693) (lf 1116998268757999680) (lf 68725987057693) (lf 68725987057693)) (node (lf 1153060609606910172) (lf 1062977062656868447) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 33537050976269) (lf 981886984287633466) (lf 9003002015344788996178) (lf 33537050976269)) (node (lf 136902151184567) (lf 9298086840443081441308) (lf 136902151184567) (lf 136902151184567)) (node (lf 13282160193960349040680) (lf 1004400582565707784) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3195149) (lf 6125057699778824273932) (lf 3195149) (lf 3195149))) (node (node (lf 1368227) (lf 6862945479326081286160) (lf 1368227) (lf 1368227)) (node (lf 127008023109831) (lf 9150666016837537234984) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040943823) (lf 1044916484390510612) (lf 16040943823) (lf 16040943823)) (node (lf 3309881) (lf 129752305074196) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 1335431) (lf 3260743) (lf 97867541135396) (lf 1335431)) (node (lf 88859811120682653817520134) (lf 7084369458605781860368) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 129207314768011) (lf 864785692898099244) (lf 129207314768011) (lf 129207314768011)) (node (lf 132507124990184) (lf 1062972118612672548) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 9887652997285959254020) (lf 3277173) (lf 11945869362) (lf 9887652997285959254020)) (node (lf 8633913990596238000266) (lf 783720896249823256) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 118211661586583) (lf 1116992771199762486) (lf 118211661586583) (lf 118211661586583)) (node (lf 141303956185273) (lf 14965932092) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 83418980732527781374738436) (lf 783718705078321192) (lf 909828284765143096) (lf 83418980732527781374738436)) (node (lf 16443187349) (lf 1135043453861691416) (lf 16443187349) (lf 16443187349)) (node (lf 843877) (lf 9298239990318203011150) (lf 843877) (lf 843877)) (node (lf 2023663) (lf 90169080578056) (lf 2023663) (lf 2023663))) (node (node (lf 990879889489035404) (lf 6443139139) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 9224227823600260169882) (lf 774711501327269928) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7181262891) (lf 666609717040283660) (lf 7181262891) (lf 7181262891)) (node (lf 3490077) (lf 115458116829196) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4765048839) (lf 3162451) (lf 8707691955289546227748) (lf 4765048839)) (node (lf 22542605918217) (lf 927820694518611984) (lf 22542605918217) (lf 22542605918217)) (node (lf 100949364644900102929432590) (lf 8855401020266358947884) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846315731) (lf 1004418177033715754) (lf 16846315731) (lf 16846315731))) (node (node (lf 3154239499) (lf 3408255) (lf 134152767569976) (lf 3154239499)) (node (lf 130303739125925) (lf 1080959575597105176) (lf 130303739125925) (lf 130303739125925)) (node (lf 8120967193) (lf 981886979388637242) (lf 8120967193) (lf 8120967193)) (node (lf 16846315739) (lf 1099000917913403462) (lf 16846315739) (lf 16846315739))) (node (node (lf 12282159239) (lf 981879287706239020) (lf 8707854095871248138296) (lf 12282159239)) (node (lf 93696104730989123407757334) (lf 9297933718055750565916) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 7315726437) (lf 981902372954128470) (lf 7315726437) (lf 7315726437)) (node (lf 8657838145) (lf 9127297032) (lf 8657838145) (lf 8657838145))) (node (node (lf 1826971) (lf 1135039058432458864) (lf 1826971) (lf 1826971)) (node (lf 1581247) (lf 837761896110571560) (lf 1581247) (lf 1581247)) (node (lf 13429788193594314408036) (lf 909832137485139980) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3424553) (lf 8560117989505461846028) (lf 3424553) (lf 3424553)))) (node (node (node (lf 79790579942186610048679940) (lf 3318163) (lf 11140562982) (lf 79790579942186610048679940)) (node (lf 101716168335497) (lf 9298140877041540218896) (lf 101716168335497) (lf 101716168335497)) (node (lf 1513271053890756624) (lf 837765194645454894) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 138555110105330) (lf 778320) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 44531361882121) (lf 1080953530431176720) (lf 120959835799626) (lf 44531361882121)) (node (lf 96218744414351) (lf 1135009369000722456) (lf 96218744414351) (lf 96218744414351)) (node (lf 9224371956933029675162) (lf 9150512907644345892928) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852565098911132447113276) (lf 129749620613200) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 6107389979) (lf 1116988376039227438) (lf 134148203872316) (lf 6107389979)) (node (lf 66524279136297) (lf 9297996768450533867548) (lf 66524279136297) (lf 66524279136297)) (node (lf 16040911047) (lf 9298276037806919712880) (lf 16040911047) (lf 16040911047)) (node (lf 3318163) (lf 8707691939896383438856) (lf 3318163) (lf 3318163))) (node (node (lf 6509830161) (lf 1134986279256260624) (lf 6509830161) (lf 6509830161)) (node (lf 614467) (lf 981877083783987240) (lf 614467) (lf 614467)) (node (lf 1957999) (lf 14966489108) (lf 1957999) (lf 1957999)) (node (lf 3195187) (lf 8117306064141126238228) (lf 3195187) (lf 3195187)))) (node (node (node (lf 10403029131) (lf 3342697) (lf 8707854085975643488294) (lf 10403029131)) (node (lf 58827831877675) (lf 85768349646872) (lf 58827831877675) (lf 58827831877675)) (node (lf 1089990970954113170) (lf 7084387493895012302902) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 9150697582724241866934) (lf 105015306485810) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5570453523) (lf 131952334995480) (lf 134155988795496) (lf 5570453523)) (node (lf 16308953267) (lf 6443139096) (lf 16308953267) (lf 16308953267)) (node (lf 16980353243) (lf 9298276011418640646208) (lf 16980353243) (lf 16980353243)) (node (lf 1056879) (lf 6272523563778688778248) (lf 1056879) (lf 1056879))) (node (node (lf 85835946946058649289785356) (lf 927847087293972544) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 16711622825) (lf 1080949679992766492) (lf 16711622825) (lf 16711622825)) (node (lf 136905372803303) (lf 891817738707189768) (lf 136905372803303) (lf 136905372803303)) (node (lf 3326221) (lf 738667310071709708) (lf 3326221) (lf 3326221))) (node (node (lf 24741763391493) (lf 756683908678221840) (lf 24741763391493) (lf 24741763391493)) (node (lf 15637995657) (lf 783720898799976492) (lf 15637995657) (lf 15637995657)) (node (lf 16040714415) (lf 1099000914557960212) (lf 16040714415) (lf 16040714415)) (node (lf 3473723) (lf 81369229656084) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 89070240874630) (lf 3195211) (lf 111061680865316) (lf 89070240874630)) (node (lf 100616656707719) (lf 7084387473004291375120) (lf 100616656707719) (lf 100616656707719)) (node (lf 1663117) (lf 927836086876094508) (lf 1663117) (lf 1663117)) (node (lf 1990771) (lf 1004400584578973734) (lf 1990771) (lf 1990771))) (node (node (lf 95118293049483) (lf 3424633) (lf 120958225186866) (lf 95118293049483)) (node (lf 24741897609229) (lf 927836086473162776) (lf 24741897609229) (lf 24741897609229)) (node (lf 1108007568553951382) (lf 9150666024534118629430) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1121531563521933496) (lf 134155384815676) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10182981046451145187332) (lf 92369916166184) (lf 1062950674377441336) (lf 10182981046451145187332)) (node (lf 134152768077972) (lf 7084306414808068325404) (lf 134152768077972) (lf 134152768077972)) (node (lf 876647) (lf 1117010363385823316) (lf 876647) (lf 876647)) (node (lf 1958079) (lf 8117306057544056471560) (lf 1958079) (lf 1958079))) (node (node (lf 221199) (lf 136350381572180) (lf 221199) (lf 221199)) (node (lf 33539064438813) (lf 6715398561528040243240) (lf 33539064438813) (lf 33539064438813)) (node (lf 15906726059) (lf 860280996711710732) (lf 15906726059) (lf 15906726059)) (node (lf 3473695) (lf 134149814779916) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13355786375) (lf 3342675) (lf 90165322678308) (lf 13355786375)) (node (lf 57727112241161) (lf 963849490866536464) (lf 57727112241161) (lf 57727112241161)) (node (lf 1071978770998051014) (lf 9298140892434703007788) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2007157) (lf 12819300408) (lf 2007157) (lf 2007157))) (node (node (lf 9731956871) (lf 94568939282476) (lf 14093533244) (lf 9731956871)) (node (lf 129753983303844) (lf 864791188308672536) (lf 129753983303844) (lf 129753983303844)) (node (lf 1549304248956256280) (lf 1135009369000935482) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 16846119099) (lf 990902975072010314) (lf 16846119099) (lf 16846119099))) (node (node (lf 1677910025) (lf 1135001672419213347) (lf 108857020432444) (lf 1677910025)) (node (lf 100617327796375) (lf 9150368772665060474908) (lf 100617327796375) (lf 100617327796375)) (node (lf 7315693605) (lf 1117010363385905238) (lf 7315693605) (lf 7315693605)) (node (lf 17249018097) (lf 115457848393736) (lf 17249018097) (lf 17249018097))) (node (node (lf 1564815) (lf 774698303697911824) (lf 1564815) (lf 1564815)) (node (lf 1581121) (lf 7896071247040891846696) (lf 1581121) (lf 1581121)) (node (lf 13429788193594314358828) (lf 122604942393356) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3260715) (lf 945832893065166860) (lf 3260715) (lf 3260715)))) (node (node (node (lf 9740061028098951421958) (lf 3490145) (lf 115459861659686) (lf 9740061028098951421958)) (node (lf 128105521160357) (lf 9150666003643397701648) (lf 128105521160357) (lf 128105521160357)) (node (lf 50033618214931) (lf 927837186387722286) (lf 50033618214931) (lf 50033618214931)) (node (lf 7986798679) (lf 14765514844) (lf 7986798679) (lf 7986798679))) (node (node (lf 10035389081661512728584) (lf 85766403489816) (lf 14093533264) (lf 10035389081661512728584)) (node (lf 1071961176664260774) (lf 105559559241752) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 53332555817045) (lf 105559559405632) (lf 53332555817045) (lf 53332555817045)) (node (lf 139105067180253) (lf 1044950569250971730) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 14698127515) (lf 927841589735833654) (lf 1044956066809086012) (lf 14698127515)) (node (lf 66524816023577) (lf 8855301932278463594524) (lf 66524816023577) (lf 66524816023577)) (node (lf 15503777959) (lf 666607518017028104) (lf 15503777959) (lf 15503777959)) (node (lf 3211529) (lf 990866690986868744) (lf 3211529) (lf 3211529))) (node (node (lf 12953329809) (lf 702640712344371216) (lf 12953329809) (lf 12953329809)) (node (lf 12027664488512300269574) (lf 1134999473396285480) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7584210991) (lf 891794096455729172) (lf 7584210991) (lf 7584210991)) (node (lf 3326259) (lf 97866467393556) (lf 3326259) (lf 3326259)))) (node (node (node (lf 13624369291) (lf 3260781) (lf 120957688315946) (lf 13624369291)) (node (lf 96218878664843) (lf 774711497837576216) (lf 96218878664843) (lf 96218878664843)) (node (lf 64327672045651) (lf 864791189650931766) (lf 64327672045651) (lf 64327672045651)) (node (lf 70926621122665) (lf 1062972119552196658) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 14161191059) (lf 774708756574732316) (lf 97861904072754) (lf 14161191059)) (node (lf 102816619585683) (lf 117654187327512) (lf 102816619585683) (lf 102816619585683)) (node (lf 138553297944732) (lf 1080977167783460942) (lf 138553297944732) (lf 138553297944732)) (node (lf 1007711) (lf 7453115184498247565320) (lf 1007711) (lf 1007711))) (node (node (lf 85837127663780156267462668) (lf 105564055797824) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 33539064487979) (lf 981870487116922908) (lf 33539064487979) (lf 33539064487979)) (node (lf 136904835915945) (lf 1004413776705437704) (lf 136904835915945) (lf 136904835915945)) (node (lf 3490065) (lf 747674507984289804) (lf 3490065) (lf 3490065))) (node (node (lf 88255274378863047984037892) (lf 6420241635954756255760) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12175328519692063694914) (lf 7600878308063751618604) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 62129722695761) (lf 860285396368900132) (lf 62129722695761) (lf 62129722695761)) (node (lf 3277117) (lf 8117513229723985657876) (lf 3277117) (lf 3277117)))))))
set_option maxRecDepth 524288 in
private def p38041 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4b1e7f590c1258b05bc7cc517f82ca45fa961c1cb07364b060a8817aa57f073443192bd82f61e66407879882f305ec1578178a5771ad41c852b985160e4295bc4b50962129c57f52b58bd2179c29a489f9142227a5d3d2b5174e2a1c1a98a82974f0d7c1ac8ba6a56b0d841ab835d157d4ab62aa858aa54b18ec9564baf975e4a92607cc0f16c22d541cc8b34a5671cec2e786eaa563143433883eb09414abe28687b3252e19c425052ad821211ca955cae315aa0e6455452a995c60e6c56a528f8b5214d2607d28f18360e6c60752a78576081a1c9c3b90725321601e80688f871654036852704f221b440087c2975f32141ad8351175d32165e3835519094a965658a93069e2b8a951c0ff08e94a86091929f802a01a294ece1508f2384294dc305003e0a2494cc16507294a5e01e822ea52b142c286846ea52715742ac8720a52309f41c842ef83d60bba947c39f074a32aa946c2af1ee54a2e07f8472a2b3121c8ac52898d6a0e4a8acc47d22b1483639d920c879f1cf41e752878a9200d42b8805d250b21d43b2c8570ec94a0e86990dd0862439a940c1ef0aaa08aa8dec0b30766177c399844f243e182c3e5d1bd0f9549fe05982d4a4fb076c27e9278872b0ee41ca527b87721ad41ca527982ba064a93bc5a901020a5a93ac1db014a03aa171c3bd05c549ce1db81dd079549c67c08f8f054a3e72937c2df24db17d42f88534a4d707a4036827aa4d346ec3b652679e6a035c7c652659fc2051479a52638e1e1c1435052618e4e1b4a411c3d70b2e208c92fc1e900e209ea8c9d1d902351ef642b878a8f1b20043c647b38abe464a3bec73d0ddd04be22781d70e66140c2ef83b501660df442c885d116a222c3cd87cb11661df4444925d05aa037406f86090c1609c42a5803300da00842ca853704f61f043de8857113a1d5443387b30022149c10b812f0cba0694381814f0d4a0e5292ec5df076a02cc169525b818203aa92cc73d07a10f1e39483af03b20e9c1e352578e560f1292ac5030e66113c28a525383be0f42928c06d23f51fc629e87f0a49f46ec3d2524da45e1ce4390524b8a1e14341f852498d1e1a5c3905247828a122408d47d580e209e2077c8a30fa903a607781ab01d1491606180e6a487042423b433587660cd290ac3af2429490602180cd07e148fe25284ad15f90c0600f919706020d1a91ec2b5040d48ee2869199003e05640e15239875e1ccc90c921f246f200c91ac8b50f9548ce42d879591561e52918d1bd104d48be35886af0a6948b60ef922b818203b2914d02120ba08dc79e420783da081a116c1ef0459464e0f7919287a70edc3a0836f07a5489e1db83d2a44b1a542c552238d6613ec37752218bbe182a90fc5df04160b52221c50f019a110a90ec50303b2485428a921b9016217e430885ea4330ecc1a79214a42f077c076521583b20f220d1c3b30416177c16a81a3066d484e8e2801ea4231ab40ab8388a41f0ee435e920d8bce1c820cbc50b07721afc3904195832a069c0cb51f78a4e47dc2de520b8a760802904c54d006e0f8a903c07d0a5a14a414c920582c2007a901c1ff00b648063d3875f914a1d7a351c5ed0c311a7e35187070d3d47fe43e87a8a3fb09140ff51fb8042035c04951f98a4e47de43c88a310c947960f2802923c947d615691f38bfe47c62c985b8a3df03f400f51ed83ca0a7410151eb8d9616ea8f4c0ad0306061c0e1487d913a21f28f3c6cb0c9547961568202a3c719d409d8346903b207445187a4a3c3120c07a811ca3bf150410151dd8cea04ec24f51db823a47663d58789910a1e228ebc81d11461db28eac68b0d221c828e9c5eb0c3147460d581a905c61c5c1a451cf8b3e14d28e6c5ed05c5472e29a82970d720bec1c9461d80f202b22dfc55504b20cec022822e8b7716fc28c85ba8c2f185c384861c8eaf164c2de474d8a721d7c3b2874d0eae224c43a86490a4215c28e4c14b0d0a27528e3c6bd0721470628f856e800f001c00291c0a38b03ec07c81c2888717dc22151c3877a0b828d5c50f0bee111a379c2a520251bc637887050de5002600480032355470631182eea34f143c22147b58f6a206642b88188f77469c3dd51bf8e06182c45991bd916a221a408c8a310391d263a48810a35f001c00291aea377228c3dd51b99026207a3f8c6cb0b791d6e3ad87f0907721bc44891b08ea71d4c41d51b7801200048dac54907c146ce2b888718e9a21c28d8c5710a42190a8d7c37f0c460bc23edc7530fb5204e3a68812a35b1a047cf51ab8b26100a411c40310461f028d4c5bd103a469e4518878a34b0fcc86442dd877a0b72411c75710451ec645187b0a3471ec445187eaa3431f648cfc89d0f79467642e919b91161df28ccc1350272007a8cbc1370266007a1e8c3b707a1465605980dea327012411751918a16101c221518f8fe622d4453518d875e0f1a8c5cf81055a420a8c4cf732052461e153900ca30b12cc25884a51605460e0d481b1032546060d581b3032507fe0f281fea2ff1c343828283072945f6386870502ba0e4a8bdd0c50bfe430a8bcd11d0bfe447a7b3c041008a070a783c251058d34e669c84b1094e34da69ccd49094a34e2779d1791de600840128f669de745e478380291de545e6011802700563bd28bbc2af054a3e028bac2a5055640328b9c1d90789) (ReplayFast.packedGroup 6 0xb8c2f88296a6df17349a6536d816609cc06e925d26d748d43bc5369a32e0d229b1c4ef26c54d9e35f84daa6cb019c9165363839a113c0459255260621740cf919b01b94d862e886168bc71aa40a883b109de1ca40e6850310b2216c3f98795110a0e2c1c4817b02fa1b54369921900da165431180f30b7221e48dd80ef0f4609e417786610bc6219a9afc44f25fd4bf62ee92fca6bb0ff4216535b81664d668c6930b01b94d5635c9354a6af02fc076535582c20c0c1cb535384fa470a9a8c88f0c114d3e0b484d8a69b161c30b534b8daa4d263cc88b0a68f019c0745345818603b29a1c1570d5a0e2a9a0c15709994cfe01e822ca67b0a84827533ba5d6145299cc55504594cde985918ca66b057c26c53338366039a998c15309d24cbe35384cca65b02d42ee80df048a182a995c40709b14ca629f82ad23ca4c9e8ff85bca6070734981530d814e076c98653258816020a991c40708854c8605380eaa63f101c98ec1690d7e136298dc3e508814c66089817aa62f0f9422293158e2e1282989c0a901d5183613891c28c0f183437b8606a623072c987c73523194c3606180eaa6171dfc40553098182470a983c7c910114c1639b918ca6074954919817ca60317348e952ff8e6e463490dd21b0a294bf605a8434a5c3030c97052fb9112182a97cd2b50c314bde35984d8911f203444747918f2a1e4297ac51525e7217c4464827904e1de2978c5f723854bbe2f282d4a5db1a9c26552eb8daa221442d52e9847e409a973c0a7031d4b960ee9226a59b00e401d81c2a5731d543cf4869834a21a2957c0dd0c121e063c0888ea53717ac2225291802601a2946c86d0a4d49fe1f984a0a4df17ac309525787ca1282928c0b501bd491e77c8f45054e3cba90ec5ed05bd1fee3fd8862a4331b4c29e86d4825f0ee409751cb83e2472a906c1f325351f0e0f487c286030eec18051b18a7246c2170c1ef05c1482e1de926e907714e441d51ed83de4b328efc1ef255d47460119246a39f07c48e751b58a82479a8b9c3af24392ebe1de92b891771ac4906482380e2208a45cc2ab251922de1da927e916b0ef494848b3974e2eba455c3af24ad1f562cb87d491530a9c92848a58e861862451c1ad23a122761ea91b4912f00ac8ef488b8a8247b2430c1e52415215e39b921885db07ac17641fb83ca07ea1e4c3af07910b4e1da82d284f707a413d427983d209e2427c1d523291456281851487bb0f541ee43e387aa0f8a19bc3b3066d085e0f3821685ab0ed416a42cf876a0b3a201c3d708050cce1d9833285a30ed4168420183ca08020fec1e503f9080e0f2820285e307ac178480f875e45ca1e2c3af07890f0e1d783c287830ebc1e0446387b2118a1efc3d507bd0f861ea83e088c30f6423044cd8a0a133221ac5090869132628284c88ed7203c3b5480d901e20323fdc80f0ff51fa640787e88fa7203c3e94781901e1e020d2c86103491e5e430879690572184415480190c2213a3bfc8610efd004640080108f5f20043d7477790021dda3b3c8010ecd1f7e40087de8eab215c3aa484990ae2122419c85710651dd642b8774907b215c41e475991161d62444c88b111120a644588288f9f222c3e747c991161f223dcc88b0f7101ce4558072910b22ac454484d915621323fac8ab0fe91f1e45587c690cf22d44334769916a1da2413c8b5104d1fce45a87f28fc322d43f0486d910a225a429c88510a5211e44288468fff22143ff482f913a20ba410c89d10411dc644e877090872294421482d914a20b23f6c8a50fd91e8e45187a28e8f228c3a34837914620da381c8bb0e0521ae45b870290d322e4381486791661c0a293c8690a4d219643385268f47219429347a190da149a3cfc86b0a4d06963d081a48f371e7c0d2476b8f4606923b4c79b034901ce3b480728eb31dac03940118eb200423aac75500211d463a880108e9f1d3c008474b8e9600423a3c74700210e261d8838887170ec41c544cb8a0a132a219c509086510de284843688030f5c200440587ae10121ffc3d707fd11961ec8464a5770ee495d52e384a632121e7c3b7079d4a5e0f79296a51f07c4947528987724a2293ec0a724f949560eb9254a42b1cdc90a525f8b2e497a92dc1df24b5490e31d9242a3cb14fc8f2521187624842904c3d5241147361de91cca38f0ee48e342df877a0b7a172c3bd05c9111e2878446852307c4148429583e20a52149c1f10525134e28584d28883143c220443f8a1e10fa222c50f08890d161dd834486930eec1a4434b87760d2a1cbc3b9072d0e461dc8390871f0ee41c7422f83de08ba115c1ef045508c60f78230852f07c414b422983de08a2251c50d0945128628684a0893f143424f434387760d0a1a3c3bb068d0c160f98304853307c414c449b8a1a126a24ec50d09390f361db83cc87970edc1e552e18bd6464226dc50b09b5135e28584d689ab142c26a44d98a16136293bc1f124ed4b7e0ee9258a3bb14348ee51e38776478a2dfc1ef0b7d4b762f6861a914303b4020822c8f2722843c942e1845208bc2ac82e0a5b70b7406480c100d11e763ce81a48f17215c3c5811a8f6f22843db47e391421f8a96cd0b50d9642da96bc5ed0c294b5602a8f34a5a7015479b52d183ba0f42967c7bd11314b3602092c904594b2e024855f07e14b2606480c5003d)) (q (ReplayFast.packedGroup 6 0x496e0ef925b288f0d9c1e55365a32e007c17a8346a4b74d9492d807903e203040ef83d10e0a1c24171922d007a4a5c00f8529288e0a5c0b0944985f20e4aa23c0a924b5484e03c81f124251a2632d83590d11511627484e71a5d510e1ac812b0cb60cdaa1fcf9b055a409aa1acf8d055a406289dd43522761a148b854358d021a1c89e542d895e12d468d4b2f965e30fc2718b36965f13842778b2ea85716d436c54238276128aa04c4e114f94fd6083810303854f568e182dd0e1217d4913837306ce4a5a9ddc3b902ba070a9bbc15d07294dbe0af840d09b131d635c8a558d7a14d251dcd010896291a4dac7330b6a1a9c27086d48def26d437b844f1476291c25989d48def29549b78a3b142a13f437b89b118ea1ad40ae92890dde1bc43188709088a469c982c3e71a9b102429a4c75a84628ec4da8a5b28124dbc51d8a1526ee508c8e589b514b650ac9fa4a55936a4dbc51d8a1526ee508c8e581ab018e032c066942d0bbe2954a218c7527aa4fd263ac1b309fa353252ac1ab036602bc27e88d914aa31d45118d4da87e4a2263ac27305a61f343fa934327aa28ba4dad36f1476285427e89b518ea06cc0d580c701960644665c121003d31d69b78a3b142a4ddc6a68a5f1aa213f4a1191cb0dee332c216840b1a6231d4a1d83e5094a350a665d3771a9a26d40508c7528760fa400f815928060be49444c759aa2075c63a93792776332c9828cf3285707749eac373079d28ee9868a3aa6f30a542f793d48def1bdc51d5325814e03a251dd36f26f2285650a8d5114be112c68a4a15942a113c2268d10942b296c2248a3a8def4dbca1192df261a285427e937723961bdca1d942b285a4c949fa8a2f14b62954a1a8a22a64b50ec992542ba87633cc6a88a5f1a9a075ca15543b8bee0334222542b9aa231d49828ccb264b4eec8c087c90102110237bd1cb26ee16b404284230142110c3e493bb264a33cc37b8a5ea64b50b49fa8a2f0f8a288a50ad36f284628548e5d42b188d28568e5936f0b8e4ddc96f85ad28460f9c50a943b0526510c29a93f519e64c9437b53f5889e33bc6638d490732055c9fa54439362113c4da5325810a0fa427e8533264950a614f8dfaa64b4604a21801f02b64c9237bc1d52852113c63a8ccb01661bdaa21c1210329510680d8f8f053e41eaa1fc1ab23de0642a1dc3e70b8e1ad40ae9289277607cc3e4943b0a6950f61fa83f304d150160989404a6870e641399342942b171c1f388d90a6a48bc50a943b89fa031c20591a70ca61c24376543987ea0fcc1374a15942a4b7c51787c92776288c1cc93b4a397171ca1183bd280617dc066844325e20574171840b043a472aa1bc38b28624632a1ac1d9260b09cc1cc86ad02ae4c14a19c38b28631fd4402542f80f21f22a16cc71089e2852a15cc43089e2832a14ccef1aa2310c63887c5198d1f262cf82948f8b177c1cc827305661f143e4923510120b4c0cd930ea84f076498253418d5a4d029bbc4f726ed1bde139839905661f143e4923510120b4c37b918ca84b13f437754238ba65086055941f840a0b1aa0ec15d2511506e0ea925d0e6a48d440183c89ec350040b48f6107294fd66638c4318e21ab49fa53bd90ce4ef2a0cd397233b467406e52af8e66075c95740c98192088c17153bfa77e0372a0bc033042d502e2fb940aa82b0b740dc834aa8271a9c36a53f7a7ee05ea414c82910b9504609d84a0a813113ca0447e98fd21c0aa07c27125e14cee394933aa81b4b24171540b819a0b8aa04c44d280634429fac27324ba4fd41c5540784e64972a02c6630669500e221927725e15006207816709b14ffe20393fe904f209c06f53ff8e0a1c249fec4d927f706cc8d353f9a69205f29fbc7970ff14fd63fa87cca6970544354934b02f94fce9a486d2a7e309fc8e153ef87621fcc3b48389024a0b9c1a353ed836613629f5c27d25e3033497853e98eaa1f02452c5d111494f8e8c0819327c6039a9f3c7150ddd4f960539244a7c7018c9e153e187ca11129efc6bd050a0e529d8c3b927614b36966801ea7bb0f9421f53dba59a01a29ecc1b301d94f5e1d293caa7ab16a48d3532b8d664caa9e9c3e908814f463ca817ca79f4a049a7c7b307f54bfe0ec92fe9ec30a5414885a9269d3cae7b08f1d04723caa9e6c05501bd4f2e8c6817d0f2e202a9e4c0b501b94abe2ee80b5255d4f1e87282ab20414e5621290e4a7234e5413e83d1034e06ac9c853538e224d4a9e2c74324a5049e094812705de1f6c3a8538d82a24e329e1c15902b6007a9c6c3a327194f060ef9258a77f466c3cd53bd910e18229ddc15d24f54ee6383870f0ddd4ede3bb8882a76b09cc83d53b38cda1c829d8c6b9072618d631a8720a75f07749d6c74307a14eae2f282d2a753077493c53a78ae24e9643887a6a7471c2417153a18d7a0e529cfc2710b5a0b0a9cec0b30bbe4aba9cdc3a90e5646322f1c3a30bc54e6605980dca72f13bc3948514a72b09f43828709072a06cc9a9539390ba22248cd8859246a02cc2ef9221116e08fc06f5391a6a61c441ca538f82a24e36354838aa717167c14953898e564e129c3c7430c354e168c693838daa4e064428804a6ff1cec980537d84e60e2a9bdc10d02994de60539346a6ef1acc9bac15f26554bae39992eb24a94dce1fe8434a6db022c9b6537185ba) (q (ReplayFast.packedGroup 6 0x107c2148ed51d8a3bb47598431236e205441084030b2e38e415a94d09aeb37fc6ba94db8852399a6bacdff1aea08cc0168e1b29aa37eca8e8e631c9635a420f803529e63954727886f0862536a6ffcd75005a37fc6fd8e6329ee399aa97cd9f2a0236daa7bce1b2a3a08cca7b88750eca549c6b48da5006a53d402d55279c36535472554f79c3608cca6a8e4b29e71524707c5370ade17fc72a4e0b8a9215ba6ffcd75005a37ec731841d1c3654741198dff1b4a386ca6a8d6929ea016c3ae87491c9639547278431113937fe70d951d29aa35a401a8e4a9aeb35d46fd4dcfa372100a6bacd7507720ef470d83bb045614a41148013053238ba6bacd751b09365605d92389aeb365470d820705360ef41dd83b9045614a41148013053253cca4794d5037e06b407282c31bfe35dc6b68d75083a373a6ffc3b9035a06d471e8e451b4a10941bf81931cbe53d40ba89d89bb722cc71f4d959c36081ca79802d0e3e1c3415d86151b29373e1bf8d811af610c44114d959c7a109c38687150dde0ee472a8e671c8a397c2ff837f0d9e33326c2c02d1cc53576a8e8dfa805b386ca6a83bb077a4a0412a855504b609641198231005a549c6ae8d611c06373ca7b81431bfe01743b18789023606ec38f81bf035a1c6c2c385890942111470580ed256e28526aed5271c360eec1de8555046200b4940823304b2096c12a8d951b0a14fca8781fb0f5a383c3b28d5d2996376aa87ce1b053653447338e2f08520a7c6d24e0f9c36549c1dd83bd250236142a0952f0a7e147412a825b1b2a07942aa8231002a00b411987a50f5a543c7078d910e8e10a420e8d5b00de35eaa87c7652a1d54ae900947c9b0b0eec70d83bd2502095412d95271b2a08cc6c282009b2b00aca7b8d5c9b0b54aca938e1b07760ef42aa8231002a4a0412c825b29aa06ec38d87ad0f7a54c46b88d5d1b2a00ac70784a1028e046c23e8d852a6718bc2394e0f81e603d47078d6caa63386ca93952f07760ef42aa8231005a54546ea552f87760ef494082591c7d54ae2a08e1b07760ef42aa8231005a4a0411982592a56009410087ad0eca01740a58e3eaa570eec70d83bd2502096c12c8d710d0a1c3438d863f0d3a535438f81bf035a11140768d810b0e2852a38c14b28e1549e70d83bb077a4a0412a8dfb0776386c1de855504620054a93829b29a254ac09181ad036a064c212918b053e49c2a95c4291cce0aac72255279c36549c213841f085254aaa96c0ab024554ae1dd83bd2502096c6b48e5f1c9e399c72280252a531b3ca6755278776386c1de928104b206b412d85550462004c12a81bf01ca35a471f8da502963b8ca7a89be9dc70ee41de95249c1f0ee41dd94b7060a18c47714dff81e603d46ff94b71c1d549616382bd2a47167c14c479f90321e7aa90c35906be2ff2a68c3b907760ef414994d10521547e3b29516aa3b094ca47551b87720eec07e8304a917522c3e588b6aa331b9c32b5517806a0172a8ac02b02860904a3755138c5e4a2aa88c257291d53ce1dc83bb077a08a4115801529e5543e0a1805caa1b01e414c550b80da024aa84d4d507760ef42a18549046200f46bb55078e2a0ee438f83bb077a0a6ca8285290b5608c40098290aa0b0ee41de829b05420a4c71755038a5208c2a80c3b9077a53fe2d48081053153f60128860a9f74e942b754e98a76090ca7454f98b2e100aa7bc0250046373a767c4311d9e130c7654de79d9e05c46f354f581ae3952a79c52b060953c607994dd29df4b3c8e854dd8a725372a76c3e30a42118a40bc753102d53ae29d94e9a74e2182a73c5410401539625784b71495293e52789d5095a296aa71d20103fd5386409874aa9bf270c1a989c6a94703cca5154dd8c465302a6dc7491139536631487a2a9af1d543d654d587760ef4a69c55f009208c2a68c529002608c2a67c53f040647fc3ab54cd8f4a1eb43d488110eea21f42018093089a16e2a65c14b00b9532603794bea98f15241ee54c58bfe16e28fdc06f23f5530e0378096a9831a042448648a97f1eb43ba8096a97b1eac4368644989b31341ac8ab0a97706342138190a97318bc32b54b787720eeca5ac1090c760c12a53d4a70125320e6798359190552ce2ef82d10fa71f4c38154b18d96312aa57cc1b06a2300aa56c3b9077a4e2aa55d3b7012d52a60368096a94f1dc43d454a580f20a42a51c11b23b22182a50c549293f00d41f1549d8056046c8ec8200a93718a407b8462a933080ca4bc649292b21b43d554938c461922a48c62f2545523e1dd83bd291b00f4114548b8bbe1822a44c3b10d52219aa43c7e11005521639a935983aa4d62a41c1f103de0b7aa40c46b094518e639f85850c2918d631c8634a8ff1aa436a53f1803e4b249f8547d805607eaa3dd1c305c60a04a3cc21d0a6951de38384a0a8eb06ac8d35473814e076c0c95471804a09042a0946f80ba51b69008200a8d705a435f84d6a8d302f405f801ea6174c2c1e4546782a251963548388a8c7174c37754618ce60d2aa2fc72909c214529e4c1d708964f22a2ec66302620cdaa2dc1df27ab0de4a27538f875609cc9c7525b83be030492d93d524595166277817ca8af18fc1914a9f88922a7aa2ac4ef17bd514e1209026a8a30dd4a27c741244d4d2e1d1934aa89b40a412190f4a8973cd485982452031) (ReplayFast.packedGroup 6 0x33e2abcc0370a9a0f82684c4b71a1155de3a98750a49711c494a80150a56492a3a7c74f2aeb2084a1155738c46192aab8c50b16f634a42718d2eaadf142c287956d810216a420c556b802602b2ab4c0d708622722ab3c50b160e129457a55658a1e558e57b8ae708922be2ab0c8850da1557e9c086d0aabb14342859242aab74b3c3255559868e0d2417b8b0b844214d253aca752ab22c1c2778b0aaab3138c2748b10aaaf02ec9d555558a1a143c5748aff08922c02aa4d5490a29554e2e68614aaa3143428584e109d6346269dc50d0a16348426f8d3a947f14342878cf9089628faaa7c71d0e161852aa6c7350bba075422692fba5f60f22aa5c733089e4954aa4d2f30c15551e39a83c2a5f74bec4045545a7021b4aaa1d4e300c155062268d04aa7f1434285953aaa7b18bc94a553b81fe11c2a9cc32705dd36766da92cb1b3954de5bd8b7389c22dcaa9ac6bf02d20e52a98c3a907462b3a9c2c72b0d4e4e12a97c6270d520bc2a04c1ef03da099a53aca75281229daa93c73f0d415396343823d0ae14cce0d39332949f539452754c18a725302a91c7bd107a046c2578462aa3b15548f34897855a225aa8dc52308c953360378593299953d615494f4aa230474a87c7890ee554262188a32aa0f47e4a6255058552080aa80c681097147860b791e0a9ef1acc26954f582de476c10154f38a6e38d4a54d3a503fd522e06b8098a8df01bc049542380de164c2014d758a9235d29e5cd7702de22643de91e0a5731654153926aa3cf0ce411751a98a96505a776c5490ae13b5633a94229d9f01bc2c991a908053ae61418165071d3ace07b82f11cfa080a753c02b06fe03cc13d87bf23761f6c3d282f10a36080a750c4c1080939f607787a49cef006414c421183ce083c10892b89c974c9c1004e3383964f2a70dc0f70c5211926ffc14500b937c600782f09bcf16542de4cc5998a33242718b569b7b21b443f4db785e21f7c3d04c11875230426d6c5ad057d364629786569b0b14841774d5d88fa35726c0c5950b7135ee019823728dd015e019814300ad35de241862123cd35b61a9835f1559359e15681fe805b3acc01648a980de130c202402d9b5a22a46b3802d1b0a14ec70d83bb077a35b46bb8ed51cee07f43d287ad0e921dd46db8d7b1b0200f4118852b2a3610a42128dbd1bce52a26bdc8a91aee3b540168d850a76386c0fe87a50e9236dc3d388710f5a1d948dd94d51d4e15246b681e5006a15bc2b883e100b61cb42ee841d29161f5475c4d77805a361429d95271aee00940ff87a50f5a1e9c3a4876510e235ea6bbc8a9005a361429d8dff005636446db8d77103536466b38e1b07760ef473e8d911be200f4a8d852b046137fe6c288a91ada00b429d81ff0f4a20447338429083a37fc6d24d6d805a361429d8e1b29aa35b401281ff0f4a1eb43d387490eca21c472a8e4b1af7152401a856f00b611341f04d6d9af6359c70d83b907760ef4294852f0462005401e83051ad935ee6b38e3d1c3635a41dc83bb077a00f47178231053214ac6adc019060922a60168d850a76386ca6a83bb077a3acc6bd9501115200f411885292a0a39546ad85951c6638d46cfc8771aef1ebc0fe4d5b9b0a17fc016853b1d9522a67598d7b07fa00b420f88a9055a0a84a9748a98b5a3acc6bd841f1ab654040168d850a76386ca6a81ff0f4e21c472a8e351aee1e9c43887ad0eea00b46c2853b1c3653542ff8e351b3e22a47194d7b805a361429d8e1b29aa35ec7538ea10bfe164c765829b054253447194ecb83fa3b168ff85b89af700b46c2853b1caa38d443b87af03fa16b401695071c3535d601a8d749acf00b46c2853b03ca386ca6a81bb0e2a06d438d8d7b1b5a359c20f842709b2549c1ea85491d6607fc3d287a710e23b1471a8eb90b261e8c30f86291d9612842374ec5a9b6359e70d94d51d66359c7254eb39b0a00b470d8233048a3aca6b3cd851ace36b46bd802d0a7607fc3d388711caa38d62a48db38bfe15ba6b3ce671b4a06fc20e84251b5a35ec0168d850a76386ca6a83bb077a07bc0da8d67291e00f4119823103fe14a43d287ad10221dd46d98083003e38bc03694a91bfe3a9c75c8de70b2e03fc2028ecf080537fe0368e1b29aa392c6ff8e4e9b6710946d68d7b07720ef414c806b012e397c0ba8e449acf36b46bd802d1b0a14ec1dc83bd1ad20914a7a81ff0f5a1dd4a8580931ace01aca914d9f805a361429d8e1b29aa382c6d94d679b5a35ec0168d850a76386ca6a8d9f1c66359c71a8035048a035c9014e0f80b64a142b74dad805a386c7628dad1c1d3b1670d829b29a200b414f8e2e9d67523c6b44dff8b2e10c42014d7b805a00a46bd8dff1c1f386c14d94d1005a367c150950e9bff00b470d8dad8852107ca83950e9af700b401280291b0a14ec70d8d7b1b6e206c3d781fd048610a46d64db79c36361401680252a1200a400094d5085210746d98dbd1aea36da6bdce1b1b0a00b40129509005214ec6ad948f046607f43d388711b4a383ca6d4d5b805a00940148d851c3653546ad8d771b22107c6c08e391af536b66ad95111b5935d621883e09abb051c08d402d9c3635746ba8dff1b0a107c70d94d51c9e392c0168d751caa38e62188009237246da016cd751bf600b470d951d1bff35a40108da4805b000c0168e1b29aa)))) (q (q (ReplayFast.packedGroup 6 0x363434087190ac61c2c34c8a3f15f535e638c85630e1606f434c8a3f2b0506f62a4854b037a54f46bc4d658ebe1e12581c02b023506f622c8a3f160615242a585170a42150c0de81b7062a0c5c1858de11ba6042c01580f51b3a046c3c1878901de1eac10082451aca0fd47118e732a7237e26cec02b0e3a07040a28d6507ea388c74881ef04ae00f499f94f5003e367403c91c29c2f21f42db4a3f8a92152c70b8a3f1b19385e2a4854b08f612247108d78947f15242a585632a7a35e423e847908ba28fc2138d9c960715242a58563160611746ce8e271af2385c23c8e309c2f152c2a48e170ac61a1c38c870b0d4238aa718c427147d38aeac18afa9c4f2c0c710d53f1bad2c0e2a4854b1c2e051c38c85630e161a843438b0f0a1a2c0c2528afa9af314342878e2525963aaa6b2c50d0a1e35e49658d649c2f14342878e832596388270ac24529f93676286850f1b3937e612b92969beb08e41228d649bc314342878de09bd701e414a4dd98ece206a686ccfb09d634326d4c45d085236a26d0cdeb2486376222fc45f084e36826dbc86f0ad5368622e8da8998b1d24904445f8e261c2c22f86ef1bae117c66283191b4236c67788eeb0d9e3a7a6d0cda11b571b243668e9c9b433ba43658e9a998b375c3858e650e32142c18c83130d3639847388e430d0635546a784df1a6930f676384c31dc1117e22e845f08ba10a46cc4a5381ee18a46db445f8e3a1c4c385845f0b3e0adc18c86ed0c36175222fca53036e1c4c1ca8e650e161c6418c830d06261a6c37684291b4236c46e68dab08be36ba529c4291b8d117e366837f0d06333a22ec45f083a11723ccc5ff01ae294a22ecdd7187a117422f8e650e3a1c2c662841b1c2a54fc94e86131c1a17fc2888d2a8e071e643814cc5863202147328cc50e320c6438586990e3a18540e081af0a1e03ac50a8e58998b0c4c7474c3d88be37d422e8e172ade021420d8ee91c761c4c38581af036e142c18c8ef10dd20c341ca8e9d032639fc1bf86cd1989117622f8e651c7238c422e8df51bf230f4a9f8ee09bf31434287854b0a9237e261ed56f1cd600a461e8d931c4e09148fe87ad0eca016c06b8ed8987b142c287853b2ade39ac61e8749005238ac0ff87ad0f4e1dd4438950b0ade0fd476c8eb5089a113c1ee8d0b1d4b116c67e4e2b805208cc11c8e2b190a0344a8587750f5a561261ed56f1cd600a429d876d0f4a07fc8fe82330472364c7158c8501a2542a22ec45d1bad30de19c822888bb38c422f956f1c7239ac73281f5010a1c74385861505821174a9f8e5c88bb079429d85950a1a143c61b8e4d259638742a5845c986f16542a4845d9cb20f64286850b0bfe541c61b845d187938c622f956f1c6139ae156829f1c7538e620e845f88be38e421280291cca14ec7288e6b055a47942c9806f2af539269d381fe9c73117c6eb8e49084a39940108ea51ca239640108e391ad60fd47264a538a1a142c5294ea59d8e364c7528ed89c933924735842508bd562e21895789c93375c7248dfd063239c2724c45f2b16394431f85932b1a1ddc44187f11c915636037870b0b5a1c4c285809702d61bac27f558b855e3922ac4c5371db636348f99587886255f643c8811284555ee28587ad0f521dd443e80970b7a55de0b586c109fd294e5228a5308b629328fec53b23f93a96a9f8ee10a1a143c1fa8eb52b0210c42478ae89c4f14342878035006637e675a92cb1c5537b62cf82969bc3152c2a48df9259638123b0c4251be9117e04281af036e1d8422f8ded031e389a6e9c50d0a1e152c2a48dd325963782693cea51a4d389e6fb8e650e161c6434c8681090a389c752cd2d09c62de2713c50b1a4d117e3b0845f1d4a389ca9f870b0e32142c34c9577098611e469355779dca121469685111d99559e6c483f51d55389e22f87611d4a54fc286850b2ace3b9423c8e26aacf1a047324e8f8d021a1c7474ea5aa7e3a92757c82b0869131e1eb8e1b01ee55da262c4c7098a21a2713c4c31a4612ac68c4d8d8a1a143c71692cb1d6d117e3b08eeb1cca54fc76e8ec108f6117a51fc50d0a1e152c2a48e2725963aba4f0c59f0ba91d86a9e8e650a1a143c75287611dba3b4c22f89e1147e0fd4757848f0862341251fced3010a070428681af0a16039c6c680d714a2116c52549e19da602140e0850d035e12cc25289e11d5e0fd40738d8d01ae27324f0c50d0a1e10c4574445f9da601bc1eb850d0a1e278422f957b1d5d117e7698085038214340d7850b0a1e4b2c1fa8e2701ce36340f38033047e28fc01080d700b629043ae845f0e8d27867698085038214340d78d1b091e3abc1fa80e72afa36323b0d53d010a39940e081af0a1e559c76685110ec233f42188eab07ea039cabe8d888ec33b340378085038214340d7850f2b0e10c475592cb07ea38940738d89006608fc01080d700b627843b084e70ee20242ac3c1af036e142c2878d0b09ce064c5b4556788f2559a4f0c50b13c213b452855678986142c691850d1a3212b4ab34ea5810a070428681af1d7a3b0475d84790a22346c2478ea507ea039cabe8d7e93c306bc0db850b03262782ac2c53b0052080a70dc4c31c35560624784312b01560eac1850d1a3e12b469655838a1a50b625b942cab0314342878d052aff12cc67c557d81ae290aabdc48f0862) (q (ReplayFast.packedGroup 6 0x1b4c9a4817aabe7082413355f187522cc2450d33f114157be0af84f909b113ee27d93348f231e440a655ed85e6478aad6c13b06954dc6ad69370abd71c2438b8698a57f4afc28a4a05889e112450255e9807e1102990c1db2641579e1798322993f0d7c1a88c9eabcb04d423a55e385e64a22af0c2f32512577e0d8834aaa3704aca8d474b8ebe1d2aaeec4d909a6058c239521b8e6e486c40755db83621362aecc54929d556ae2568d1c9c1700d4ad58e0aabaf12cc618c4b71861550e0129542abab04140e155d38d9e1b2c89c55d182760d22ad9d5b31871573e0e595cd875222aa426c84d1009572e2248b96a8db076c07553f982a64fe4a09481d804a00cc02dd46d00b5060640e840482ff05fc0cc81808e07140c3819458a4834b2c92082dc9a87354458984ad1a8527e604e936493e727e44f995c9889227daae3c36115c15716022822e97c72a445f784af17c5570e5488bdb09662fa2ae0c4f70dd156feadc8b131a6212cc6a855bd95c633bc2598ce2ab77012411655ad818a56b2a43c73103a2521a66accd5089633b2adcd5b9161a12c457c55b9896e12d469555b78eba016aadacaa509562a8aad9c4b7095e30d261ccaa9188612b461c55b1895e4822a43d443290e0f1254cc353153156be3a483e2ab5b01e416e40e583720392ad5d28500b556a60ef9226972b00640564099972e29fc2568b94812b02640018094ab4f0c240c64c238896308aad2c15d0725568e06082dc8c0721744448602ab430b642fc559f83b603b2263c06f098d56760ed818cab37188c07982f0ab33152c2b7559797920eac58f5595860e0e4aac9c11d2b23003c04b558f81e636a258ccb9d16320ea45c7558d80fa0a52529c3d914a5131e0f584c69d9714fc7654eb38c523aca9f8d48327e151ee936947a8f870a9c3e1554b8cda552a71dc0291c75015e11d80569b6714dc6d954f5805253d29e5c53d2795522e010948aa98b14dca6254a38056528aa15c72728554abe22692aea8b30734a2c4f618d7e3d829adc1d526b54f962a793e4a30b4adc8c24eeb83ae3baa6b3c0291acd55460158200912f079444b51e1804e478271ac5371c6934eeaa88d3aa3e714dc8f9544589c651129b1c3ab26c54d7e0eb935ea43f0ed490f557b854e55eaac4c743244d4e9e09b93a6a3fb00948fe51a9847e46a2a40c66d2901519e1d19466a6df13e49b7539b83964e6a9cbc1cd272d4cae27b932aa6eb13e49ba4baf8d7a2eba3eac1e90fa9068e1ab865b0345203e39b880ea85f0ae4a17558381864a6aac0c1a7036603aaabed57d2b0225d41cd8912ab030e741d48904aafb25ac4c283a3120d55ee036859504f155569b88290aa9714cc8cc801f07da12829f1c1db27c554e620580c70881504633a9410aa6f153c2a88720a5d713bc975551b8cb60cd2a85c07900ea470a414c515105210daa83c42901d153f61308206a9e7057c26b54538d6e057c23384f909ad4f962cc8534a7af1c7c38b850d02721284021c04303854e9e10f8348a627091ca29529d86d60ddc115524b81e639aa921c309032147d601682371ad1476e28780c3038546760f7855f245d23ce4798534934f269c25689b09a7f140c2838d3ea30b46145879185095234fa8b9c5ef0a693bae059844f233a4952774c1cd0e6e4f5a76ec73722e53b4e2da87270c113b1e05a844d0bba10da760c6310cad3a7e03c82969d3b1c2438886e89d371ce434c4e918186077c9894e8f83b64f92741c5dd2a9529366cc847d0912370ca9e8dcc946b28d42248a4c9c4707340bd4dc786a60d445874da98c460bba61ecc3d2a7a363438e870b0a1e158c7118da91b863b7422e841b084a378475e8ee10c263b3421885ff19fd36a67118d8d187a158c2478e83021a11746d48dc72a9e106c6dd8dbf2b025552741c5631b1a123c286850f1bae3784741842519f2346caa78d1d08923962741cdd71bc230f4711850d035e06dc6e3818f16e205bc74d4e239b1a30f42b18e2308f2123c26e850d035e06dc7418b71031e043422e8d1b0a2236fa741c479091e143474184e31a35388e26e8c3d2a7a06bc0db85631b8611740b8810d1bc2063c7118ecc987b54f46c68427083e1c74385850d0a1e158c2148613187a3b4c76e8ec11dd2389e2ff8431091e341a61ec71d0e16158c309850f1d1e30f47488ebd1c4e3b32748c50d091e11e42618d1d0bfe3aea747ce830e3a1c2c2b186130a163b8476685ff0a22351a741c50d0a16123c23c8d189cff20dc2314e71891e526a735c02b23b6080271dc2ad29e538e65e58bd908922f6a718d53716e92c865908449164938b667f8d2b08962912454c4c32a3622a2713c5110bfe10c46874e238a222dd26f0cd8d1bc21094213841b1c46389c244847d1c5a54f47648dcd1de20ab4ac44e2d8a76370c75e8ecd1dc210c4abe91f49c471c7438585631bc21094309841b1b1a143438c850f1c4654f423e8ecd062a1a8495b8ebd086234542ff8ee09c47388c6f084250836109c2448ec91c5a3734778958904a60a6c1034e2788fa3844244953d1c31206640c87ac9bc33784a9e848709123baa711cd8d07b638862b183fa9bc3121c23e8edc9ba71434285924a9b1b36347264d9da9f608026c6c50f0a1a4b2c70e4d5d81ea35726bcc4830c9128fea4a8200837b35e42a4854b037a) (ReplayFast.packedGroup 6 0x16e29d803500b52e365c78b9b06a62e32b88cb8f14fe0d7c5cd570fa3120a848c556cfa1ea5b067a2824520513c56b6782a7055a3c52ae5d5cb17215a8eb5196c0ae1b223cb55570b97862c941d28b96ae135c0c987570799de0d5c640570597862eac1a98beaae07223cb5b54f980e253e28b7c47d090e45ba7ffc489090a11ec7ff570196663062604cc15165a0e6c6044f7b85520a747bd4ef7853a3bda802d00501d15bfe11d832915055bf60ef83ce930f266c4c3844913295bee6178c2d0892307ab7cc1f103da0afa8b8d17106f52ff61ae835717f95bde1208f24ada70c2cb6956f5864a5acc18e56f3864a45c619c8322a017009402c92010405401638887090852109c3774f278a8243e2790c53b22e13c668028f271e423c4c11e8f189e4f3c9c12182351e593c9e7938f54a00b4014123823b0482402ab78d6012d295bbe11d9002a0d700541175005a0d6401411f9034a0d7091411b906aaddb15641164f2784723c9ab75c54b2dd308e4a754497892e136a40ec23710395b9e2ff8f44adcb003402c56e1a5d23d0cb708f16a5d35b949749002adcb091411b9062adc73d0c1218f16adc3091411c8f24adbf188432556ddadba3d6c78d82391e515b76b6e9045047e401ab6ec237048a41c2b6dcf451e2e0a8479756d9a0aa3cd411b9018adaf091402d56d5a102430c14e9026ada70d2c1bd56d18e221c2437596b18ca64ad283ac39b2d61402639995489e57402479550498caa3a6a804d049047e09148045049a09208dc83a56bd80ce5af40744991a30a2642b67cef705423bd2560c35315815b3616c964cad970ddcb5356bdad7a109cb61499f8e121c5cb53405b804a016a4c8c99f132a12ac4c856c9806a00cc82c5327855a4c9ab22c63b2c895b06b608b5cad8f40841568f94ad8b5b148ba9083053a40a22fcc5a30bf15a7683d82a7218945de15191772105595eb4e9656ad8b41ec86282a1203552bea578a9cad871c4438486eead83329c1cf8c16ad630544719569983da007a63ec35918f92a66a578a99155159d6b3a9698acc31fdc3e79556ab7b56f4b1fd63f2d61595eb309656981b3f14848829f208d2cce6068b3307322d4ab3ac35f2ce95a460ec81d111e9371e6e3969106be2b1a711c15309c6388ab5fc12306495af60339506ad771cd41e456b1ad622b7ab5ccf9b0d063e7ab5bc7350c114bce9798606ad6b32641a88b0cad6703f409156b189622b6ab3fc3372cfe0b42b57c35f06a6239ab56c8890c095a8eb518b5107322cc2b55c7350c095aa668f84ad15f55a9e32a869cad4b101c2204c0d874a0e6c60656a3874a0e6c60556a1acd618f295bd42d256e5926b248af6ad3f02748cb555986d25874aac4b0b86d2587409d95d12c0a2c2ab13d2bb2c4e4a22b4ed66103a2072c53b569bad360e741d48b50ad3733241cd8b8689971a9c0a984e909955a665a4835114f55a5e13e82bead2b1c4438486eb2d27194c93647fba72e1fec9c656919b8e326a56acad506a231eab47d68f073a0ea45aa568f97160e6c667568d93b628c2b37c71f0e3a168c14c966f00f6070a757ceaf10155a2e2e89654ad1307c40f682bcad0f00dc10b567d867209ba98cc4f12631276eb3e89db0746287ab1ed63d27195a169588534ad07194c1915681840a09a2b3fc7cf0fc959f61ce83a913b159ee091831aacb31c44b2c92b4ac8b042423a54df85e659141c94a17acf6537c1af8359142d59ee51789d506a22872414c7291051538ea71805cacf301241fd567782420632b3aca6f06a629aab39cacf06a62af2b38c2f31d71569e0ae95a7072559be03e965cacdb2d7465383a319e132ce1cd8cb2acd703fc0914d439a8659b4b358b0cacdb12dc2578d3cacd712ac58043f18aae0fc2b34c0c30881599e397873119d9599605f804aa40700949014c9f95920d4c5704c83993e320ab31c0452c9559860ec81cd03a629bab2fd3a726c959762d1829881cb06a4072565b99ea2d7c1d18ca8acb3194c959562583525892b2bcadf038e2d72b2ac1f103da0b02b29c2bb01d1594605480e8ac9f0b0c1c98298ac971c7c388871d0e12592a03ac07700ea070ab26c5a30529592e9498230ac9312ac579564785e64a24b22c1b1068d590e00c8122a7b3069c9ec564183660e5ab1fc4b7096a337ab06c1a92c1958f68c7947eac7704941a55639884203a2ad4c3732b5158de2d18292ac6b1bac21586ecac670becad2541583e207bc0f99414ac6310a430b562f83de07b4132562d8352127ab15c63125113a7627e85cd1d3958a61a38345026e08b2ac6c3912b1a0e4ab13c165052958360dc80eaabfb069c1e855d7abfa2aa4aeb8c42abfb57f4b068c2cac4b06e40764a5383d6294aa12c7110e125092b11c3e5093558862cc85d4ac3f05741798392ac3b07bc0f98344ac371c4438486eaac33522435483a3114e1b4a2a7c54f0b154fdea3383a302a24fda8b9c5f322e5585e17d8392ac2b0da410c82f706895486384871706ee194434d54afaa4252bab09c1f30c7614d2b08c373244d583e1b983ccac1b57f4aeb8aa0ac17238c29a5609927a14d2b03c9390a69581617b8346ac071c2438b865106d61a72b00c1f103de568aaffd199094157f625a84b1154957ee32086d2abf313dc26c55e58942579424d55f780f60a52afac6a702a6))) (q (ReplayFast.packedGroup 6 0x114c2ff85390a12140c3408451106220b4419884710f621d4a80856b0aea121428f82330b720a6c1fa8207108a362c41a8e12908b39bc29c84530bfe14242818451105a21ec340883310ea15ac28f85b9053615d411997af040e109c20d8e072f6236e2229ce690852109420e8e6f0a12140c42284851b8a3afcbd5881f102620b4a6384531d5a035c1fa8d8a908b39bc28485032a0221044228749102220bca6384531b4e5eac06b8ea307ea35f26afc4891abd5ef62ce8534af77142428285070a0634dc1f28d0aaf73026ca3648358bfe14242818451106a1ebc70a57b78a3e16dabd7c5090a065ebc22897b5905a207abd9c0150245540628385032a0136de2a494c70d021d246db57b18a12140c2ff97b108a147ae15791eaaf6320d43d791e4af57142428297aa89e7141428184f288c31414283862108c113ce36484f2af5f1424282859307fd531e2848507298d5eb61219550af5701bc20057a981fe007abd3c74929415e964178872af4718a417757a189fa5ceabcfc73d07995e7615b87c8af37164c2024f8587e63e12bccc4ef07524d7a90dc1d9243558deb1b94ff234d5e5e1dd866b0e415e562e28534af2715dc29a4f679ece08c2927d24f04055e4633884a0af1f17b48e680c5818a0b7aa4cc54129315e3631b86330e415e2e33687210c6e128a062c0c5052d5e262aa822ea31f463c1c557878e4a1aa49c6918f0da55e16316862b0e415e0e0e483ab011605f2bc0c1d52eff0e9c8c6577d8b06184abbdc12125915de60ea839923195dde1c9810b0d7e1ae423752ef81764bba711c3a91c455dd60bd8795100a0f02bb9c6670cca14d2bb8c6fd0da15dbe1028324aedb172429a576b8b120ddc102826eaed31d041ba92e4aecf17742268608a617075498557658cd25d8e1f2925703721112bb0c5832a4d475ea3791d728455d7e0ea805526174c2c06f575d87ca0feabadc57d245d5d6635986af0e1e57941f5922eaeaf1ce4374575587ca50ea90fc5690e5a02cc91087cb243d5d4e3278e9a80c319a4250405f80c2000402f49f9894257fc0509182933f267c4fc8243047a400aba8c55b0e415d3e06b8f9eae9b520c00f92c9007a0b8aba5c1ef05c95d260ea918c8fa714241da85e50fa60b52ba3c02b04025d168ec8114a66f075499b80daae8736442ea57418c5e11bab9fc5290ba95cf62269484933f42cc4cf9018ae77174c378573983920eac04593f8ae6f06ac0d980a52cee51a2b9ac59b0ba95cce1ba83ccae631c443828614ae4b15e4917571381560652b87c20b20ad5bc6382870f0d3150de8bd90bc8feb195437847cd8e221c1430c419b873209cc39a85df0f9a0b4c0cd819f286d1f363e692350fea200c1c58199261d4d4661e8e64823f1cd49a883c282331cfc30d4005823e001408c56d38a52166c924858aa9af079411b803329ae07eaaa4c733039a552258ec39d16395afe0b881751fc5512604094ff2892007ab5ec35b069e2b1a5d9cb1f17920e8c5d9566d873a2e22b33d69b2cd9592616c972480af008c02b4d778a7a35da9e5c02727954a661419298ab43168cad05633831659aab0ac72d2ccd581639e960eaba319bcb0255bb8cde5852a8dc3592a35359e29f8d66ab6b1ae4b1944fb8d6613eaad9c6752ba1548e2af95baa90304d4a40536f8d764dba262c505098952ce07a9522a00b0ed4a5941278256049a4fcd063046a409a4cfc23920a926464c896fd200a5af438887090e2e267cb2496f10dde5c9421389f9116658341a44d4386b60d7457d49f993f240144c8899f07ea0fe4b2487171a8530e661c95b32b69350eb068617215a42d485984a10bfe350a4fcd6bd200a26444cf83f92c92018cb7e87170c2e27e4b54d0ad216a42ccb4ac5ff2b7d27e6459961d13f1576eaed95e4ac93174c2e696bd200a26444cf96fd2c92194c2a79695040e1c5c1fa84292c1a0d2425088b32166406482a82392e255a5680280632d7a07bc93696ecac935af410389910e221c2418e86ed064a03f427e96bea85b1a1434390f6934f5aa469648f391e6269c47c48f391e623d425789a291e712dc25588f2a31750b4b244c0d9ee230328c4d1892e1e462c14f8f9cac0f08e48324f85883659a2614caa1185a12b46144aa3894a12cc5514f758a6a582cb0384ad1269264680289912d865af438b8f7507f241247c2842727825834b694f858e12264438886ea9eeb5af480280632dda26440f796949ee33dd415782a505563dc27bad1871eea0a847c25187855a461a4c8d3c113215cbe2248d01096e2b9ab96cce109662b82b95c3e528215c9e2578d10ab5756ac6954991884a5c9c38496bd0e221c5c376865506f65b4c09d960d013a26448cb5729896623dab93c4252d7a1c44802870900c65bb40f796930dd95c9601e96ecab9700dca705001ab962e627b7cf6f05464002b91cf9b04723df2b8fd71f21855c8681090e304724172b8fd01b0472415a5f2c4ed09ce2f92441c777110616eab8ec35d161d5c1eb83834f06ba326ab8dc4b115dd15662ac822aa5534aa453d570dae1a5aeaad5d5ab15f25c662528b00ab5712ccad5571799020d5456f52f58e664bd43045703ae065aeab8ac2f325752f862548be08c071ccc3018514ae2746145458bdd096e2f62ad0c5592b413e2679a90b3047e41525cdc2a91f11) (q (ReplayFast.packedGroup 6 0x35f629f8ec51acd356e2978d5a95330efc54c4d5983a207544e84d37aeda1baa687c34f0416415257fd6bf1ed205cc7c74a3f8a960ca411e857110de1ec40778217001a0bba45dc2b7040d210ea87811a8dff0fe473246f98a8228fcb6f411f8e5616d4bb8811e88cb188423245078a7609148fe93a51dd914060d49226880319a424d43ff83b602940c941a1a56a186a0ced73724e9065e20083f315fe0ffc32885090a06065c67e85071a0a2bfc334840107d6210c5b4898b0a0a342c1ff863f0dfe14040d0819d0df214d457581131a6e35646f78d7d1a26493445d85991a1e17fc6f94d7d88da0eac1d18c2119620a14a9a4d3795d633f45b4863f0caa0c5c68986a108da1d041d48cd296fb18ac24f4aff8a12140c0cb89f882cf059cbe04401832e210c1ff85090a0633f457597b10a0614242838d052822322c5758aff16d2262c2828d0b0cd2018409a8cfd0226048c6ef8ddd0d2a37bca6395ff102a01ac20788210802378a57fc34d06b20d4457f8d1119a619a43a086a095ff0d641aa97ba93f32bac68884b519f9210e0cb85090a0a140c68584f907fe065c28485050a06342c2838d051316361c9b785350ce20fac4fc443b88761b4221ec30f07250fbe35d97bd09b1065e0cb8453087a0fbc0cb870507fe18fc37f81a1033a1be4283850327fe4dd43718b7d0cae350468d874119ce210c57f49958e7e1cec32b483983be0f2a21ec1970a0a141c28184531a6d0fbe21e83ff0c5e065c38487070a0a141c2818d3707ca0fba21ec3ff0c5e065c38487050827101c209443ba7024632209c43f0876469a1f7cdc50889065e1ff843d07de18bc0cb83e51c0d065e0cb85050a06101c69143ef887a35f40cb85010a0626548b983ef27da1aec29a8413234e06fc41c87209afb065c28285031a45357e20383e51b713536a3e802b01e6464a21ec5070a06346c0cbc1970cf210f41ff8d4d1abe35f26c3c62d0c5e53ca6bec5070a06141469b8407297236da6afc1970cf20ffc6a6843d0a0e140c6a085051a6e18fc37f81a1033a1be432b862f080e13e46be8b7d19820e8c2368afe9a9b14142818507087a34dc1ff84f70a0a140c2838d370d66101caee862f1b6d34fe0b486bf0725065e283843d0a062bfc21e8d3f07fe141c281819716fa268c2828d370ca245cc4d1840726ea10fc1f386ba832f141c28189a30a0a34dc31f86ff0342067437c86550ca235048b9846d07460eac6608c352a6a0a14bb9819690870ea423644618cd2495a21ec43d08c206e4282850313520f946a648398e1e125421d443d887a101c9ee443d88c206e438b843d094112e6299865688db13c49f9931888c30ffc23093e108da18bc24bc3e526cd11b638b83e52bc91186230919088cf5e14317862b0376127a230c71108c206c420384970881118638b925688a71c24383976287df14ac29683ef27d9105e2c1861a87ff0ffc70985070a06105c229846d0a0e140c68d8467132a4fb2229c5070a060ffc22984171cde118425c83f326ce346a25cc5070a060fec236c3e51a35118628485070a060fd41fc943b1d623b7c23088391026210c1ee92090972150c7148685267e095c745441788a639bc20b8d5f07f25f1220bce6f1c260ffc203841708a6361c6c583f3087e110438b81b9018e032c92b83ff1c26141c28189a322e611b400f4d8b891237ba6c3c4070a0e140c07f93fb1b720f941f489a3003e1aeca004d5f9cde384c1ff840708a6141c2818db7084e357c23d8edf1b0e0fcc7c280d726ce292a6afc47b1b81105e1ff8e1307ce17cc203843e87ff14242818cfd1b1e5f0c28485031316141c6828e131cde114c20b950119fa1aecbe3848507fe357c6e48d8a87ff142428184531c26141c682898b082e33f47378489090a1aecbe384670a6a16346c783f30a0a365c75f8ead006a0f7c40a882107fd365e28485031316141c6828e131cde114c20b8cfd0d765f1c6c783f3084e37246cb8ddf1bc65eac01a91b907bd372628385030a12341423497be9b1f142428184531c26540420b8cfd1cde363c76184851dce109c2128dc909ee3bbc06b80211a265ebc2da91d6af8f136c0d8849d07e65f1623d8ede882f1424281841719f95f060b1801e882f540428485031316141c6828e1308a639bcbe083fb08f60fb41f584171dbd5f0628485031316141c6828e132f82119cbe1840d0a695f0e28185090afa5ec457557c19c260fcc28485031316141c682849b081a20ba20bc46908ce14d420b801eaf7f13e409157bb979a162468855019c26114ca808e6eaf6312d468855018a12140c1fc8cfd090a122423d8ee71bde3b7c9fdc4f92cd54fb68b9843f088a104c0dc9383af2214d221dc1b30876136a9b3c49d093606e438b8444a48b076c9224ea3a7060f12734c3e70be61112709c5030a0a142468597bb0a0e34dc4d4953923323536bc892570e2e19b46a6843e9c0f10fc22087171b8b06e42514db9887e110438893ec9b6f134c26a871127f5369ea6691e49afb05a49b346bb8d6e1aec29a48538bd6469a422c0c3088920d6417872090630074091482f8aa219b429a44f38e761862229ce6f08a617fc2848503106a5ebc27988451062531c41788149063106c75144f38bfe142428184511062214c24284f2908b14e46db8eac905f20bc22848359cde) (ReplayFast.packedGroup 6 0x4c4601993109b8b371496553118476532a980c22f250201048e152f9aa3e1eb2979c39b26211eee15285bd0f76497a92bc151074605f2921c4e927f1466e14880c72c6d464e0558192a323133ca4840dd901620ac22685dd016a4dcc05a844d101620243bf888901ba5d9c04285ad0859462e28693b29ddf03049904ee78c6a0c123e1c44d2e1119763f984ef0d5205449c683a3291251fc90c94590cba19843e14ebf8e76161c30a4af38a825412478d079212a0dfc85348ef81864c5c1f280e511db107cb3448a599062c4a41ac487090a3fc2414c1b10725209e395815309d238ca3dcc0b52e791cbe05a88271d8d178e1cd931102a250ca209c74106f20f320d1c1a315f60cce3a097328347068c4e585e315f22bdc209872f151615a41998e8315ce5d548c543338bc62be420981a313960ccc550882914e62bdc9b18afd0e7a022c26e84e315ea464435985ad0ddd104e0d189cb0bc62be41998aa1105229cc57b841301162acc75f8eeb15a213742718f6115e91cbe0d189cb0bc62be41998aa1105229cc57b93632c0a2bf22f1c4130346272c4148a7306662a8404581c90e5e2b9c05a80dd082620a453981a3139607248cd885d0bc62bda397c7430826068c4e5882914e60ccc550808b03922bdc39785e310ba466c9cc8ab32646474c57a85ad0b9a5114b9c8afc8bc71cbc77785148827068c4e5882914e60ccc550808b03920edc47785e315fa1c943dc8af90e862bdc277844b15ce143c2f591d30c3616b42e1857926965ce429a8ad115ea1ae4bc684128f73068c3dc89ca8bc7068c4e585e315f21ee62278af68bc71cf42f1930115cd178e0d189cb08962bda199c1a31396178c57e873d06662be42e78af70f72112c8e98ae68f7320a453985e315fa1cf41998af915ee229439793ad035e06ac2e781a3139607241db88ef0a2a216442e9235233620d455984ab0f722bca41ac82914e6068c4e581c90166037404282c304e2474c97947b98b9e17b496b91c305025c9441a43338bc62bf439e8333151620a453981a3139615a457b87b909562bcc4528e832eaa2b9a452c4dd09c62bd435994628f73068c4e58af7089e2a2c2b4872d156648848c58ee7111a19d409d94111056495c1ed8ec715cd178e57b83331516068c4e587b915f21d0c9d688ad03560d9c56185e31566082c2e891d323262b9c225905c8bc72be414d81a3139620a453988f111da4e448e68ad10f66178c94d88a48f731ee44148a7309de0ccc54581a31396113c2b4918d1d231b2c85e48ad8e860f323dcc333151622b455987b906ae2b0c748918a915b20a453984ef0e4a068c4e5939115a21aa41d197870da609c445792f110be2296573844b272d1ee60d183330592462c74887b9115a2be42eb88a49d230d9c6e048ad83460ccc4148a73059213bc281872511de2b0c3dc865b15f258643a193ad0ba22b440d392f90fcb1ae4b0b433386e608cc0d189cb105229cc57b872f2f3e2bf4277960f040a1d0c57c844f24aa216c442833315a20e8c3fd947f04e236b2199c29b0346272c47888ed272204bc55941a383be0f2c1b981a3278a2be20d1ca8b26da2bec2b48af724b62acc2ef81a315424f0457e9243105229ccaa484491d222b9a0d1d25b26da2bec0d18271105229cc559827315a24f14a9a8af915ea1cb42ef833315fa490c1d585b523ae504c54588ad0ad25ab2199d3c515f2177c9b68afb0e5a068c13881df0e7a5c5435a92bb079e56a456182e706160d34545820b0cb61bac2b483330b5a5ab43f253ddae7e162a9b6c1df28a1068e0d181df288d4bceaab8ae6a4eb0f94b3441a383464f0457e41a383be51449e28af924ea2a844148a7303462b4457b8e912e5e1fea0d1caf715f620a453981a310b24bcc9cb41a3a7222acc56192350fc2068c545931980ce5942979ce912e5d490e414924314e549d656193c515f2475c54585b50e4e077ca28925b15f62acc2b4820b0bbe0b443e58604a48713bc57b51d783be46e61b983caa3271564940861a905320a4bb48afaa3234abc9918ae690534b7c57e88291542464456883a10cf207741e593af06e62be454585b5218a15a4b9f858b218546460ee83cb275e0dcc545815d10522a8496f8afd03ba2be42da856925a21c148be8af72b4e490c26e918d014e272a8c6c44f25e64952414c1dd1052272c05288ef2e6e03aa414caf703ba4eb457c92df15fa4b441e587070e1246441b9918d089e075c2558af3064e23bc8c980af036606e4bbd80cd0942064457383db09ba17744145193a3860b8c13f87b32bfd46460ee83cb06e607749d68af915662bdc1e5844f1516487c8c6c36715853e1627e86f09ddf12dc26e8743272e138c57e8af50b9a1acc37747b99dce2f6457b8c931486319402a85690416510c12687b90fc93b9e25b89cb15862a2c559844f243d3b7e11a82371e693b56b7b90549d87195434f4ebf83924db26d3c53f1b4d3ac6b228ed49d5b03dcbd14e7d81ee39f4bd14e8b8a7607f2737c57f0a69384eb2294910639381e54c94ae9be70d74ae34def96260d6c6794da780520ab46d34de39bc6129c25a8b049bc734842578afc9bbf14a42c54ddd8a5a162a6e4c1f12e9537168ee87b29b835044a9195b29b6f0eec09995d51b2f19ac1a34d8f85ea0d0a6c5c7110725361e013816f012d))))) (q (q (q (ReplayFast.packedGroup 6 0x23944a3980312a213a4bf048e583ee252c1d481cb02a2232e0bb80852d1122c617481f303da22c213ac2e903e607b413a88b1869a0c7213ac27512b11b56055968884eb0de44a386a903ee252c1ce89550e6a09d4472894f03a222ac40288850daa13ac4a942e983ee252c174895911620ea41ce890106f2251a458c95505d2256431f81f712961cd40f681f1122e24041bc894704ea1aa436888b1101a251445581d51196029415e494583ee252c0f981ef069a239425c83512fb6251248bc2e912b218fc0fb894b122e25444ab88c0922f07dc4a5895505d2256431f87353006251c35489170da6255e458880d2735245e278894e918313a4bef437983e607c4beb41f9814a5a220fbc1f7125607e44ac82e983da07c413bc5d3057d07e60fc890111ca5da44ab84b5129d09d60f681f10b5a02ac16241f9b03a251c35481f712563cc40f681f12f920afc46585ad12a64bac2e8895483ef609c4a288e503f2255c1ac81f7122e3cc414d81f303da14c40f88373063622b481690892f7a0a842ea911e83f307dc48b829b304e251479881f3003607bc3a0837928b6232c9728901015a022c7bf8fad06523e820fbc8e5304e2514798981d128e23041aa8f4f06ea08cc4728f31002e07b40fb9045278a608446541f79e6207c483d81f703f22304c0e89471e62609c4a2827704ea43ecc1482eb05d20842c14c1f3212d43ee798906983de415a7a7c1f303da07bc0f8902d21f642247a79068b04f0d9c0f981ef304b0d141a187070a01607e39385b50da13d3e13b827505d60ba40fc81f704213cc6c13834d303a251c1ba837306ce23944a28f3112020e7c49598250226253a798d81f304e0dcc48b88e506ea255cc0e894703e6005c0f883a30742240449581dd2f924eb4465806912aa377402a85691e620dfc7a75827b03a251c0f981ed063a0c6cbde895907462404bb484b8af7b5ef4418582591ca04ac4ab8917303a251c00b81f12f92232c034805530461e3c3f0951b06fe3cbabe4c1ed03e25f22c11c1cf00aa0532c10c06900aa3c6ac0fd2df12b1411648b895703da25546ee856920895f0639397c08f23071c3c892c0b03b07cc0f88ef7871e069c77b8390b00705a4c01581b83e607c495d581993224dcac00c23330011bd639b930a8db31b6437a86d6b02f0d9c97253f7838e13bc0a393f6af7f1c3c38397bf072560562aa825b252d604e1c9838f0b4e37aac08c1d90892177497d580f88fa408ac06c54b0a7608e42b8580b906a3faac04c2392945601e3338560aa8b1cacaa283c2882f1cfc20b52c789ce13c42768d4a95ff2bfc9634ff79f7a45440b88ff6b00b07340e581c91455600e0f981f10d7e0e5a97dc73525f560061178f2aa73b113c9ce57ff8ba20afabfec2b504dd5fee39f85850d353b7e2c4826c9dab3b7c76a536b909e4dac45b57f98e221bb2bfbc20504c95fd60ed80a724f15fce3358348a31f1c3c37641998332463a7bdc1d12d753dbe7bd8f6e8c13113c30457f189e24302bf7c99127f15fb683c9019054242d2bf5d07920320a7c7c657e98e864b92960c3a325815f9e35a86ec8f8717743e157e58752209a8d0c62923415f8e14a91888c0711242ee8602afc3072c0a9817aafbf1a9c39586d2a86350c4a3357dd811638cabedc66b06895f663d89686a34303dc1bf82f12342497abebc15d071d5f564c89308afa70954117482985e60d141a1870f10515f4638787050d395a9e39c96a6ad0f1534b4357cf86320652be6c70f0dd55f2e2189154af9302a415e57c788924bd2be2c74107994f360e793ccaf870cf411757c18b6a51fabdfc1a7244d513e0ee944eaf7b07741e757bb83ba46e277bc70507a13bd677e8ef71de957f639e95fd25115ec63ae805caf5f09f416157ab85e60c72bbec73f2ef95e8e1d1947ea12706c40d48190a0971bcc8b0908f0542410a379d0930de6412a849c29d0556424abc3c5eb087d46ae06691aaaee30bcc6cb43d386de19ac1a381a907a55db63d9940aaec70d841ae8ae4ae971b9436f8720ae7b5e3423a5737873a51fa99dc4ef039a4cea03fc07f08315cce2cc859b0e41569ead383d0ae2b172c29a56f7a4da14d42cf91c29b8b12c46e2566d86260af2b2dc7390d41371654584b717b933362218dc49847596c6118b5307523332611c39b2cd9282e5058c2318815ab6a018dc4ac6f0a342f89308979f2f3c2258be8ac5b06ac38491c2ac330a0415f4d3d896634f2aeac13527e55356a6a807d051a57540e156178e2e1c243504415818e1052327c64f0a69575609d94d2ab8f1ecc17155ad826a127aad4c2950522169c1c941a18e7e0682a23c59f288d569e0d582e2aa933b0418d551f840a01a2a80c3eb026a5402a82c253040d540624f846b0a6953ce39d861aa9cb02a41035039a06a1a0481c54cb8e0e58b2a63c09f2c8552ce1638079057d2b6e0d18adaa95f1c1c38b861aa8c7173c15f545988fa52ca6f8c37f1be209eaa23cded052601ec1714415882a469aa19d50b2e99504e0b78fa8a7f7112c57643f18bd60fc29fcc0c105c5214e0618852a7e719a424f53ed839a138c28a53e18b3e0ae474f53b38e7e160c96e52d78b9a1cec96b4a3f8c4628fa8bbd17724e122e645c902905523e729ccc6752b59133e2679644a6e70f9442253638a9653929a5c14b2a2d) (q (ReplayFast.packedGroup 6 0xed40f7888d1bba24f447185690cb6510c71487e891a714c409793c52f921754469812f2f9207cc0f793991316238c49a88d7095e24f246bc1f303de235a4c5c531025e4f14be485d512492596298812f278a5f242ea81ed03e25b1449d495f83e607bc0f88391071e1c3caef4955a3ae04ba493c0a711c924960f681f12d89234e0f681f12d8a24b21d9c5ad273904be09781ed03e60c7444684b8825f0dcc097439783e607bc1b69824825f0e5c4af812f11e607b40f7888d1bba5b82097c39711e60a6c1d9813103da07c446389251252075c2ef844f025e246c46988fd03ba249c77588bd25e9249e26e84e11242057c8c948d38d5207b40f883a309de05449759303117b16b404282c4825f113c45e813103e6078c0f897d7025e4e5c47e439787660edc09881ed0a6207bc0f888d30baa5b1448a8941119224ec39480b303ae177c2279393272e517c47f893703ba142c0af839727b65b82469c3b311a6236e4c5888d096e24f246bc36f2fb5234e46b88d30e8604c400b88db00d2249cc0b8965131a082c4aa8928931b25a41d0895a92cb07b40f781f11e260a74791492783da006c0f880ad12ca3bd41d0898891b704c40f981ed003607bc0f897d707220e3c056870f03623dbc1a588db1252082c4b448db826225541d5820b1205234e0f981f1124e232446d898d07560e84469498d92a6231a493c3b3131a238444684b7124d263602a898b12a623ec1d583a111ba07cc0f897d711d1262e29985310a5a582a4c4c9050116233a4b2c94111b607b400d81f1015a244c0458ef492bf005c034495583e607c448a83ab0742246cbeb88fc91a7233cbeb88c4876726cc46a8923076623d44aa8055127223cc469495583e607c41d583a112a9234e44689b11246005c4d7806911ea3774469495592e25f5c48648d383de04c40f98569095e3cb44d1820b2732258a1d9c8d5002e07bc469893911e625541d980691e510ece46a8955002e07b41d980691e352556491805511e90ece4918131002e082c11a823712c601a429683b31ea20dbc2c54953802e07b40f7901b20ae01a447bc2371e6d23ce0f681f12ffd234e4d988d3135e235e14d801b275e02b447248d3853614c42fd85b50baa4312446d76903e607b41ba88310635142629981f30a6207bc29693990a120dac479450983e607bc9cc85330a6214b4bed88f2876707b40f796e0872f158c305888d11c61dfc9e641f78e1206ac913413183ee1424098960111a6262422597bd11ad04c628496b703ee04c40f981ef03e25804a41921d05ba231c38b85d70e121c4446b80af036606aca0a83972c22233c39981ed03e223440ec83b311920e6483e902105425c221d9c8d103b2233c466850311ee0ecc0f981ef03e243fc84697c720d923de36a945a87a3137c4bc413182625adc0fb81ef03e2520c16e8709035623dc1e8891c91ef07dc284813111ee251ca0488eb096e16244c1494786ee23ac25b898291ef520c0f881ef05ba06ac3849610826314240eb80d10a0607dc4a381ef03e21cdc4a9813111ee4114a13898b29060b7438b85d7015e5054c0d895e91ef13144a9480f86d20d0a262c1f303e209de84e837f20f904c61be83bf03da07c44c497bd02620e744aa8277136d04c605a81d703de07c4a4182dd0e2e175c38881b3037250544b2813106a223da098c737075e203c90d880b09ba20ac21b843507b60ff425084d9134a26ac33181310989254e0fb850912a607cc0f781f12906487416e87112c8225ca4c4c94703de07c490e898c92a71cdc0eb894703e6254c97f9427131625b4c01898909c61384484941d131d262e26e80dc92a7251c0f681f112a625b44c5892f2d120afc04285ad255d262e0f681f113164abc15282ab2021262e0f681f105460aa4808450983ee251c4c596b712465ef44d785dd0a1207cc0f781f12c02520c16e88d511a61c5c3848711015e06cc0d59415072e258c4b8981b2c2225fac0dc3b303e607bc0f8873503aa427483e905d2f8f0e14434c387065a0cbc43457bd83de07c490e56b783ee07bc0f8921d2d6d5e0632c834aaebf1cacbc056b783ee251cb00975f2d6e234c46b844b13195ade0f681ef03ee07c411996b6aebf07dcb00823303da07bc0f889af11a65ade96d922892f725fc47584ad12f55a2e2eb92faab9b02d498548d383ee251cae688d311a957360fb8947089e11344c555479192113c49c545b91a2233c1cd88c4a1f71774b815045a6be4bfc469c44911a53dfe27792fe911f5aac44795469e9f0764be34f31873a24ba6e4cdc911fe0e6c4974dc987320e944824959926226141d0896a92af24cc1cc896c92ab24ec4c0839912e5254e0f981f1071e0e440d987111b91254622689768f8707543e1494f873a5d224a5c35b2ebd251e06685f71b9125167ca829f204124ae2ee84492d6d09d60a294a283ef07dc13a892b122f07b40f8890191ca10a4b6248e583da07c4a2041f784ea24ac0fb894b07320e9c4a3981b12b109d60f681f12ffe09d2465c1ed03e20afc15e85ad010a490a458c0ab2d150ba62c1926e84eb0ba413a88b12f422402458c2753036251c17481f71296255439a81f303da072c0a8839b06460c74086834d078a202c3cb88ca84eb25640fb894b04ea24041d481cb05d207cc0f688b12b9a202c3cb8323021a) (ReplayFast.packedGroup 6 0x410a0bfc0a5026208549cd8803246a20143e387f3271e0cbc442880b0f2e0de41988215014a07b4821829f02fd0cbe109814f0662029414d81310a6207c4847955712da0cbc84882b30baa4b844c4432f829e0854052829b03da006c0f885b51ee225cc056842110a5084e0a78331042a0294097813103da07c410986d7025e029410a8331029e084c09881f1065e25ac266c273211e0de61bc842b0d11084e09889071216241435382732686055c0cd87f90fee1fcc48788010f9e200c266955704260ff442989088daf25f44b7872b04e658f483a82ad201d0cbe0a98331042a02940f681f10e56072c71991872709053e0f981f1071e0574c018215029e235c36b414f83e607c41c7815d014a0de4042832f042a1cac0a783910d4a0cc40f68e330e061fa62d696c48e074e240e888dc8daf2554485432f86f20cbc344c92501490cbe0f981f1071e0574042812f120e0854c01897d09d2257c4ae814f07221a941988131076a07bc2159101211e41bc4bf832f059a1ca43814379866223940524331842a029414d812f03e607c41d383ab12b25f5c4834215814a04bc0f981f1130a08541cc83a512ea5f5c4894215814a04c40f88215125241a4105896912be4ed44ba4215842a0ddc1bc421583e607c409880a5042a09cc4ba838f02ba00740f6967a842b04bc4c281f303de07c4828908721120ca44b488d313720d7c47d42138e565d249cd88c483c70d441a988f8816f0094a6b40a5825e07cc0f880a5131a250405b896507520e3c0ae88fe816f1fa44c68941014a0cc429985310a5a582c1b4892d0dae60a41bb893d069a1cac45f8233026207b40f181ef03a222ac4038809113e222405b948704d208542b186890b0e188c2a0893b03fa177cb5587a50b5e1e8a05bc04d069a0744455880b0efe201c3c986d730520ddc49e88bf046604c40f981ed03c624b40959487029a084c25a810d01e651f401583230f4a1eb4033863f01de1d1c3de88c92a5e02dc08e80db2d7e55123f4c0a5131a2504395833102620ed40f981ef2812158c47181d10fd25f6c2c2892d12760d442ef96bb214e5c3482a8e41212a200c362832f10cd1fa60f981ed115d1b5e0f6901a86f323ec4dc84b5134105fe0f981ed02fe1fa436c40a5866204bc4c28931104e02944b5980306f225f448386d706ee23ac4c181c70e4a232a36bc12f130a5a24052896b300625f44908379120e07cc0f883910d4a07b415f85ad010a07cc0f6831b063a043431f817f26921b5a490c4e90156241a469c1f303de2482052c0a511a524861b897da91a707cc0f7812f12ba07b41b497db115f12e418e40a5814a1b561bb8589281102960978983025e5a2447586d5039e071c46880a5120d1b56097968912c204ac0978985026202cc45786d502620ed44838151034a065c74a48af8e4a1aa40f681f1057e16b445786d10c8225e2413c12f12625a240978961025e261441381ed03e20afcb4481f330060e441c78379084625f438881b3120e174421584e9234e26044a890e0866304bc198898d12611efe0f981ef03e2413c1bf905286632484be483310f7e04bc29981ed0a6207bc2968941125e259439590571c8e406c11a83c31016200c46981d12c15248619887bf025e26344a0892f1192259439581d52e92391c490498d83da07c442bc2bf08525a22198c7bf02620ed40f981ef03e224a448a891b10ae1cacbe488c720ae391c83d9097016607544a782cd070a202c40181a5291204941988659069624624c5d69112fe074c47549659e6224c2490c80b1006234e09883b503e607bc0f8905720f6425c10582cd05960e144969489034a22f632c963a911725d4270896e90af24a41ce891a904f1b54abe480d815624123f4c10d28ad1efe09781f303e2600c1c8838f12be1a940a7815d0fd226144948969135a244c1a787bf101a133427189b2901b2144406921513651efe3f4892912be25a41be8131041604bc4c281f303da07bc0f88d0f0f7e415a3f4c1f303e20e3c0ae814f12be0df4097813103da07bc3f48827117a082c469890710ae343c3dfd003209e414c92f859700e23a9c3df91bb1fb21f6c3d283171116419a42bd803121624342708857109a4cba445d1af1115234e098812f03e607c41c7815d0fd2209c4af88bd0416600c0f683a9126225f427488d3057a07bc490842b20c1258605488d0924307bc213907691a704bc1d4893103e207b46d648bd92ba0ea44814827923a0ea447e47e9825e04c441387e9041622f448a482783e607c41c7815d07221a944af980303da257449689611206072c27488268fd307bc0f6900703e607c4828838f02ba0e44352980306fa04bc3f488d3117b07cc0f8838f02ba600c48e892111fa1cac0e588ca904f209c45e938891a704bc1be980303e607c41c7815d03de41440a7813111a6241c485872b069e0f0c4058803100248d4977895510464cba4aac4e11219234e0f788d320e62554212906e92ab600c46bc4ef09d226a2469c1ef03da04bc1be980303e607c41c886a5071e057482890071b5a1fa64988915126e23fc1a784e90396209caa293850052150492792b8825f07cc0f8812f278a5f244aa896511a6262c4a0872711ae0e4435287e891af259409797c91316250439388d312aa4f1449786a90fd304c448a820b0bbe))) (q (ReplayFast.packedGroup 6 0x363a1e8c6652ea50ece2f78414872f065c72b4387832e3b421c2c1971dad0de6164813125910cc6226932c865f073495f432d89d257d2093c1eb024d0c061df9674842719bc180405b848a016a0fcc48922dd05fe0ac9676829f4bc492040a59daa400c80c823b1e2d00764a2907c802f04c40f8801702fe4ed40a7817f002e00740528131076a07cc0f784fd116217341bc832f277214140ab81f9119202cc0eb8213010a0cc449985e508964f249df8779024a48d43f9834b116e4844196892c8663053c9bf80a48427029400e84fd029e1cec2e686ef0e22488c00d85312302084c20c926f059b0fcc2224213829e02942e6801d09fa10b20fcc0a5029e1cec00e85cd244613f400d8531261a029c20c842c829f05fc00b801d02620ed429985310a5a0cc410982cd03f20e141c38397126224ec49685df0e6a24e42819427100651cc0af89370d5a219c32d814e872f005c198892700390e1e00e84fd01490e16198801d014e0b340f981ef003a029427e9183101d0b36198801d03f20e14166853303e614c40f7852d125a4e647ba4385859a005c09881ef070a5c3c48a4385803a07e4198421384260cc600e80a525be07b40f88857002e60a4166817f02620ed40f981ef03e2232449d89310166177c0ea8735261e41ec82b8e4710060e141c3876910d2219c092978112590b360bf8017026207c49da417f802e07cc0f880a5257607b44c68901125d005e00e8017014e005c00e80a509fa5604a39414f8daa5822096c0c3234d005e00b817f059a0cc40a78399072e14140ab88f303aa04c405983b503e607bc48a86d511c624f4398835f0792202c0d2812b025a24b49cc8934872f05fc0a78399002e0de6052873b003a22c42e69223126d053e0a780a5002e1cec00e837912fa17349114379829e005c479893112fe007405281ed03e2173427e83d10de50cc60a7817f02620cc41cb837912b90e5e0f981ef27320cc40a7897a86630cc41cb84c502fd0e5e166844b014a005c39d801d03e607c495d88b10b9a474c4ab437984161efa198c01702fe0e64197c01d116224e2166c14f02fe029400b81ed03e223441cc946311910b2e1058f2482ff07cc0f880a52576005c0f6817f125e1734b6242159f020a747b9417f803a05ac0f981f1014a4aec0f685cf101a0b1200bc01d014a4b7c00b414f814a4b7c00e4017842a05fc0a7801703da07bc165897f059a247403496e0859b251ca0442cb814a07cc0f892bb026207b40f782cb281209a41a6837706d201344c596bb100e202c3f1877f059a0cbc198897111aa23d4a0d837f2a350cc609884b71186113c427432f803a029409886f7109e2362166c8e712ce12dc4b142cb814a07cc0f892bb059a142416542cd83e607c405292bb02620b344b888cf123602cc91c42cd8e6a04c40f681f107321efc1058923118e24540ec9689057e02141d942cb826207b40f7896312b6233448c87bf0166113c11e92e90de905fe052814f03e607c495d817f12e607cc0f890a106fe42020bfc14f02fd078e334904882ff02944c581f303e24aec0f690a121025b541bf850912d6256c474835102fd053e0f981f1014a4aec09881ed0ac6053c32a831d069a0ddc1b5898b03c60854165897f11a224748de895c85970e640bf4215935e5ca44cd417f826207b40f885df2e1a4bec2d6817e83c704c44b888cf123625cc8de895a829f56f42b18509026207b40f8898b2b7e053c2ef970d25f616b48ba817f857e551a0a7d6af03c6259a097d427246e0b5200ec01d014a174cb7c801d803a07cc0f880a5257604c40f7814f125e23fc49c8151039a0854c149057070e0b34165812f125a05fc49893c1072e254c48a412f82620b2c1668503076a082c43489150e6e04ba10ac1f303e2029495d8dc911b624c20bfc50302620ed40f981ef0e6e509c4058803034a22f4433414f803a07cc0f880a5257604c4139890503da006c48b83a5053a0a8c4b593c1015a3dca097d60512610076052801b029e04bc9e0898d015a23fc00e81f120f63e040b781231fb904be0a781f303e2029495d898d025e24c20a7c1f303e2029495d817f042a053c4b54215853607cc0f880a52576006c10980ad13123e020bfc1f102fe0e7c83d4213a78202920bfc17f014a04c4109890f0bbe0cbc1cc8907111a5bf41b9836711ba24441a688fd1206082c095865b2cfd084e14d81f303e2029495d93c5025e241a0bfc29b03e2029409881ed003602b47b8817f121a2314109890f042a17340f681f11736405210ac0a503da07c42e68c0c8427177c399925d0f9618220bfc39f11c9053e14d81f303e2029495d812f9b9241ea052c12f02fe053c10a80a50262084c48284ef12e10cbe0f8907a825f04c4052812f042709cc0f8833120f504be052812f029e25ac10a872b02fe137419889711116057ca3988cf11ca04c4042851126b505fe05281ed03e21fa4097814f042625ac0bf8331042a430427c897112de07649c242138662029409881f1099905fe0a78331014a04c40f8817f276a24120ccc6a90e565cdc0cc938882ff084c0a78331042a0294097813102fe25ac1398151271e1fe43fb87f30f2e1f3c45397832f8223444c092e12aae25da0bfc331042a029409881ed03e24e6c4018805246a1fcc3e3938f065e05fc7b882a1084e) (q (ReplayFast.packedGroup 6 0x1504324889111361d243d78201046e393472c8e1d006a4a7411791c3002a55bc728843107be123c2388e5c92ab54fc2128ecd1dc23af46d38dc2928f0094a75405b81ae016a480c0251af51e667329351128e38522b7d1b31125117e48b845f0e322554385869c88bf117c73284191cc214340d781b70a16011c18c865509fe06340558589040d117e4aa856308323984a9e871d03821c2c0d7856f08be3a2421384251b5e3a1c07386130f323a3222fc56308be30f42b7823f1202008ca9e814300ba1d743d891a9065225641878e7a92b330f411f856308be050c480802300ba1d8c3c48d5c8adf255461e81e7037a1064730953d1ae6362411e841b07b210946bf8d831b2614dc2ff85930ade0c3c43794d91add255e3f2853492ab0c4c20c8e610e261c2c18a89570dd6109c0d784191cc206dc285895492af10642128e6092ab063427f4953a55a0d2a4a8c5c30c31253e6ec8930928f48044a2c025006608dc02e494184b2547249ec9d1139a12ac4ea493b9ac6366c20c8e61038206bc287841b07e638340738e091c0a035ca84493988623b3a49bc28b072922a64088837115124d601282410df124ce2aa97d2902f123c4988817293524c62479208925f00a4a4c492d86964eb41bd4465af36003c23249298a8255ca492c6210c4624947084927855607f43d587a910da21f432585230fe12496aae8e009243160429a491b8bfe56aa48bc50d008d238e4718cfc921f08246fa823f1ac5106648784190a1a195402349158b8e244e3298534922339d473c84311ce5243e20c84dd0e261c2c374841d1221106620c8913121e55c2489c50b258e244c26f84e5170d244e28592c7170213ac5bf49118832244448989151236245a48ec4df09ca139c5c385cd1705245e48b84e712392456764847f12292476285850f16ce13b4685491b886211e448d49159d7a54fc48a491b890a24667728dd31d6d245e285850f16d2137c5b3491392263b34a9f8edb122b122c6eb491388fe3b6a488c41909ba1c4c385890f0dda55c2487c4190a16243c5b98b74921f142c27784e91a45243601596e89217143428580f101ea11c477249078c3e188431192951cf5116e2558d34883313740d781b70a16064c055890708b610644858c3309c230aa485c4eb09be30fa20cc90708b634ec25281b709ba06bc0c889070832116c69d8e971216138491f490b8e261c2c0db850b1a520e9c1d08cdd121e32da22dc419036e13740d781930156242c22d890d1d2d116e286850b186a30ec22d8c2c921b241c485890d09ba06bc0db81910e260e9c1d08913098613944888cb92ade4dda489c7130e1606dc2858ceb1986243e97283090725242e20c84dd035e06dc0c8953f1d99106648384dd035e06dc0c8953f032602aca39870b1216106474c8915122630b469783a70d9a243c66f49158e16142c61d8d4b074e1b34675890f921e3b92489c50f09ca344c6228a5d089a354c4898ebd08623aac214871d0e160fcc3094913aade108c71b82a51dc110660db84dd28e6241c485850d0a16143c20c8d0b1d4a341220cc907036e1374a39890b121a06bc0c980a10a1611e46918a430986238c48884231b561062488c1b709ba06bc0c980ab185a06443858e930d9a0e9c7648cdf121f0c5c972441989ba1c74285850f08461064bbe8d911b612436286850b1a82352c22d8d2e9217143c48584df09c2340c2258a489217142c287890908963432484ca4109d6295a483c4dd035e06dc0c987130e1610a43774905889a33f2481c1d92e11240601980351b19210601a884091ff11d431786af0dd923f605a93aa91f71c5c38485f30bde23e646e869c911f0d742b4888e91eb54c4536839d14dd23ce10c95bb082a49b4a06450186ce5efca6f83470e0a1402475c5c30a6923a62e3977291cf12b4224957e91cb23942248af92b7e12949f98b0091cb2b9c25284b115d24fcc57748e38896113469548dd8ca214d22e7c73b0b9e596430c48db91b62acc25b8c6891b712c42598ab891af235c6e288d997ba12cc54948d7951e2fac25a8bd891ab548ca0848d3896a12cc68848d191a2160c4698aef09562ba2469c4ad1a1123466828aeb0b065c9a420c48f028a03d425d88410e9220dca7648cf8c4614f436585950c9622448dd80ef1be1233612f820685a70b4c37e937c9197022ca0c48c9872e1da2463c40708592316399860a91871e54bc148c184e659849c7489f89f2057c44f48bf98522a8c55284a91869011e95b9185134d010e0238042917b15f429a48b189d25ce20b4c1690d7e51ac9528392915f4f0c0c748a7810216a414a489f83b64b9a446c0cb003d222e04f919890a3054c1d492ed111621440a392bc9117054c976884d2b9d21a622695c890af17fc85e48538002003408d484f8f3e0f82296c52d0aaa154c025801e904f1acc375480f8e2e1c2434d480d813a039a2bac55503de1a448ea97850b4e14d22b9c5750a2e15ca3fbc0231bfd1fa62ab97508f9f4e0436c47cbab02020a3dfd43301d50ba639f82e88ef307cc0f7836b2fb51c0e2c186692a4d1bd6388861a8de71cac4a746d78752230236ac72b2e6d119e2868466842714cc10946ad86d65dc2344d1f51bf5196e35995f88c1300a457945098e861a8a282c53b2f5913360ec8d58898b0754b5d44158266) (ReplayFast.packedGroup 6 0x358e999959c9abb33ac387965a9ab301e4c09829080ef01dc0564d4b802e1cecb9286ea9a77005c68fc1b303565dec0c64d118aba5f0a686c0170e765b4430a4d098ec21752683d17b114934164b885350e1e1c5c2d54ceb8caa337639c86ea99af0a2c65bc01712ad327e11793c3232e070a0c8c1b303560642647c70f0e0a1a6a641cc83074e0e945bd4c8399ca0eac5ad490780f2241c0564c75ab2e0e941d38b28987f1284023490780f2241c0c38045122d30f69d2857286070c0c29a4761aee61d8261ac6e112b12dce00b8b729853256429a4c0da07a10c481d4be18672534a5eac36929a52e6e019854b1c1d15ee307857a96e731d41ca4b6791ba203a580c82504612bcebb995268af7005c2bd8611121614d2568c5c32f260682551c6c90d9e431a549c0392bd10bfe17f828f003d2a26b6390e489af059c26b4a6da0423e5415490bc94af5dcc529c9910ec12936041801e94831aec2694a3f8e0e1c5c30c49b9804e1ef43ba9592936f03d46ae848f1cfe1e0a4d9d4bf03f522966418c9f114926c666b8351191d26be2a09550935b50d485a49aba33212724d4c4030a3207fa4d3c09d003d269638d870d0d39268e1ea83d9219526864d082c72fc526861638e068303164c0c049518bce25424cdc9892c9d025601395110129263e47a8b04931b00aca9447bb8b2a1eea454c6bb09b121962c983d70a7a18848fc91f088cb00b40f38e671c9e397c73684651cb51d4e07a8171004e22a43c1811c8a4f164c52944658a7a164c1eb84c30c42219429388210ea61192421c027108651ba4c5c167081e020a4c4c307058d05960b29204930b21c42b94983aa6a59124c0c82f2bfd140617985008dff13c437f497f808a01040e1497d889227424bdc539147d25e601d80630072241a4bbd52329a60dc48f1497586ee1a7a4b9d02b21ee09147a3497186d2597a4b7c2d92cb925b633486a081cf14fc0fe404381ce010a4b5c0e727b515d607385748fd3039c3f4496981ce53524b3c0e72e652596073973c92c7039cba5496181ce3b9a4afc0e71b6d2576073978a80eb039c03a495b81ce5e324acc0e72f0925560738f669277039cb69493781ce5e5a492c0e72a6d18d607386349233039c9dd491781ce484a488c0e727e9243e07392cc9217039c9d8490781ce47a2412c0e725251e6607392488ec3039c926472181ce475238ec0e7241d1c6607391c48e27039c39041c381ce070a385d3132dc51bfe39295fa8adf2b7c2528adc8a1f143c2b78bd9095a2f522b7c4b317c1143e5458a8d094a2a3a286c44326f1117607381ef0db61b842e392930a69106629c856f0c910f7e9448656837b147c20141af8752486a073c4191cc2109407383f907be06f423d81af0e161c6473286990d0238aa0dec3df037a1064730841b01ce0fd40d7871d0e1614342878eb71de23b24247843107f2399430985ff1a0d0f7e0de84191cc2106c21380e707ea06bc1ef8eb71de237347648ee507aa10c4037953f2aba508c22e8df71d020fe44858825004e07ac7328011006e37821efc1af01ce1c2c38c83df2a7e0fe47328dd70d321a042448e2a87bf06f420c8e610836109c073804d1dc23af4ab38dc30862164c6d394231c220f7c4088e2510f2094c103829b298a1bfa0dec4191cc2106c0d78edb1db23aec29e85930e2606f47664713835e3b6c07383f51d52123c23d86ff035e3b6c385850d0e32158c34086991a3d06f607383f51d520f54a9f955d1bd2241c73c83f903d639940de928d2981187ea5395848a17113c5e6445f8052529a22ec50d0a1e33e467e81b7895a2b9a0d7c4191cc254f407383f5084e109420d83f91cca4d44aa781af036e0f7e073804d2ace3af47668ee10383562c2189575102906de07384191cc20fe4a9e83f5084e109420d8e652a9e06bc22e850d08fa06dc754891b1d6906de07384191cc20fe4a9e83f5084e109420d8e652a9e06bc22e847d01ea0f64013935103ce14342878931006e123c40b881b002233e4488878d00de0c2c6ae8e84835f14342878dcb1b7636fc6e18e271b69039e6b5871907be0d3438580e70d3a245a073c0e707be0d340d784191cc214340db87190a16011cb5394bb09fd039e22f83df02961e6412083df069a06bc20c8e610a161c6428680472d4e13fc0c585630e3a070428784252efa039c2c495c3151e2a2474189bc88ef2b6c57e839d15a1117e22f8dfc87bf35ac721891708be1c4c38581b70e320dac1bb87610c7e0f7c34c851b0c3e249431186210afa243c48c8145120211dc73d8e2503e6479c94e88bd002a24dc18244778a1a142caae847720d6387a48cc50d0a163682487d53f061239ea3b0c45f083239843b08dd7062e246470c47618ec20ddc0a2890f0d2a160cab28eda921f117c38587191cca1a6461e890f15151d8622f87611c3254f418b8e1108fa375a3b0c4191cc21d8418b89198836109c2128edb1d9237346d38ef08ec31064730870b0e32375c0a2847d084e29343b087990d311d8620c8e61084e106c0e081af0a1e1a5448c8ec91db6039cab443df88be1064730870b0e3218fc34c83df08f6122420d8427127625546cc8de91bca369c3b0495588322554730493b9c2254fc6e843df87e615f422f83df127610642138e6087bf0ddc1b586790e3a0704286850b004a)))) (q (q (ReplayFast.packedGroup 6 0x41de5e18beb06be2a3a839d61d26d1371e336849a9b27371c6c9506f86a2324a160c287058141b6327869c8607005c1818394820b04140e1506b805a08ec6b4506985f60e425d4cba9151523e6a3793b723e115de2bb873f2ee623e211ac02d046a37ea828c35b069e2b0a6fec73f0d352ece5b0835716812c765d98b1c990f321c5724bb99bfa2a525d9cbb307520e6c5dc4b1d96522c7458f5045a7b20e52818c2f9071d3a8e3958ea2a02b0c4cb219524a02734bc65c839d19bd39ce395955f11550c0e142830307252db6a69826896ab466424f4b3fa56a39ca3e9cb3f17162d245b68b550e521f4a808c07d05312d9e7a09061046e409230acb670c29401eb2883f6984b0d7c6124c43954a310c1af8c169bc337843894a9b95362a72770c4b3172523de80d88f720ad3a0e317810a9ae335c460b4e7fadde3c5a701d7731c561b6c3894bfd97fa2a72625c01711b91f4e05d820b0d521f4a1fbcc4b07ee575a625c0170e7e160c5b3861a980b0e8c6024b35966a0ea46254c11873630426e7c73b29e6173438886ee95372aac1ce8a9a9ae357c46224d61ad4612dc6074c03807a601a5fecaab0752299a1e1c731078520be387882e96cf179c2f48e0092bb00b44ae823b046a3582568cbfd18360d3c601495d805a35c411b8e028c3f00a430f491d923a306c1ad8aa8923b0d741b08a9c9217179c2f48b6691ab23549cc43f7853639fc10383f691a314e411f43f787ee10a46e743f781d23b841fb8dcf042a167c9e280170536560446886110c1e15e429a900712162d2a468d5812c1a0fdc6e782150b3e4f1473f829b0dea52bc8038c7516960e4c46896490c361cfc179837b11663a0a468d3c5002e373c73f899f05f62b4474b837a87ef373c2e695812c1a42f46e782150b3e38bc00b829b123a1844307857907ee14d4ac190b9121625744689277086242ea48ec29b042a373c2cf90072b0242f42fd86f5083a109486084d90a222472803ceef2bee4c827fac0172786064a7c3c3eb07da36c27bac16709a93dc67bc82a320250a76154829d1f0d1d4e24087529edf51545914f678362020c8cb4f29802e10949f1496192c20c8a346c68d1e513d468478fc1053e410a643cbc906aa321a798c73f295e1a82796caf515ee138457e4f2992ce2372793ca8f17860d445d54ba9977a0d445d44bbf977e2f0a791c71902453c6e10592ee9deb13b42758b28923b3bd448e92c716fd3bd66978ef51a453c4e39890748e171c2ca254ef589c213a448e8b7481cb5a7c0724ef192b2195a773c95d27053b968cc95ff2f2219b44754dd38ce2374a770c5cd1b9f373c30b4edb802e193c3754ed9964e2c6c1a98b1e9703137c5c04ed78a762072768c349060e0d2a767d33d2005382e29d80251c152e6e8cb837a847f08fc5cd4ecda822011a764c52b0cad382e1228e0a9b9f160c6e74ebd947e3aeeaff80469b9f0fe41f99625147e30fa2cbc59700e210c46e7958a96c73d141558f3696af408485e82ab21c92d2e7468b5716960e845b14eb78862508cbda84549d6b5c7456f4eaba14e406415590b49ccf369473382ad1bf53aa683c90b5054a429a753cf8d216a0abc8534ea5a2ee5a749384e99a036430c1228f369d2f0bcc1a54e9580fa0a5c14a81610bda5d325abc399074e2d5a749c8f514f93a361d283ab073e32b2744c73b0dd53a1e7cd82a321013a162c3826e921b152c486463592b218d41914215a882085415482a3201938be14d94ad1c5d3a0e8538f8d05524062740c8b920363e3c15690c49c5f38bca148da49cff4d1c214934c9cf714fc79349ed86c20d644f64e798ce60d1a73ac1b90b7e0b8a739c5ab0a69399672682649cc301f414b4e5daa965404a404bbf950e12b45df4e598d7a1ae445e4e57924a4892728c06326ad2ede5db86a917d925fe2aa897f193d393ea2292c71a4539362aa89549c8f0b641324e438e2e1c2434e4e418d721af47374de58aa65e4238ec71d1bc938de38d81bb094120be2d5882e9c575dcc34c4e2992ce1752713c09b2475389694887c88a6314c42ea4e1f8816469a37ac7050de9387696583fa9c2353440d58e109c3357742374e1786d209ba708d5f70a522552707d42f268d383629d97469c130dac46e869a85bf0ef416f91c300822092702c041045d380646e95ea9bff19ac1b5965a9bfb0d445d84825904a08ba6fbd5d1045d37d60f0837b0676070a6f4d033205e10c48184a4b8966292a6f2c6b90a6937868c586710a6937662b78dd795b6336c2568cde949712a45254dd387d615822b7c56f096612a46734d939902364c67749099212137c2708a489ba3074c4e34dcd8c9e203a6e5ca330892290a6e4c6811f6d371621393469b8750ecab64dbf99c22be41a88c949b7734b469a84ef16f136de5c584eb170936d652384b71485293e7fa9139090644ca339c6730cde14d249eca4f127936c635d8daf82ce13626d6c68d0d261c4a6d5d44705bd36861648131077a167c16c8d089b3701f46f64d9992b614d26c9c35915bd363e1d58ae49b1b005c9178cea9b1317c493695b5052d360e4c89620819f01ec0674ca996be0e7c6544d6b9ad61a1c342916698a7314c1a88ab89aff556c08e4d7b9c2e21ca6b9d7730d3535be1e583cd03564e8a6b5d1210d02447250fca1f074228c24bdc68312f5) (q (ReplayFast.packedGroup 6 0x581c814473d8e7a53fa32cc0eb170a0b1c18a831323ea0d9c07582c305360fd41fc8017008e1f4c948929f2332552c958928f0cb243dc86190e321ea433c7cd90d90a7a1b2c49c465987ea011c3e980eb058e0b0c0d088d72b7e15a432c47d3ac1a51dc929465987ea005c0d09291253e4b8ca8f91992bfe552c01c931725625a1432c87070e1e490450a828525a234dc85e8f951fd205bc3e94b8581d6081c542ce812bad29d687b8fed218643d47cd93cb21d127ae38b87110c7a45ca3e9c7d317091f2e5cb89eb089e2e6239ecd3f2ad9187e2ff8fe921ce122482945978a56162a1ffca85073a2a5214fcba920a231fc1aa8ada82d32ef45ef83a9164503ae075829f02d25f1414d83f507f2585c34f9263084a195432885cb083a15bc06880632b0258341ff84d900c25d042cb81ed056e0c64187810b0f95165e2cb850f1bb20d6c53a90ef048640922cbcf8d2166406430f90aa8adf005c0348c030a6905a60758375053e0a6c0b480d100c6165c34a86550ca20c541858317002e0af4b8a960d033a4ac4212841d15fe2dc42b7873d12560a0c7a7801e92573a4c259969a8e7b42ec861901b1f1e187e037861e8b2f03ac1b58169053e165c15b82e125b60c4c0f6837503420fd41fc95eb2c1a06744228061084a143c57f883516b62dd45a18b77167636545b247238e72380a2cbc3f902d203ac1ba834d053e0a6c33c85ad03420134af583f52b02583442280610b2e0c242128017057a3ca42cf96572ee638ac82487230e0a0e4c80a966b0a1e4fe4104873d0ade0f2440488891bae308cb3384a5096624ac5744dd7a18e1214860473dacae56ac6eb83c9100e1edc124873d2cce11dc4978edd095a439c3668d208e7b431c85f86210e7924beb3388e708ed1cf6863892f1f1d165e1fa80eb02d2583403095eb108a56041ba834d0b5a0684ace9657084a2bfc41a95ab16b62d9490790fa82d30fe414f85d3002e0a7c07581a102d214ac333873d237a0fd4642980722e6175c94f9291002e0dd41a686790b5a0684af58425062e57fcb898aff08e648ec82f96570a1e15bc7ec97210b2e5c34434505fb01e3f4a7eccfd908fa417a91dcb2316ee483cb905227969e2dec1ce8b5a82d34a7c948801701d61cf42cf88dd2bd6109429a97731c565d3472e8705053205a417d90068e7b03ac14f873d2a3e0c54189803f00760184212971315fe20d45b8cb7516e212b45394835906a602c24490f2a41f2dd44738a72a0a74174864909d102e437a482c44f12091cf615e829e8b2f152c11c890d29d600a47b4429f87f2005c075829f0caa1ce42e38e2a853f06844f0829e8a633f6483394dd20a50a7e075829f2c1a081c1fa8061042a22fa14fc1a12e7e14c40759291253e165c642829f0b3e1f2446e880f2e99165e0d089e103425cfc075836b252e0a7e1fa8207083a01a4907900d0076018445f829f0a1d03ae2cb80eb040e1cf40d093c1237a07b42e583f5083a489a075c5970e7a077c92d923b24a61c1400b958101d602f4a92839305f251a291dc5970e7a496c0ef80eb017a1f2491d429fae4608e414f904ea4df005c75d4cb1889e1134658524fa85a42cc34090b6979f55241924b83836622a239ec73d040e547c01d929f2522005c5b5c0472a964ac4b8a49f3a5a21c1c75d486996d627942258b828a1727cc5e789f310d2142a6e3c6572972371a39ec73d25224a7c00b83f500d200ec9279791008d493eb8a954b008d49368b98444a48349b4171473d8b2e4a4492080170f9237b4926873d190a57f4ad382fb24d949360d089e0a4933e6c81382a92185490615e923b842a575a91cc35f17dd488e06493f09d2f0bcc1c9870f1d2d165e1fc91f50b2e0fd4846841d244607b445d82070b96489eb068063008e1f2ca409684a447484c8efd60d23be011a170d48f007a523406082e0a43b089429a4597a3ea4a441fa8069007a487445d8207244622cc8549055215a41e42cb841d2155488e00b85cb20e54876034803d23ea484e4cf88d6a0e719cc839521186ba2852907d0cf20c6438c840859721b1482ea91855f029d47e6b218deca3eb0dec846c3f51d99185600b873f0c293b960d3964e8d1b30b4503844b183d06861fc94af211a45d410383f72522005c1fa8ee5117e011c717873f03421a8434c852b0d1947a60d4818c920f534448342ff83e20bfa4bcc01312f1251e122894691e70da447951e7802e5bda708c2d71c21360e1fb8d82901b02f440651d7a9065032585c6751615475600b947aa3a7005c905506ba0d638fa834c6b920d108d611a8e3ea38b0ad430e51bd856e27828d9c73d2fcd23ae00b88eaa35f113497e51a980ca465e00b801ea327005c29a518b86b65dd2236c1c708d9047e1d3811e9e9f0584bbb4d7d8bba3d3a0ccc39d033125a61d297dc80f701ec4b4493b855a35f22ccc5991275461eb0e9364a2ef005cb6851758ba242328b7d2b50ac144ce1b08a2ea2032cd460d491d923a5c42865c1a92759424603c950d003e0c0e0b08302a01b407480f90032042165c8064b3f802e2cfa846c3f90c2d401e238863c9d0718c474143f787ee4d841fc90068497201c3db824aa0ef0d1cb0e91969d6b3ad483b4e799cf207bc1a147cb803e51a43e5508997ba2ef41af8a8aa10f0d741ad8aee9d6b3ad41ad836119dd) (ReplayFast.packedGroup 6 0x19e41038075067700b46ea8e63121a37ea03ac20707ea149c01c80eb01c2038c03183f700ea19e404e84291752465c08089112baa268c45f833b0cb216cc2d8902720c6433c87490a103ca24c42a686290f3d00fe2ff90f0807717fc7f740398072149cbe2803906ea149a01cc07501d601a401d85270b4a5fcc01f8061007245d421482968b4b00e4075929f2a5a169234cc71b0e1a1a622d2c03922ea03ac034803f069a149c01d8061053601d433c804d0156107c214842715261fd43df8315238a0c1cb7883910cb220d45b8892f217a3fa40b985a48fa717c470047bf97520cec8138fed21b2430c4c690ee8c2b42f4873909d20fa233c872433b8a1e32a432c4039840e149c94880eb015a00e40c3806900ea00fc01d80610cf210a430a8ba9117e143c32c8b570fa65c7c1559026807303ac034803b00724a44056891900ea555401f852700c2081c21496c5117d0b861b597f280eb149c075803d00d2038ca2880eb007a01a4054807484933334a9140758a4e03ac01e806901c2038c1fb948f00ea585c93188250e720924a4682e10f7e278448895d5052f24e453a86588493149c01e807501d601a407080e303de257c4d3407581d600f4034852700ea038407183f7291e08240f78085009a34441b5948d05c24a5c824891704e201e4294973f003e57fc14b891102c252ecb2b834d1bb2143c45f86592d76201c40287b70f8e0934124833b0556215a19dd0eb1fde0acc23e8c8280eb0384071803d291e1ecca918075067604ccb0b87be80eb548c0f780750386007c0b081072d59149e29380eb12c20384071806307ea005c1db809d008e007c48889aa8a4f03ac4b083f523ea149c05483f7040e267c76688b3216642b48549055173210a485a4b998bfe38d45f1886f091a3312293c0eb12c202a40f791f51bb603ac4b080e101c6018c103908d11660b8494b90b3203201e429485430a76007c2148297083e244408090b506fa42ac8578527212927ce766837a92c32e641db80eb00d200ec94f9291002e0fd44f99015083e10a421392a123be0ad4023941112c1477e75d80470e1e1c5c33685ab2d09258600b82bf008e1284aa596850e0e1c5c9dc8657050a258280acb9923be27ce0759291002e0fd44f980ac973347d480a917501d610a45cc501580d200f410392129a2f29846a9844b1a2d245e07080e3077a245c80a41058e32269a080c101020932a63e9972096672ccc6549700a4730d54650521d9ba648ba6edc3bb1bb5483e47585618bd215828efc0ab01d531862568c60a1f71c6c386869aa0bf259c36d85d48cb31964ad5505397be12cc54a4e498a76392280ac2e12b4516966ec8edd2b56290c67e87352b9916862d085a50f32377a803cb7713be113c5ba4fd988d24fca7e5cbd917b6113c4fa41f7888207dc21f4f4fb01a14eca544825926e20924bec9d312fa272251ac4ad14693ca6220843f287606ac0dc966e9dcf169c2d18dac9467113c5194e2ba49e2852701d3151dcd37ce39c8d729bdf1ce43764a4da78629326cad1511f9605bc7fd4d3d86b60d3c5664c03abca011a40cc81924112ee6bb6943a970b26444b1491b9772321a238c28124390686335918681d711c460197c508e20fd41fc8c030d3e195493180eb0342246cac0960d00c2005c5c28207061e10f40ce8d97127236525c2ce81058e22fa48dc47107ea0fe4601869f01d6068400b929f00d22e1401d803d2a665fcc69e83191235365685a90ad21663d3c853491b923624e649c829e923742d485690b3215e3f8423e891a9a7b01a401e83f507f2005c5c2899f0a1d300e60183f507f211c446b908d008e34f44cf81ed079a20e438392912bfd34f601e91df00d12f1669e8a9124722f1269ecdf31bdd300e23880eb03422e661fc908d11665aa2574c8dd1c852b162cb865694eb42d4856899b8bfe42ca49ccdd90a1e5af41ad834f094a2b1239ec6cb214d196632c9719161919662548d3c8c3f50eca7f447187f203ac32c8b991312300c18983f5062a5bc467595eb2caa0dd40d08939170a11c40ce9581108a0e4c30f85312cce308c25984a508922ba2298d0c709123f8a238c0eb18060c5418989391b2a19645cc96550cf20a6c4c483f5170a5bc467595eb05860dd40d09291253e547c971974d0072111439e842d08e2187c2988fed091243da30fcfe90adf12248734531a53e19e42ff8e030a62308c2c68d3f0ade5dcc80344718626262414d84f908e229d44cd858d0c3e14c24cdc2c3133605748084d95a1f212247f7493981d6196433c8b99053626246018315062636541fa96f119d657acb2a837503422e147158939033a560442283931e513d3e2ff8c229e5356ac497c92f22f524e632c867917320a6c075898918060c541898d951c5659541fa8b852bd60684948929f2a3e4b8cba68039088a24e2715d0bd1f2a438c7f490e7213a05bc715493985861cf433c829b1b2a380c48d8f9b1fda43dc850816f137214f449c4e2b8a6e38aa6cacf9d218a3fbc0b78d949c5726e449c4e03a18642ec8bd85930a61365687a8f9d21f23fbc85189b90a7224e2601c0eb058e2e62298c5370b7221fc43d886d10e214c42a5856a975343d47f79029121a41925ccc65901d6005c1fa82071d0222fc5c2c66900c257fcb06929092732264a4947d38bfe))) (q (ReplayFast.packedGroup 6 0x350e8448d4315b60d846714d3d9a7a0d6c8994d3d938e0d744ea4d198bda488a688c01927e13426b22831e8b63599c47a84b70b6123d647a8e9315ca0e6c56b45b1ad1e16c25c6d1290d0244b2568cad11719321e29f89009237321c69e891a967f3444932499583e23422332c70f0cca2cfa4bfc3ed0095047e4ca811f1aa225fa54fcaa5153e2a9a4cac207132a047c45f4cdb81964ce253fd0211e7a09048564995932a15f408f83f311c202944bf4995823e575a4bfcb971dc229fa49cc5ff0ae51e0649285348b3757b496540cd8bee03341724577937a27ec1af89f0823f081c08f85770e16235a08fc207023d0b7e93390ac823f1e042cd8577023e0b7c02347cf8aaa4c0216fc5550aba18bc104802d1b920b7c4ca86a28f0315dc05288d68b3715dc08f859b0f02235c023906b19b615e42ae8dc91d020b7e2f680170c220b7c6cc47818b3615dc08f83f7010a235c0238cdb0af237243c082d7120e0c923c0c5ed008e235c1fb91c325e202bc0d580412b1208bc75a95bd2bda0d741ad90870e6e2754955844b26b1166e2bb811f002e38fc2bc88d7008e5b642ae8dc90bda166c75585350c22256a2cdcdc91c7e3aac16fc5ed0c22166c2cf89670cea0b7a2bbc11f0aee1e04a9386690cd622b449c47818b06047a2bbc207023e15dca9386690e16143a2bbc11f002e1e0471f873f0d1615dc4b387212fd91e0608f85830d3d191e1d3839915ad047e3e787810c8e047c1038cda916319cc1a24781a55a191c08f820719b61e0432888b1002e081c08f906b0aaa14d439096c48f03081c323811f19b63464103831d064a03f400b88b1023e41ac2aa91ed2d8a01e43c08183030e25fa582d23f160934664588d13840e3a02688c14b028e3c22684c72111b9336e76a8e7e97d358a494048b18852005c08f906b040e2fa46ef88b097d3081c00b8bb70afa390c684859f04292f3600b88bc976f1a2c34886551c51258e2da8b16924722f4390c5a30b4e1c82470d4111a21191e10386471245092612483fa8c8f081c47082070c8e3aaa326cceb0e1e5a9a323c647002e1932323c9e10c8d248e385811e923f3e1c95148b1a7ba165c9f288b10db61b846f080469163162c2a889631161238666d811e916310a402396f523064ac23e7cd51023d1e06b218123002a0684117464dad4e19942e388bc8c8f10a4bf54607884a37ba301c64d0a36191a14fcd6500090526bb392311d8d047e46b811f0292570c301869f0c7e195428790530cd216d43508741053e2a2c54384eb078e0e9c3e7429f8caa414c259814b028e0a7c3038bbc8c07570c3018d192d4d180e3c0860311c24052301c7810ac6052408f81d30966052c287905311de16d45e58e391ec6180cb9a85d509ba1384277859d17ae4cd459147818ac6052408f89f70f022a542da918d09d62a2a3c0c44f02963cf20a4c11f151e052c0a381490d3e19542878bed0cd21a843a08f271786181e8f183a706223c2a0a4c563023e2a3c0a58149124642344fb850f0cd25a9c5f6860711f65d92303cbe90a162f3492887810c0d1b662da87271161047e48f869f2c2e18fc32a850f2b8619a43508741023e414c6898a8709662ef208fd5c30a1e2a3c5ec8bed178616d40e896bb074e20147398885176e047c36c84dd09e25d9459297f50a1527de87489f6923f433c48f95c3089e42b248fd0cf21d2405447084b3123d43a64de84b313e9433e86780d117d2248c1f9850f0cd20184b5395ff036206e45f695390b6a142c898841d0852278404150cf93ee4236491901587e6143c33480612bfe06a44064ecf883e10fa6e4cdc1250136766e48fb89aa3081c3854cdb99b6162a6a0c1a9256133163338cc49a3319a42874d17a2e604b237ec6fd2ac1344e90a8805110a0e9c08f8511285534463d995c500c133a62da970d0dfa3a8a2aed1dd0f66126c24e855d2b89336e2aa96d88c0f16d43034ccd9b8208a4a91822b02725e42662c66511d532fe06095f6996745cc21f4ca987220e4c144920492572c74611892b0ad216c2652cb7519be0e6c65c4c83ad760f24b0a8d5097034b1c2758b8097c739641c845b18b6232ac1d18cf6975359c4902838e8a4f1954b788cea895b3cb42568526973349dc2214add8a5e175251eca3d244e33941d18ca4931f24bcb478a3d094e12d44c7492b963a308c2b4968e9233599c6118919089228f43df892a947b489c1d4839b197d28ce52e839d1441269e2a58d9c9347345c4d18a5d089a344a4d1c449089e28f23cfd0130f3e38b24cfc0292dd526366a084a91621258665c93411a45257e33489910e725d64389492f925e257c25384af15b5257e57184a919c524be6748add096a336a48cc91908925cb248cccd109662b6248bcb3102a2302a472c65911ce239242bc57d1a112096340890c8f7f0ea4659479f889228ca34ccc83186630541d48b2c8c5334bc91f8d208b6712b468c45b1ad1e2d822d2c2f72d05149e69084e11a310a5e0d891e8820b25f422793fa81d73b3c83240e39302011a03ac49d008d00e61fc803880c70edc1dd837b1bb500e601c852700c603ac071945080c7149c01c806301d60fd403a869f084e498c1fb86510852107c04e81a1052e19a4aed806080eb03ac01c80e101c6018c2938075062e005c34c810480eb00e407580a90a4e) (q (ReplayFast.packedGroup 6 0x20941bd8673084a18ccb8985d3085210742d68169056e0c1c76892ad15fe263c1139053164d089e8348ba9044e14d2829c92b147a43bc7f6848b21ed40467f490e721c23fd42458b7a931f110ca91922682d30dec00b95e72de60c8c17b82f520222bfc0b483f32822263c593d0c71fc64304245905282d300e40b496e116522c745938641218d40464468ff7a2e6469a7fad0e70d9a4382412c2051fea109421486332e262bfc41282631fee3dda412c8251fef20d4803405b9f3243bc8128f4100b643327fac25704b20fec128855f002e5c542e984290c660af43a28635841200b491f86349eef3fa48738f3d204241742a0814512013dae0a28ef8904b3fa4873902121c6209482e4a5194a2009c0158f7694a33f540148f6a946b49e47fb499f9e82035c7cc4919a35a3e6a472d011057918ce2e585d3083a10a43198313084a005c4cf83f31232488445e8017230601840af8cc3230211048c18039061256d47fa850b0f3e363c48490c08f3f1e7c5288a3500aa23948f44a35946a25f2910c4250612460c9104919933e0fcc31980390ba610742148313084a005c091966b2f665acc07c80fb057a4884946836b1e525e247fa891925cd48862c592ad18f5057ea9d815f24413fd696684c6946b28d45a0499f884a10a43198313083a172c7fa9181057a4a7c33c803907f657ac8d3923b2dc2142c8718f9520ba267c810529f884a18cc1898429083a172c7fa8039002e59b41bd83090ce6460c1a583fb2477548c024923a9feb00e400b81232cd65acc07c8ff52ee659ac959824917793fd601c801706f619cc124834a94a33d1c7a0847f1e7d24264848a508c670ddc1848ff504b2109400b858107e6107421485d32e2a18cc973929f024603eca4087e5131d4b9e6eb8637a172415c85f8817212d18ceb3586330c6e460c25093352a754a7e8c180749feb0ddc2128017253e0fd403284290ba6172c9708ff5230606b43a28e03008d4b86b35964325b726ac02344c79e7a408486490e1213a43547ca90df004a00d426352cda1ce438423f90dea5933d1c876d74f21cd437685290ed210a468486e529f87f60c4c1348425002e4a7c2af8049083a10a4b8a8443057a4b2c91d866d25654afe1318038a57b0c0ca9252b986ee00e295ac88d088939de2cf92af1cee0c126a4d1a904fe3522959d6432cd62d5270fc01f111a387a513ca2714594abe14192a185f246a2934d26924bd3786adf8de12b79019e0338038a53f2f54b4051d3a3a64d546a44d1f9a3e0dcc1b395c6a52f40ac83382371e8d4a562589293896a47a2948d4ff1e51289e5138a2aa51b39641c94ed1856e2b94768527982e605d47b54ef58db61b8472b4de1899a5c0a14fc29f00b936ee77a8f6e9a930de416e4a5194a2290a26fc4df1aaa13946a44db795fe401a528ca5d09ca29425b6cdbb1b6e13b42788d5486db0db45b643c387863782938c3091a7d40460c99279202148ee15c82d9247549963408644a4a709a41b894d2a47748ec0ca523f85b22f520c2c1852f6548ee09093f0a463027c00f4bd597aa548a913c441087e032cb765221a51654ec29588a8a43f06cc0d5818c977b5b8428749f597be2f645ed89f5177a5e64591521da042438c1228f3ca4270de48e151f5a04a43bc1228f40944f11242278a26888f548c11485590082111a8f6c44d19a547a64be8aeb089a2c32296c38f036214b28efcb1709de29ea446c0c71119463ea4a8602a31b1c24bfc51778d02180a8bac707231d277622489dc98f751841bd41c39ece127a0c4c06d1b0d06160c4818503852d265a48ca1074631ea899c083233144c62a094bd040543a65718b17075229ea867c6812dd54236492858aa117005c91786eca0a72ddc5ad89df0f862d921e1c711243905a618482e7069a0dec82982f3177a2f7c0b48b2317ba2ed4a1883c292a719cc4a9508999fa31942038d209edf3dbc5ec50158e0e4052843c56924412e1e2728b8714a2342c3e18d469987057c26a4b87873a13946614b7f970e13945bf5053abce5bcc51e96dca02b1c3c38b8de0939b401c4e6500fa07a53e480747b58f6a5a1a5b4c86913c611345b44f678e1e1c5c38d8de0819b50ec3d980cc9a4303343d991aa9307260ca5a49cd96f22ddc5a18b3b13be487c591445b9a42116c69744a5889e129425989cc9db32dd40458a4289b71aec26d434f869e3b625d9c4f116490d76136811e869f2ecc1ae834f169135c66b88f6719e20eac5ae4f67874e0e945c348cb83ae232a7b1c5950b26422a6a7d36f28a614d226fc4eb09be353a785d4b50d7e5912770d22f0dd53b5639d91770c31363e7c790bd01ae3cda69ec265023d14b675c838f036614b2537c593265127f669e89fd14dd34f61d28d8e98ef0d6463b45779a7a15da64bcc9706a2338a63fc35906be31fa762c54b128d3a4eae9913d0d9a44da21dc72b0875199e3338aa493fb0e9c53e49ef93fa27c41ce89ee8ccf305c1a88c008ccb199c3324e7fa18e4314739c6c92181376e1db8dda968328cc5154b1b9f1a41e415190a686030c045a08a6f06b22d82572c1b91ecd2b3e5938359163528c65018a0d06be26fa50fca1f074e28c41cc8a248c8f075c0e689ba8743191c57283a1159d37260d881b30095366618294b52b59359600b922f2565354629f8ec50405) (ReplayFast.packedGroup 6 0x17cc0ca8aff10d23fa47ca827720fa4354013806d24d2025a041c1930632081415d830f056e172c31a85d1002e195c76494b90b1641a420e84250ce606540418aff0ea60d3c49590b28107005c1e58b530072069c0d481ab0456042c041801f00960fb402346358ba2064c21489f506ee52e432b862b06e60c5415e83170e8a18d4a1e849b008d18d612b86351c9d27d60c985d1062a10a415e859f062e1094b89841d002e424434a92b906ea23741fd85f30abe5b844fa5091862a52e432b85970072092493c4edb84ae2f54727c25907f537f602d90e09983090c80d4ad3998212a456944db9d9252e426d41938ba2064a4eec38f1d7248121f8c3f1270d17164cf90e0832717140c9479fa1ba431a2e2c5d10b8a0ccc0b445c58ba6005c2e284250f3e0c9418f976f254e065434f841d07e60bf44ee479f884a005c717869f1c865f442be879f056e4a9c1868dfd0f9e10741fc83f31db6172cb8a97732d411e7e214831d084a1a7c2be8e43002e171471797c5057a167c8e7961305f610741fc83f3087e1004b7a91830a1e29fc471879f1bad37f6335962920ee006490940cf85ae033a2e2c5c50b065dcc6fe4b2591ea01544ed4a658c6614447274a35828a25124fac50b13ea28d459284b314c93f66b5e97169ee3218429d94fa9db7460c8c0804b1499399e3b2800d00b938c68c18de096db487c5b64d9f8a76367c2b84e2f8b121a7a6b9cae715f211344e54a4d832a46040908a4c991711346454c5da786042a2e4c5c90dca35ca5d4c77917512e060f88b80936331744d849278d96249a420c47d10812146274885083430dac0d04a25802e4902479c01711e5233e15288ce8197032c9e946718ce22892708c72b2efd382609a8fd89b6f38bc7334d898366384269bc0672ca1347e2d1923a9a130da401c4d0583e647ba32ec7290cb9327e0ed8c9e99af07b46824cbd83e24242427c3d5109d30ee0f894488397072c8c5482f8e2e20ba5d4c66b1c112e066c4964c936f11f44db4b7f99ae2dca493c53d124d21460e8885096d7005c69b4aeb8e723b6a472d7072e0918ce7188b8116fd176e17d8ca88bb317642ed87a2803b10a45758193002e109420e820716d218cc00e95d714da085402389e1236645d422192b302b720d4471401da30207748d3815b003918ce0c98aeb0072047c1a685ad252a0dea0c9c42915d600e421285d3002e064c15b841d0c662394b7a836716d6235c02396e10b16153c2a88ba9256627725b5d2ad269d23963198193056e05a4b7a463383260adc5758039084a172c00b91810c6649cc96881dd0e1223941718d1f255a0fea319c16922ae235a0c9c5cb0ba62bac01c8017057a10740c9863306260c34091867301f60e3c5b583cd0e0e4acc0234b6b91660b7c4ed90a68c67064c21285d30c65064e20e8425002e5c4c8c0918316da04845b5401dabae0a7400e88e3142a1444949415ba752064c0ad8dec9637311461d84e916610bf6659844105fa2232575c42525ce2bac1b98d09008d2bae6db85ad008e2c6c1a6825f04ba5d745754b1ba5ce10946db8cbd0852575c0238b690b5a005c7b8830d2566478c8ba92e9237a2c6a7b8d5bd002e0c7c41a8aff1ee229cc5bc835f15d518ce41a8aff200e18ca684d79f07960f3456e85d52e6a069c0d487070b3a127c26c92a31a114b9e1028db69ee3387c1f281350212127265ed7bb1b6e10941028b690b5a10a420e9181032a469c189830d008e575cade91e315d63c6497390e1217a439c8de8399090a1a14a0e8cbc9b6f10942d684291ee25bd41a6837302d236dc091966b01f2011c24e83e515d536deaeb8a6d106a36da7b8c41d085210942d691812f764bb45b491a72bae29b491f8f7115d54bb6bdd8429084a460c00b85d30b9605a43a2831d008e5a1431d81c2a52b011cb958aea9c5b0f2c0d48de1893e011a575caeb1b97285494a88e295d756fc6f085dd25da234c57784b115d5238e71688e31b9546ce9c591b313c1387e7a88e1ea5db2b9c67e84b71a014bae98e86b3280237b2974c3011e32381c50b808b1f294b9e78c8a0b1c0d3dc63428a1498fb445c218911498bb0d7c63e4c5398a631727a8c3e925692d4e1e6962d07952d4685e8f9502ea4382505d2e7217928165058a051412113461049d993b22d4c2278b50853b0a747b88f50959f2b3c53252e79f2a0a8c83e5133836206e489946738ce62b925a7c399169d2da68c6962093bb2bfc319886990d22da4227886913ba2da2471c44f11c526ce01489b2a59f5cfc56e91e69e33364c50b844f1149365678c850a946b28d46ca4ae595ca0d1a5d5cbeb17560d64547529f8b3e589c9c55279adc2235a91fd02b218e0aa47cf464783a6191a618cc31185948ee16d95f6a44f4c1c159429d853a3d42910c52b0cde58a21bcc37924da470a13bc2772179468685790a720f242ac8d090949ecf1c1c7b351ada59e180a8d5c0390e15455e38592ad0149414e06b89daa02319ccaac4ed18442099a512c3eb0935276eb4689db144a0e6c4f445f387ce17cc21f4ba987ce10fa5b6c15b010520968a8882516d92c9e83f882321ad18ce80890bc82d3109431997130ba605a495c8835084a10a457f89df200e40446c74825a2a61a048ab47539f1e3f8c85d90c10ea642fa223c7b32356111a0b4c5cb002e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5d6c67551d7a3ae02acbd083192425475e2e991d381560b1a06dc1d501b546f610288b2a357099c01c5069991e1ba282fc02929924882826c029004a3be281cc233235532a610a8aff14cd2596250849d0e0e1c3c26c8964965b40e4343868520991e06137811e8b831cec36d85c10c1e30d43c0457b9c3e28120c2c017030a36ac384871124da2cb432984250dd9061600b83bd040e474c2bd87090e2249b45968d1f0ca60bec376928920be32a40d88185063d15ee8e9820723ae41a48e9859f23ae058494491bd002a005c654857b0de94c0610d821d0bb614d2596c5ed2c41299e5968a66a5fb030494a4ba99c822ea26bfc62301e635fa976c35b079133167178b318072047a309c69b198a184a596cb3109662cb2974d33307294b9e717811ea5b7101c35dd3fd0be61aea95ed34725254a5601c80eca52700e4074527991f61112934c3b7077622ca920c5990ba94606721854ea0db02a48c04f6f8e7223a42e3906c83c307847b746eb8e761f34375523b84ae00e2910c02903fd241e16b8906a40b0094a7142b7856e081c82fd22104ba097c1898315060e417c902522184a2097c2cf82b7239a5e3c0d986f52b29484e27e8194a40b0c541bb801ca3df10945b4429f80460a7a73bce771e8547b68508f33048a405a6e9c1b31ba546ce7b98ef9048a3e6a73bc1451fd9304e6098449183120961bb88249b17109473b4825aa0e070c41280e927b2594412c83130612362c6ac96c52bad362e06093f91b164dc20e1d34708524d1c1b993d9013a02a441283090626005c13491b32d8a356410d801f01fe070a5accb3316b25a8a0e1c0a927b25b146ac80172c4a029c1fb8d630e8a011cadf81c3286e2ebc2d851b38152575a8c5c2950522169cad24b018b4e0a5219ec713067a2c02412c8250b124d1c412825f064616049ec809d002e107c21383f31152591496d51818186502c86e4e9b802e3a6cb7888e919b9328eaeb8ca3117d115e2b988750eca20cc02f84b308ad44066ac815d2949437603c9378904b03a44128d63885233de21386f0904b20945b0c0a71ac52096074837706e659444128b35966a1a62412c37708520fdcadf842722f6209259ad0dd13fa12d459a8cf707562d8286ecbfd096a440282fd05f064541a600c82f91bd9328e3348e9a96b31124595cb2b19462d341cc8b5899470e7c1d28ca2a0bf03a421480e9040a0c1c9ec906930260dcc12880d1084e029c378905f212320d451e5069840a094406093f926e21c44aca505fa17a415c79b90c721863f8c8bd802311a12a7e1fb8a9e9ea31b3455190f8983b43c436590f2980b301460e4ee98a7a14dc87b451d8a4a14742de4eb1884e20d2614c53f264e359a349c6931dce30a26cdce811b3608522fcc57d0bf21e622e4c6e70b912e665cc80cc9ccb3ac48f14b379cca09ba472cee911c913b67a884ed09d62cda7fec5370bfe35ec71a4c07980e337a7e6c1ef0092007a7a8cc4509e22cc2774c4ed069d3b8ea909172980f33442248ce09657304c595839b180d3b5e35995dc9cef005c9178dee89473d9c2514b87970e3d1258dd1c71635393e38693e689c7138c7744e31a53e2782716d44d216937de387870520bd2cd659a83a7074a2e2a597c5412405190e29c8642963741a429a46438d02190a4f7cb2f1635133626689ee99ab133466a81cf1455374e0dc810b1119233e86090f321e2427c467907e9ba3439485e907d054a18526ddc285057d3526b92973099ab13344f78ade98172cc462283a31815317601b8623109d30c67e68ffd02de45525d9cb2516392e1e7978f371e8e233c79945e98bd2374a572d74300392b6694f821495830864a054a2787ca32ca503ca2719aa113c8f649f58f8e0aca4f7c1d71ba126ce1d393888ea7005c00f8c5d01591c666188aa08ce713f46f74635940e283425a89be85b700547a8427795822b62115d0e32042090c85641e19b762ecc5f640838ba6020a0ccc66b15c9064e00c83030531020e31a80830326005c115819904ee5c54318831b0c5a18ac2e588dd0ba219cc21482bd077a1d1438983bd05b20b6c1328d490e3204840f046738c6a020c0c980170456066413b97150c5618bc2e588dd1c5909de2c0821d04cd066613b822b0106172c31a85d10326005c0cc9715084a10a400b862f0c620c6c316862b11ba1d1471896432f663b8ca928ef10606537c8d4964b2fed066613b822b0466020c2e586350ba2064c14d85ad002e14ac76485812ee65dac13380650abe088420e8425085217cc15e926304e239dc9038daf07260c6caf2952500d6590c0b58dd90cb219cc47184a513462b4c5c381988ce73e544d9902084ef08ac04186350326104c93983cb0cae3b040d3831b0fca590c21495248457064c31a808304561d4c21482bd04fe09f42e8841d0886172c00b827700721c2c339971511ba18ac318907711660b7c4f790a68ce700e42a18ec90cf219ca3a9c3330cae3b24760831b24e60f2c6b797b3035237da115c017032617442e58277010618d420e8429045619e446e85430be600e4339c70b0a16408487189471e7908ae32b8ec91d8218b4910831b045619cc01c88b3203241548598f3505be3b5a339d2732c864af40914277958a194445e40838b9617440c9829b002e0adc18782bb0632020c46e841d084a) (q (ReplayFast.packedGroup 6 0x455a2edc0170bb520c641892b286db0db41374bb3a4a609ba5d8c1db1c4d262e009898a975b38dc70145338a6639721bcc01706f12eae00b928c974f14e49324ba5802e2f8a5cfc9fd17f911c60f8847089931a9c27084c88f6b1ed4abc4b87880e04b25a9c36b1b812d261fb82c705720af2308c3770c212c963358970921716141bb890a94af0ff499a455b810a4d7215cc0670572027407442b9857234dc4f08a571d36156c412859f197e1f246f6925b2606069c0764a579a6e52b44f0859f03e2295c69b94ad0572156c41289e10b16165c2a88553170a10749758c028ab734dc08f8e0f0b3e34dc08f8cbf01da069c4f097ef043a473c3f293e1268d10ae21592bc8573019c59286e10db60ae42cf81f10ba6156a592cd3713c1156ea56892512250ae615c89e103e2156c074942f27c24f64b15926c8ab70ae44f086e10db652b461a8713239e156c1fd42b9857203a252bc57d14ad2b3e1198038959b3d0c06b90e289db299c2768c3309de30b2564d0a71982430a563cc1f0b6a340a55cc02500563c3a556d40b0abe50ea551c8e3134613ac27289091a1611346a34a9ba4c6585c2d54a91919a594c0414a7b8bfe10c48f983dd10f520b6037802101ae06f4adb4813a6c64a1498844ab848e1a1c0a5928687bb15244098871105a0f742b584ab08a1141e1228035004a48140ff85070f4a12bcbd34a6b829609049024a1d8f32047a507c53b0bfe470449d49fb81ae480a4f6c03529c252824eec54b1ee1234606b88d092d70654654418f836606ac0c748afa8ea22ba1f0c19514cd06f64088749006a10c40de83e0923706e41a38e0491d745bc47542278796532c1e6418b844e062c056d6430159062e0c1822703760c4c0c3891b03160c640908017083e38bc050804712cb007c021919927ae259248dc96b023d22c673f8f5118391e7e50f8a0e8ccb331c1ac8c788a5b281c4d183a714090e861d08a9a844f081411343efa182427c1bf907e86af109c860422787de005c15a8313061a0d5c11380ab0a5a00e48538f3511622eca1f7c017056a0c4c1868357044e02ac296803906320fbc15d879f0cca22c447a8b1d164a0d6c7998f2f06fe32b2458c2bb06320c4c1868357260e028c83b4665815600e404294c702465ecc20a81a1255a19923cfc313061a0d5c055879f0cd6590c83b479f8d82005c15a8313061a0d5c11380ab0a5a00e41f78bc50e3e1e7c58e892b164a3d0a3cfc01707de0c4c18683570e3e0aeca1b471fa55a377c4584227a38e089c414452d974e0f2c29481a91cf10d5e186831300720c641f782b505760214296927306665e7c77b8b530e3e1e7c48d89dd06c20d5c5358ac913862b1c4f68aac93bb277455c89d5162629ec58789ed89de3baa4eec355143a2d24969491b959e2eac27789dd12362fbc4fd8eeb174927765408a911dd626f248dc35913da2e7c7758bac8f3f1e7c54a8bb106b22fc23cfc79f24722c5a3cfc36106ae2b3238fd0a7216e42d447886cb15ae332425b8cce8a5b02ac186831306320fbc15a82bb19ee00e4296891b214e3cd409180fb20622eca296c039002e021438f89dd16360e4400a852d191e22cc96c86648e3f0a6c00b871f084258cc8d088b30d3e4604be885ab2ee618f445e471f85362a8cb35841f0f3e1c7c3658e72954700e45c388cf15462ecc8624ba7879a2d4c18687072c51185647186148e3f43ac23f8715884e43c2332cf37214e430c86382470d062fbc5e389fb22f61cd49ad87b9174a4bc45e843ef86260ad415d831907de107c39f86650d390fbe15d8017014628fc30b83f31d7506fe11980390d1106ee0dd83ef037e06b494a43ef974e0fbc20f8e6d0e2a1c7c0df870d2c6a109ca6d8e55234e397c36489a283773b146f2802d041206ec38d8047062650f42504ec586ee37961f789a51bca06ec38d804707ea12826f2c02d041209b40dd871b24fe011a5d3c71f0e1a480430d44678c1e18621f7c31908ce0fbc18b802d07760edc71f80391bf6398c6b48ba71d89257618b8e3e88cf0fbc1dd8311005a119c34a8de512ba38fc71e8d690652052c5414de587de00e2233c3ef062e376a1f7d1210b12448400b81bb0e3e1c340da871b008e119c24f8de50cae5244b1983ef1c9d448618b95f300593a4e749912122361b2488f5365aa060a629abcd3701054d5600b8e1f0a1540ce8f8806f2955347e21f8d1f088136a621286168fbf09ac08f47a1a06a17fc81942118c4607ac10887a10fbe36a29a9c02904723d3a770c5dd0892240a45ad353116935e63108d788c233b846ae4527a442149a202d1e50f5a1dd43d288110052164c03784052652025c26095768c1f18444a883f30af2160c90086110c1e005c29a895b008e405680a849aa6a3174410352018b06161c031400d801a013cba34505848a14140a19200a693121c0b98004a6871504012824104014806900805e9bf334246fc4455af4a11526cbc36b1b2d4d060f6827f042611c299ed4fd0c2d4cee15b979ca65f03a4041476f8046035ca4587730ede1e243af96e5022947668ec8004a65b097441253278d520e8c99d531784a60b1a98ac01711160a5a989c20500712c364e88adf156a506c5864ee1802e1ce42bf8ee0a61b2be44e58ab31dd62bda983c7072f994c0eaf1837aa513020c1635221802e) (ReplayFast.packedGroup 6 0x6341ba858b0aa2081c05181ed1d7506360b3825f00fe081c14d80a9015648f40478169060e0c54189818d24422e9420f8427212207a430a8dd1119e36e4532418d83da0c1c12f807f040e028c127816780fe0c541898eb1062a023c12f807f1daa081c0f680a3147e57fc21385831162116a03fc1ed02ce160c03f8743275a25440d48bad008d01fe0b3808f147e01fc0ee83151a96160c466829b199e05a41838313031a106c1258211091228f414b8c3e84233e7c7a390e702de05143b7418d832a2bfc458883516f5059e12f808f062a059c98386f109ee48842cb8c0282cf097c03f88cd0536333c0478169060e0c5418981ed0586059c1ba8367031a153c2c585510a864ab42cb8ddf01d20b8c65985311b1e011c46b97912bfe39d4035821102de21a42b789cc84233e4c77c8f9f1f3a3e2c7be83d70b26008c29e80f3042114c607485310b42238c089897c8b4303a4298824b02de3e52298c9bb13ce12dc4f142e38102038a0b3cccf01d2097c03f88cd02d20c1c18a831303da0b8c0b3841b032a42440f48d8f15fe277a0b3c1ed06260c1c667825f119a01fc171808f05860a6c2b18169062a07d40b342e397563ae4127c58b255a2e6c63d41679e52093c14b8167282201841bd424f81d2092c51e89db09124b22125cd8f1f1e159484b90bb0a6203cc421416781d20d34266850f1bb21964b5d88070f6e093c0a2825d0a6212240b390e70bfa43e20b3c4cd1bb2196497d88e3134612941ce8ad280ff333c12f8755119a023c16182e3244206c40308375266606cc2b181f503da0d34266807f009608242878dd90cb2092cb5d407f836a4f0c0b2816709fe10b42d0861f00fd0b8e0d981b10b16153c956804b05c6481a3aac1a704be4eb42c189f283bb023c18387cd072506360ee818c8acb051479b425d95f22b9c56d981115ed07a6244848722c5062629b8a7a80d3019c034408f8aca023c12e8206811f159418a820703d2023c0b483071e8e3cbc79b8f3306fe566c3ee877508523be415181888acb0aec2b242b78c1e046208ec16f1c89023e214894304a20ddc1b9811d04e2023c0b48023060e0c54189932d170208142128aff14ce007450585630bf61bd41c881c316961cec37641c3a18e3e3c4689056823b250c047816900460c541bb825103d210a4996801d0bf63e04842904f11a241f2047c08f023a070c0f4c25f040a0c1c99d82b700fa38c49c586f50725070e12f9080823b023c02688bb15224202047c11d011e07a4103408f809a2a443ec808f062a081449f81690fb204743aa804d15220c1ca0981c2823b1f64047831505760474466893f8c4643da3ecc2710536233486184291d0d023e0478755809a2a448614565840a07a69498082811f05a40268307011e04745488fa902de4cbc0e1c3131702299a08ec30705762334850408f82d2008c026831501e60dfc17887dd0fb21ef48cf925f011e070c08e817308522a442128fce838710a4212841d1f8e122c7e4408f8eea1ef40f4802302de01b4935808f022a1494027875482d3070c1bb8565254e0dd418a929302d2081a0e1c31303863fbc4a18315265a250c1288373040a333c49f8307062a0c4c0c28429003a27a45c0c425032927a637a82050b9a170cac68fe31e123da48298fe89287250c041820692874a9c9494169a6a205a249fc56507f22a422b2c1c306263fba0e1c313038615947b447bba4ee229c69f8dc283871eec0e18565062a0c4c7f88b810d9616b41fc841b032a1bc495c8fed15fe1a045c547bb8f760c4c78447bb8386159418a83131fe22e0436585ad08361bc40748fe9032a035c57f89e88387159418a83131fe22e0436581c30f7624fc7f88fe90a7a3da43ab88810eea47ec784493f86263f9a3ddc3f907ea0c541898ff10f762e0436581c31fce164c1eb862303d614f48fb85bd0a8621e443f8df90e9221b43258645174e129c7fc92091fb51eee18983071fbd159621385648b2b1b2c29e85951bce21e48dd80ef19ed159620f83130aca164c7f34565862a0c4c7f883070aca188c7ef456583860c541898ff10a7a2e0436585bd10fe21b43dd85ad0de20ad44a1893f23ee19144668617189215947f647bb862a107c1898ff11702070c1838fdd0d9614f42ca8de710f246ec0778cf70f763fca67bc6231be11eee3dd837f1fbd333e12e803897030c4c7f141c38626070c7f1484f8862164c42741c38536081c18a8313055e333c14d830706ee094412f825d1ed2070c03c91c51702109c0c8955505c633560ae9812999f0c4c663cfe3054a3f7255ccab91faa008c78e4cbd80ce047a126c35504160932656c5491dda3924000c86f000256ba416c035105932a62c98ffc993f14d491789670ddd1dc61028b1c80b3008408a87870f0a1dc43af805f00b208cc00582070536023a641c02b135e527473387ac98f30904a4e4c1d828a00125fec0f529de35da5f8c47b2dbd262e3d5886d0f5a00ac31094591af1006e00d898a8a6714bc2994b2585723892579c60f15e5228697e88a08c23195430847798ef22c925f7c1d125d925e60dd897891df019c4774be382c240c22f4c5790bd113362668cd4819f0104067480d80ce203215cc3f705711976281865c97a307bc64f4bc7a42a320a42bc58310ad0bf665e8dea83e707cc17e4bc58466))) (q (ReplayFast.packedGroup 6 0xd3408b8e6302d204f40a0818d1ba9050608b8e6307f235a40b481411cda00b41dd830d1c7a070e342814b06522b2a0c6c1411cda1a1408b8e6302d249a41db83f9040a35a40a183b9255639120b4c141069a26920a0c1171cc60d341dc83b7028205a411a818d07f235a40a58a870caa0ffc722418d822e398c2c4814082d3045c7318141069a00b410483bb07f20c3c8358d691c7a052c1948edf1505050608b8e63069a00b41dc83bb076e05041fc830f1ad238f40a58ddb06522afc55e820515320e647224141869a04f6016820907f209949344117869a00b410483b9035a06d41db8563047a045c71e813d02820c3c1338e4529762c7432a92688283158c08b8e3d027a3754a5b8e5b005a152c73685390d0635e424188990f7a39148f08da5084e107c2148464827b0d34016820907760edc0dd830d0622099c6db90fb15a204765a49288822f158c1a6870d0e361a8408e8117005a158c1a682090632099c934411d823a00b208bc02d0652045c6ea411d92f639b208bc563069a1c341dd871b0d421a1c0a38aca81bb299c06cc11d1ba903560a1832906fe2af204ac55517d1024649286a0811f11e440b407f911a110202ccf6716a9014e7ce80d721c90146ac881168023157490540058022023c18a800509ba1bc40288169091601fc66783070626014c366817316f65c4c103861706ee34cc69a90f51e8a428c2b380231afd014e008808f2189004600280510d920044047831509ba1bc40288169091601fc30b94371a65004602886c9011e0c5426e86f102d2122c03f8313069a05cc5bd81952e26107c05382071866185c524837306ee0a946998ce51a6a1cb40ea84c52836037463584431a050016002801106ad013e213916080230044002808f084e43c42138307213e109c02883151ac60214027829b056a165483f404f80a6023c03f861700a2333c0b48315040e0dcc996804e80a717fc870404f8d960e1c5308c4919ea0e94870804f1e810046002807f084e43ba002c07f000a0044861816900fe05bc7cd4011800a01440b483070a720044029816f0d964b1420d80591f4a3e8c2ff85930b6e21fc436848922ed01660b4805102de14e47ca84890bfe07a2029c0050022014429c807f199e05a418380531f423bf47e08fbd01e6008c20d85ff01b23eec06a91f080a7014403f8ccf02d20c1c01380d900a601642ff80270a72430420d81c280b3454420d914680a7009c29c805900a653c487f40599e923d64a6e8dbd23e5014e2ff80d711f10046028807f199e023c0b48307062608440ee80111f8a3d7420d80271862453406c80d700de024c0c68772802305a4047816f1f39001604a807f000a3e6c03f8ccf011e05a418380111eca45b412f9112802305a4013807f00a20c1c03980110a7a1b2c1714011a21e106c8844005812a01446678169060e14e4002802700221b2c157807300a6092c171910d0836441a029c0730d96009c29c82e31e9a106c7a540118022333c0478f448023023c1c290e502d2009c028808f060e035c00891110836442c03780910ee61e242448c1c8023035c0b48051011e0d3407980590022436c20d90f08023050409e80f303d6009c29c83d700de004404888770eda03bc3a3959b2b1e00cc017805307620e040d287e7066e510c3308570800b023c7ce8ccf060e001420d8fa707063c0a002c051012a1b2c29c8ccf02d20c1c0028f011dfe3bec2ff85930b6e21fc0c6c86d29b900167ca8051012a1b2c29c8ccf02d20c1c2ff83831f46164c2db88810f7a06342448004870705a404a805100461b2c29c82e3891235fa04ac05100fe333c0478169060e02547d08efd1f8a3f0c7e080f30046106c7de80d91f7647cc06ac8810f7a474204ac05100fe333c0478169060e009c06a9165220a3d74079915501b2035c244809481ab035420d90c081ab05a403f8ccf060e03548a991031eb6097e06b80f3028a01620e1cd8f11f242ea06ccccf011e0c5414d820704a23cdca1b81c3217903560288ccf02d20c1c18a84890d02035414d820706ee4cb46c78a4681ab12244dc88811132537487f91f321f901ce157859300de1fc49db8d8680a3023c18a90f902d20c54028807302de3e7c0b4805100e605cc18a80d480e70c548634051862a431c18a807300a2035621390f280a301fc047861701aa01440b48307062a42940798ccf062603645b08f9f04be016452284b314b1097e06b90e681b303540288315199e03a487689e481ab0c5403f80d921cd01ce3678073011e0c5426e86f100fe05a430b80d501b317fc87b40d5890e34ca039c31521cd014618a8ccf1e8d013e07985ff0d96008c29c80d501b2014408a813d00aa013c039886f10f2093ebdb8db280e7188c07981eb0d9614e4077959b2b1e0ec41bf8381034a1e6c3f380730b6e21fc43d886d10e21914acc944280e714942c987590e8d014606a862301e607ac2ff86cb004614e43c187870f0a1ef4077887d10e22264acd85b70c8a0ec41c1837f0702147c29285930b1e19ec33f8db310d601440398746849717fc441948a842308440b9816f1fa108467e2817122c107a636586230c96224444a80ef10fa566c1cf85ba80231e343bb81150022013c04841dda20a05bc7d5407f87e601fa0c6c1451df5059e5b7839d169901fe12f807f02ce) (q (ReplayFast.packedGroup 6 0x43042438f2c83e3038cbfe8079061e18740f893d92b5107c61c680e32ffa01e413682950b4e16a4be281f10516086c1c284271b5e0ffa14ac1f1052a087446e438d81c65ff403c81f11d92364474f8295196e0e34980826c81c701e40f8846507e616246c880e28a0f11942c486571b2200b403c8e9f0fca56d40d381b302c23c8c5e796991ca24712241cd251a663384bf28b7688cb047c055923d00f207c42418ec91b222f3c32b858b02465ecc31688ad0326176c23244838ca2105216cc02d05b215d2232c6570c5e3b24213841f14820f5c22ec5b12181116e01681f10e4219447374415805a07c449143ffa1820f5e3199445258e34a42778d22877b0b9c31f83bb821a07720e6c4ef039a4e5c919925687733f4c7f28fed1e1205a428340c5818a28921dbcaff1d4a299a1c3c02d08b90e165a58384830b094c0c2438594ce0e0e6088c04870349b49844353a04e0aac87a433b805a2872191c70f0e390c7e31f81dc860f019c72341af89de06ba17fc20502830ddc0a042b18dc63d0479b82b11e1205cc39d870905fe3c247a081950322107c9908f3d234e121c47142ff890e2dd42888f3c85631b043708f4506323c5c29f8f3705560c5c39d8739178a039c3d4887d0eae3cec329841f1e7a03a416382b1140a0b8e9478aad114d0ac67a292471bce3cba150c16f23b2182214ccacf047909ee2588a2084ef291c698844f1a59042e08584d92e81097e9828ff6847f03cc0b78114847b5b8411e823f048e08ec831423dadc23c947a1823d047f00147c44235855e1fc2001c7fd0ffe46ec3d581fd03f61464001827a842300b4348868b0afe259c3278e2883d3534c8ee92ca83cf4d5c9ee41dd8646001418f41c3a876229c68f41bf941e4e946b34193802e14d414c86b9032506ee1508d80836b0954956418da57a020a0a0c0170cd620a4bd594df0442194452a40e196ea2de425b8a7281ab09f41c781b3116902f68718549219101d63e382b080af09541034009853605040048005018207b4a348057017a06e410380750442574420f8cd680eb030400494d302820a6c103825501c20fea02bc1b31ab20bd46c4400982820a6c06080bd036601d4ad480051d52050414d8009000a07b4a348207018206cc03a80bd2b520c6407880e101a23b7c06a8057083e42ea06ac1ab02820a6c0048005079607b4a348415018206cc03a80bd2b520e3c18c80e1031a3d1485190651fde0354841418d8186029c0c6405787ae415c79b8fe320f6079c019802300ae01c43a5418d86020fdc452829b054a2cac607839f20fa11243329672801301d40a081ed28d20a6c07080c3000a10541038233031a3b7c1f9841f036a06ec004905b1e76070c84d41bba1a64a0c83381bb214900260ee80090a7a06fa0eecf3d213a070c82e4009801206fe86890a320ca10c40ddc3290f6900262c980091e723ccc79284310a9a07ac62e400980124164218814b0d0a2bba004c00903864262004c4312b16206c40a8767104200249a541b59e6a42b485a909520aa42dc85490ab2d9207ac311854d0a7a213a0d6c1ad18fe2b0c1a98ada835b325c57d4075828207b4a34810905360c3c07081b5035a081c2c481b900e906d60a0829b061e03841f981ad840e0636996826c82835b140a0818d01c20fdc06080c3053632fc05e8b01036a0a440d981ad302506d601685290b1617e408f41ad81c209941858824831b03040d996c5053602f4ad48291197e02fc17f8d8882830a6cb628cbf0a52030407080bd035606cc0a090212052409c2ff85372b520634450967d1b1106360708f17204e02fc05e80d1200608fc0118d051fa505060b480e102822d8a0b4c53f0a7643d20a0c29b2d8a32fc29480e1035605a40d68141006606348324141828205a20d6c29b01c203440da81ad103a41720dac2ab004a0a6c65f8529018202f40d581b301a217fc11f8e0b2b5242e482b88a117c209ba0d6ccbf0a5206ac0c6c8a11c2e36220b4d0f50556430a0a0c0d12dad04f62a08c82822f0f5c037874e81bb26c413b8aee81b30a4c6ad8290816f129ca51406389523512016c1171c7e00140168dfb00c608e40a08e6280c704f47368dfb02d202dc731853b00c6375408b8e3f061638f40798e4501b212d473594f502e6037206cce45027a39b46fd80631baa045c71f830b1c7a00ac05b8e6310c21eb43de853b01e65d1c9a480d901bb397c2138da4816f018c6ea83b9035a06d41db8e4529760fe46b4814511ea02dc21484271c9d02de03181b5035a04f473694bb1baa045c71f830b1c7a03cc6fd802d1b4a36dc06e80d900d6237c05b40dd9b6e369403183b9035a06d41de94bb2a4a03720b4c0631baa045c71f813d1cda06b40da81690d2a3914a5d83f91ad20ee41db8145255105a6031833a827b37ec0318dd50a82045c71f83bb076e122409e8e63028226bc3d687ab13161ef44368e5b296e38f4079949323a219e46b4826306f505061fc8688827b37ec0318dd50a8200ac016823910c21eac4c5886d1cb65374a5b8e3c80c704f40318e6c827b045c4ae40639bf606fc0dd8db700c6398c6d28029219e00b2031c1171c7e06ec6d2802d00c61a54736854107f235a472a803313f5018e08b8e3f00c604f41318d68827b06ec6d281171c7e00b401983171cda15044fd8e54822f) (ReplayFast.packedGroup 6 0x200c3f189911bfe324ca2e866304120b9415c80cd19fa177443386a519d506de0f181d901c201d4035844905ba37fc06681b719f10336a1d8443019a2e641f3840905721ad457542dd886604020f1c1e301c1076607081310cc203840338075026226440ec975b0675076603a81d900ce081c70e8f2a83b3040403581d30262076407082dd08d24bec2b183350bee10da234c5d7066b030c096844507ce10242ca42dd869a0b74828430780ce4c92070c067264a074c1df80751a860fdc080806b03b22f1c40488890e6a019c07083070ad24adc08f837b2e5604ec12e92b1096e2dd467e83a50bba18142d686f1023e0fdc18b92251fc605147ad430781c2074c1df80751a8604c40358c69008e34b403397551a02604422485631dba349c1fd86b307da500418340e180ea4a4c26e81d3077e01d46a1810100d6021423483350356038495b8421263503862b484dd077e350c39a83f704ba038427b83a51c66054c25b8d2288d334b476e804730325cba19ac1d3077e01d40808067023e0dec00292b70cea477430a96330012169427b852508e903b600480ec841f107c269406b87ee19641fb813100ea11a469580672b7e19a408f813507da0dac0338075023e0fdc6998c6701824c845bb84ef0202074c1d38af906b64854405879700d64b0c7118cbb1a4a49c47f1406b80ce01d408f81d3000a0fdc57c8c950256319c060932116ee13bc33c8101074e0d6c90a8805110a202c3cb880303a226744cc8131028a044408784d700d6027410786fb0e023a8c32e8f15051232ea107d215100a221440387e30e6e0cdc19a820f0e8e1d4444887db2a5e551490c949289af19a400f8b551c1211644288d24826b12840d48139026a203400f446987ee0e06adf86610cb10c1e00f846909ad0b7633596a683b307640e88af68203074c03a8bf702022e4c1fb8aa106b603041df8c2d05ba4c8434c84ed243622fcbaa96fa85bb0fdc16e8c2d185e307cc08856319450b76baa88be82030fdc617873515422e4c5f78805110a0d6c06083bf0c7e04046198c2d26421a6427697df243630ac99196fa82031954aeb407583a604c4356931900ea040416e825104b2086c10e806701820c1c1c091e724da14d434985a71b2258dc14583170be2371437745f184660ac400f932101e21f3480d8fe302d20514a4e430782020b74128821d077e0fdc318830726121a4c2b38745062e5a0a183c10105ba09441fb85f72b420ddc6c196c50e310b760808067061603049fc8711268e4dc49ec83928203019c080830727f217d416e430780ce040410e82dd81824c849ec90a716fe1f32080c06701d223cc1a683bf035a194432a80e3070101d695e813103a61ab498c806702022094777807504320c1c16e841f08850c1e2f890ac85bb0fdc85383bf0ede36fc2248ae706a2322203ad22b104a02141df965701820fdca0582dd060e228c13881f51dbe06b41e090ad100a01d4b7d45f1877e38bc0d64101877e04049fc87b50bea17c434c87d902ba32da3ecc3bf0d3203049b8946c82030304104821d0432086c3ec97b903b6332c0ee8101003d1f661df86990f9a1ad43ec83a52faa0ae41458aeb2bad1f661df86990f9a1ad41fb8b7714e62d0c39a81d106a20f24bea880705720a2c3f18aeb28862de23e6c3bf18120e945a747b581824fe416e82b92c351e6e32991d48f3337342ca430781824fe418382dc8edf41bc57b46ad8d5a4c645fb46ad8dc61b7421bcc6508670fdc6338ab303a604c40338433069a0d44627866b1bfe03941a38c6b0d5a0b9c2da83a718aa4fdc7708b3b1d1e317a219cab318c2074c1fb8c670e6a2acc0e883c910122224405882b10be019c09883fb11de0f6c1f68c5f0bba112421b8ed31dba10cc0578c6b09ba0ff499097591b5e2cec9f68c628dc7236c63246dd98ca162446d41d382621dbc36e936d18b203041fb8ce115b6337c6ec81d32eaa19846688c0719ca17749908b5b09de1b8c2da92f48edf2b6cb1f925b096e31923b0c005058d1b8e69b8c148dbb338c92d8c688d130c543448581002e245436e8e810d2a575a36ec315058d1a263b787610dba1b8c76a86888f0f28ec696477393be2d942258b748edf173435c476187e60c54216869506161d8416395d68ec30a6c3dd91888eb30094a6747558a7e392a0fcc1f91ffe3fc2062c21d01891d3e1bb965a8123385401292f8805b00b4048474b805a327a391c02d12c91c860168f228e3b00b492045c1805a170238dc02d20290cf6016833c8e2700b459b4693805a1a4a386c02d21191ae60168ef4878700b41e14689805a395a33fc02d176d19ee01689948ccb00b43904101805a0402330c02d12bd193e0168bb08c9700b46fb4633805a3b9a30fc02d14a518560168b848c1300b442b45fd805a1c8a2fcc02d1de116ee0168df48b6f00b472645a9805a2f422d0c02d1b5916660168c348b2b00b43b0458f805a1fa22bac02d12cd15be016895a8acf00b44ac455d805a25522a6c02d0b3114c601691da8a5300b44924525805a244228cc02d121d138e016879888cb00b438943ff80ce32120f8c15309c5010e01681831996061c02140e381c607c4137438d98662aac2598c44852b057421e41f181c65ff41878079071a0c6413697c5052a07c48c5828b26de109c59f83a11fc6)))) (q (q (ReplayFast.packedGroup 6 0xd540d686e700060c642148194800715ec00b8355035a1b9c0ca9183018a0c442c291d725be05ac32a8317000639e41a1859d043e2932001c2330d82381c4789079214e406400183ac818b0d540d686e7018a06522c2c355035a1b9c2bd8195042a031618881ad06aa1b6c37091d7002e507494f80c52d261192062c59f0e2e18ac06291ce8af710a40d645258616099a1cbc3972779140e1cb91be89f70e5ca4444d7872e4012269c397277d12ee1cb93ee895b0e5c3ce41a5872e0692234c3970ed50e661cb8866835b509475f942509fa10dc183801727720d54050897108d206b420f84fb0caa194c96f8c03008e56fcade943907e60f94a1b8399061650749e388e30dee32c425884b513a106b61aa841f0caa0c1c96f8319000a06448d384ad215a43847f48487035912b678c88e3216211fe2438fe088d30d5432a91d72bad10de27e83550caa475cbe78a848867194c8b943d38b0e09a21aac4fd06a90f4656c8e8086ab0d5437843c79a0a41da1aac307078e0d548ba8017003a1d3cbad8dee878f0d5439d85871d3a554a1aad1d716620c1c00b8f850ba60d542e6854d09fa46341e0c60900390d567c285d3000a0d541e385cd07810f1e5368ca2878300141e080391f0a0c1c27e918d06aa174c184941d02420f1c9248ad9042a48fc6d5940324ee238c28584fb003a47d46d086790e7211fc2a188ff2046251c79f43c7802e15ea1e0d21306ab13f421486f08677047c2c48780866b44bc89b85ff22690b962b3853485bb12ec425878d0ece0ae642987f683c71b842e3858f0a69076638d84011b21074e28f875480d708cc03541bd8b9219548ba965a836f1b242428928832f26b416f90b51e6a406429f83f3240600d4854416d80de06f209ac205057d0386015974504050336070813518b22acc066835b0dba2e82070c13518b205b46338735019a2acc1a88c4f01c2006c50881cf0dc637fc63581b717ee0e9cbaf85b5032e2014b84863f0df906de63286e31566033409a8c5906a2313c6ff8c6b02da319c1ad8ba105fe31543548735003628443798805110a0e740cb863f0da61374405885f069a19ac9d380e1039e04c4277945f1676318cb8992632802332a0cbc6e3019a0d3434f416d8dc60334559813518b20d44627866b06b62e841a681310b0a5fec485865102da2fdc31c82051da25e520b6c13518b21b8c55980cd06a2313c1ad8ba10b0a37fc635872b0e7e04c448589370d4a0d3433597fb0c7e006c50883a72ebe201444286d10b5a5cc209ac0cd069a5e7c3718741019a0d349728c6b15661b8c59d813517420d54627850118aa31949fb82e707a504d620986e281c30d3400d8a110dc604c4632844f01c2319c080c5c315e503365598c65019a040463040cd819a31643718375215903365598c6518c22acc00d8a1118ca073c06683c1101620ac3bf88030dc604c4334810125fe04d462f846107ca06e494d8c6702da31ac39c9759209211942b1968a82db1384b528c62826b137439b8503075e006c5088ab3039e1b8c05a93c924a2252c09f8ba10ed216243a7837702da31aca939263167613846338c6314ae46ba080c6e300362844227844b18ce317c2f5976481c31b8c00d8a11089e112c63382e918bd033637180cd17ee0e9c1d2839918d62cec62a86550d6a19ca066cc6501c2319c39a80cd10122224405885f0036284455981cf0dc6113c92a84dd01061fd4635839d28be1b3c62a8c632ece4c7c62f40e195661b8c00d8a1101c2319404182e918be02d4225930b12960134bb58ba081c31cdc63240cda42a319204dc3fb2a460a6203ac563053101ae0549292803734dc03a81d30262040400d8ba100d62f7c04d83a507322c8c93e8bb481370fdc5ed8a8b17b20744987880b10be019c404888900d62f7c39a80c126422c8c04d8bcb1c72177425b8ee127da23145ee85ad0a1e2f5c2b187392eb2209c08f83d124da168204dd7550a1d01ae5ec8a8b03a20fdc5ed86c1074e38442da8ee1026a2f2a00dc10103a601d4098806b019a006c6328af71a5e0d6c7bd83a70b6a201440487c71112026c67e85dd2d56223c696856301c217d43e940e1818234bc1d380e1010a4a4a070c60d0565026e57b835b1ef620143e38d2f0b6a0e9c06080672876110c2fb83e707d20ff40708b75248a021404d85a9056609c417240e195ee0d6c7bd880b100234bc9988b871a45006e06681d3020201ac03381d901c20e9400d8135156612dcb128c6908c2318209ac805110a5d5431489b5264616cc57a401b83a601ac0708075020203340ec8805110a202c42f813100ce078c00d939715fa340c31484b706b6604408f8d350ac60fec10383ed07d60dacc00401b81820e9439a8449158e340c57389b509de5e8cb9788e719f632bc7048669026a0fb400f809d0512006a070c0cd03a6040403581b703c60304070819683c731ac62f83a70b6a3b820dbc067018606dcacf8b3a836f5d540db41d98e6a2fbc1e38afc836f0c1c5b84197818206dc0ec81972eaa18a41d392ff170e12b20cbc1971dc20c1c5b241d98182175c2fb80e1032e240c0dbc5b526422dea0cbc3bf060e1a62070c44926422d92066c0cd00ea038403381312eb6264419d40cd83b2065c07081d300ea01ac39a83af03c606dc6328af71a3603041ad8f7b100e) (q (ReplayFast.packedGroup 6 0x605402282d701c6000c3cd8b94808b03e400a98151266011409d8b9500060564741833b0cad04ee00a978901f204ec49982be827707bc0418587172a0844001974281f30054bc48fe1268e109c24390b0808b01141008933027616fc07c8324845b272c57c8adb2a9a2b9a100c13b0b7e03e419f820104aa0c82100c201255a011414642018276096c07c80450b7e15542c49339045e04cc19f832126820bf209dc3f904b601140dc81a9036204ec19f86312f1216dcbb5879b0cad04ee1fc825b053616fc07c8fe1008a06a40d88555040215741168327027604cc11982552a663cd484a9019215e008c73e81fa84030fe407c85bf06f2095480c82331fc23cd40118589167e08021bcc3f90b7e03e47f080450aaa08bc09d813307e654cc0648b3f2c4a50ec85690af08fa35ca12dc04504b60a362c393390b7e032213fc2550b81096e02b85bf04fe0cec12d803884ff16fc07c8fe1255a08cc12d8b3f203200ac100cf3507e642a401a95170eba1d7c3a487a70402145c1f1848d008d03e62df804501f20a341ff933903de047c00f827f05f90a3612d8255008a16fc0f785890b0e03e40d481b1008e04ec38983f3003e5894baa90ad09321c6c297828d06f1126624c8831000652e44d188e3142a190485b467387f2047a31cc1312385187e1af8af88c2b00e479e405d805654ac02e4037806e253c3fb445f88be359a2a7c48926921b348d6403f807e43ba26acc0d201d125601582ab2a51078e32586e10ace078a0f4d2cb092a07a20f9c083040e1094214860f0bf607cc14c8f9921de4094830853b0052269a1c6cc75163107ce14c81e0815b4af4053c3f9015a4f640f98427014e02740548429083e0fcc00b838d0b02209445496f504aa011caeb89811356153c00496450ce635621c6c09d01520fdc1fc83f3023e1bbc02341f3815a02a41fc92e706ea1a3c2c494e50afa109c053841f03e60fcc9ec838d2cd65acc26a8bab1ac60f5c1c290c0871b589497383f7106a006c164929d2cca3ddc4c38e391b62187c5328b6683f318e430a40ebacd60e32056c429084e107c00b81f307f20fcc05680ab014603ac0c582b503ba07e42a792a50d1a1bec2c180468df70fe40c58d630852109c47190e707ae3fec8b4916b1ebe2ff48a8468d8d1a13547ba85551b9103ae05680a30536358c2148427083e07cc1fc83f301d51bbe4c095ff0d1e377a346cdb114825ecc1c6d2a503b903ae00b88b101d6268c2c18ebc81d73cf487290d50eb24082056cd630852109c20f868d03e60fe41f98207116202b44d190bd278e0e32056c11f0b0628fc37780ad0c3a55ac0ee894101d51bbe00b80a11d751b763f293a112411a3637783f307f216242c3801d0d1a1b746b184270df600144588b3f15f91bee34686ef07f216246b18bcf04b23dda36ec427083e005c0fc84270dba59ac966468d8b12161c00b81f307e6107c21386fb1ae61a340fcc1f903b91bee2c4858703e61bda0fcc1f90212591431d92a5263a504418246f791c612d450a46ef8b12005c346c68d0dbb109c20f8047030e04840c180a10e451a362c4801707e64b822a7c82f2bfd0bf6bc49339244634641bc96030a9d03ae41a8f770d1a412c075851117b107ce36e83f305fa062c0f981dc85fb1b741f986f708521bbc15f86e3050a0bf420f85f32f0e162a17ec3f30dc6005ca1d8e590afa0bf420f80ca83e7107c0f946f7802e107c0f9807f03ba04845ca46ef8b02005c1f9943b085252cc15f86e31b76064c20f807e8dc750ec94846dd87e623b2075d6db01d608dc80646d18f6203bc6c2941680a31dd43de817100a11a8e2c380388193161c35187430e0e4ecc2f683f707e61b4401c811f0192004c68840c98072005caff893d05be22cc06491868da31a8c9d983f30e0e17b400b950b1d751a8e30786a28d5b05440d287f9071504662f681188d330ea47bf4693819654e421f8441002e007c8b981b3037252047418e43008d19d61ee881e8c371b84232446788ce186a19bc20b116e1c0419b467385165552331c205296625c232ec1d5039e2a7231cd67306be31da30acad51955183622580dc8c135d8c54a835f179118162c1858707e63b341a69273116517d67ec8f268be3314c6b68c4c85a7054413982d2895b4f4425645d79c82498a2e4c5b513651706a7e811e8b67561c8f945a98b8e1e62122c539048a320a2d2c681005626bca7587ab0a4221b4a6045a1a1c6091c79e459d904a09922cac3f7168e29e41a88b5e89c3005c4ea84e10b890b0605182c08b1f05146a64585a2aa40fc7de8a89080a451a270cb0f162e477c2708d4f161115ee73e80e689fb206c40a87af104226a221bc29b135a1874bf643558f2a12b21a5c5a308c90ac62048cb2843f00943aa4131859204c493641ada806466a001c21f0852000a062c6db0dc217043864003800600e41aa91d7035a000c8eb8039023e13f484993b9000600e41aa86550ca6005c96f830b06f60d2c06286ef0e9646742aa83fa818b0d5418584fd21264ee4001865525be0dec1a58039043e03148eb83070e760ac4956841f131e575c01c84370af60aac1a993c72d82142a2bdd0c3217a09142854437a052409cb4a9020875b3f4c7f782ab1fc5087e1aa800323ae00e421b86e7032a06b618b811e818b000c8eb82068007) (ReplayFast.packedGroup 6 0xd8c3f587ef01de1d94003931082930604873802d217a16b487185390d020c34002909d215a188c4bd905d08523e540c682072a0a08cc79e814b004212ac212841d21c23fd486a84850c8620ec03784190e9a226444988110a3e017c4248871080612fc2b985130291060618c802d805a438c0c086870d0210148564181830210a40c0832d213a0c44873842521c216b401683e3070e4084871853b1ca60de4211902086f31eac3d3886d10e246c42b985710d8e1b0c1bc432d83021094870802d07c60e1c81090e30a760cb48738429083a3e5486a806f08561e943d38811106e21c470d857121be147c7509490885740840c0842908473e54014802d07c62184871432d8a76524c44d87af29ce00a42148f9483a70fd48644181805a438c0c090e70d0243941f18387204242f49e386cb231e039a0c0d0e5204206040148f95083e43542c9842721c200b41f190e3217a14ec36793c70b7a47fc74541818c7e439401683e32042438c29d810d03a64384213831108363e54544909d21aa0604037859320be130422f8c29127652440e4872721be0cb41d18eb283a7439401683e321c6408418b90ad217a1a1c36793c703a653aa1f1c233007248721c3d021005a438c29d8387215a08ac343842321be0f8c870848521ce5244a89842b083a10a486a8f9514da2d4482f442b891a130407f9021005a438c29d842b1f2a2a240c09353195a103c82e8fcd219110ae2469021005a438c29d841f002e3e1c8648b571959060686a90e51f2a359c037818087c7106c86a842507c5108e01690e3070e42b4343822b204211e423d90e121ce1094213831121ca3e54544909d005215ecaec8f4f064e432482e94390f650e1e1c390df08f6101618b90e6870f0e1c79e802d21c60c5cb3590e72572000c3408485217a4384212963321ca1d849e394b0870f00b48719021062e439c340848521c210948728947217a148420286cb174d00b6810802d21be0e1c23c847b21c2439c212842707e60fe48728a8921923cf429f803514d60c5c85643f187f23cf21c3c38721c2108c8569021084a109c1f983f921ca2a248648f3d0a7e0fc2211d0bd20420e1c870831721ce00b486f8621257e3cf420291b5272910168108541004a226c3d78203084a4f1a1ffc42314d90e1e26e802d21be40841c3860f07fe439c1fc86211e7a009421590ad080a48a487384dd0df23fd485e442b8a821a14a4b9342880b155412c80111b164ab21ffc02d08520fe420e83f30622131a1c3c02d21be0e1c87383f907e643241ff8e71062242721ffd0211e7a009441f8767062e42b453f934a870f4084872853f005a437c364838711322fc21c3c02d21be408487286c907f23cf449a90ad107a0fcc8648e7106124272016d021005a42b41c390e50a7e42f49e383f307f2432479e83f1806a29aa016c02d070e438418b90e7090a0fcc18480a71ba20b1c3dd842c870f00b41c38011000659aa1c3c60f204242b421483f907e6063479e811f06764324132803528e2439c31783872e8500b621290e5005a439c81084271f2a106c86a85931d224ca2016d19121aa00b41f1d0e52042109c7ca8a89080900b6a4884d1062e18bca8c860f0d221a2c33f8017005a5c521cbc6832bb10de62a28547072d0db67fa86cb27290cfe0018010867b109c7ca43218836435217ec30f21cd01ce20d842721aa01cc7ca41a383460d34086831a851b50e486441a384b6417412a909d21c63cf40a18023069a03cc34394f121ce045457d81a3040a3b0c93190bd173e0a541d04115890e4384213841b084a3e5486a90e5217a05bc15781152a1e530a12dd09d01e608cc194825b1e7a008c0a180330da25ec212dc209069a096c1fc826684b7427413090e304660ca40a3868707ea0d8c86497d90fd508be03392e2845b194c00b841d1965088e2b3838681d71b6c30d40118022080404180eb2e6a588418b801d09c64ae41fd40eb802210a420e80170c1e1bd4a5783fb247623ac1848317023218f4250815f01d5053e7968b0709ca2c4208cc1a90372460c390401184020fcc1fa8083062604644f08add2e7e5884b9a82232516053c008826906da2ecc0248745067900460088bbc8447080420e8017010604644f0842922662b747c392a327e62b9208cc3f3295e04643a1822307e24b444184223a5a25eca08cc5c304020fcc1fa842901060c4c20e822304d2046496584431db5046600b82690abe14d437a83e517aa0464024855f2bae0c5c5ea85db247e29b492486810f0e13842428dd7096617145a042238b8608041f983f50852020c189841d002e088c2af9523131e092429a93b30c5e235caeb91f5243a25cc92484850d021e1a111c3f30b860fd418980172dc2143c2f488d71c020ada108c3171049080621492bc82b3173400b86e50dbe080429481591ede162a100c5cd0b8e10ac00b86e7032f37cc00e4159885617343738589003904ee4348a05074a281a082c223268101161f98555002a08c4a1d9789302a011416485870ac6006c59f822c81f304148f44045808a03e423f813b0212109c527413b802a24cc022832081f3011400a978904666054499847f032e0c840848425149d011600a8933008a19443298bce808b011400a9789302a24cc1198589032e0e1c32b404581f20054bc485550462))) (q (ReplayFast.packedGroup 6 0x2f4035810107ea3f8c0c08bcf031a10a49dc80b702932f3c00b81490635060600681a28293591495286b3280257fa080cdcf179d01ae7f180bd07ea0fe400b86792c2e05240d1806b0852107421f8101031901ae1fc83f5017a3f8c33c81a30292498cb0b80672efa060420f843f00d6000c99a80f91546051c88d41a3a2a640fc89f8095005657620c0d6172efa498c34f8679002e06542168181031a50ec22282db256a4b6c20481b3037201a4bb98e830466596c29a83d71876150c8af90432096367a0c6c1951fc601ae033886900d6238a0c0d153207e44fc04a8a512bb105261fc80bd0d3e585c7f183f500ce1094213841b2efa10fc0a484f9052e0184ba0802d0b0a11f44714149817a0fe4b0b84252efa109c7f18149286e0b1c6178a6702262a9a0a4c3f5017a0fe4b0b841b087e1094bbe842700ce10dc544814701f102f695c80bc8237020c2fe85d4817b001403383f9002e02f401c8257008e0454adf94370852020c00e95d72e86194c3708ad90b8e04c41e14115808e0fd41fc80170c2e1bd4a578429084a1284aff9183218250042e683d68217121c86040bd8616342400283f500ce0fe40238039017a126ca57801d020750dcadf40bd80ca005cb228f0b296a260c084863b255e007c90695d7114e01e474084251b5d02de033915911c502568a9903f04864462039c86900d7044c07c4037ac2e601a016cfbf22ba456c8a09041229e452415685b2801b44643439152800f00dc0358007005a2a2a003c0071fd201cc873800d061e4274079806b090e04548708027067900b6016800d00e6439c18a90ad0b4208bc14c406b806e001c7f481450c29003603990e700d60c2c00683f52192001c7f49021005600b487190ad0456024634395d8801b00dc01680071fd23cf490e8145001a43842438a8a801b00b48718f3d000e3fa40a2921d204214ec21390bd14da3e5402e954302de0032035d021006e00b4871807321ce001c7f48e53213a03cc04a905d03de01ac79e921d016e051470a8e0d090e11f404887a50f5a438486f90c9237603bc3b284270c5e157ca9187b30fee017c7ca853505920c9c0058031005e0724045816f0b1a09e417682ef0d561ab205bd021005a438c0038fe91e7a487413a4095800e3fa401690e3005608e443087ad0eca01ac51a8f3c80d700e401bc02d21c6001c7f48233006e4174035902104d200ac1fa90c9012a4274430890d0f4a1d2490484af016d025603990e7005a00dc292806b806e417403990e7000e3fa400290ad061e096a01bc07321ce001c7f4803704a2094c856830f034500de119802d21c6001c7f49021005614ec01b8f3d028a42f443087ad0f7a1d949a487f700be43840a4800c806f001c7f4802b046600b487183f504ae02f4856868729d500b61f880370466001c7f4802d215a051c03990e7009a068c0359021012a437c95290bd020652e4001960507e656f48649411006a0c041d2805c8207162401b4095806e00b403590ad000e40847f48023028e11f407a8c790a3626dc146406b800e3fa401b802d215a01340c081a2806f001c7f4802d215a051c03990e707f2047c79e8023006e07b418790bd213a03cc04a83f32192040c08d87830f0a20dc3af8e7126964c4486f806b20ba18bc2aa92ad0a6a020c6c68415238e11da081c007022a3fa204ac07321ce00dc187909d000e00b41fc8f3d1fd242b40a380c90c1e28fc04a905d068a5bfa01bc0071fd20fe479e8023005a047c14d90ad204229fca3e87ad0eca4d2c8d2402d80e6439c0038fe9062a1a541fc90211e7a2ae40f28145006e0fcc86483d5006a040c956830b0c1e427487280f30a7e2d5c10180e120161e943d687470f7a021c5818f95090e00b2081c3f91e7a01cc873803707e6432401a80071fd2051418a902120ba48a4643805d21ca0a6c30786b90e3900de0038fe907f23cf40a2807321ce0c548108695046609642c3905d006601744a28c8705361d74872874907fe192ca1e90c9241200dc24690df0c5e54cca8c92a508de058c081810a83030bf4039c0731e7a060485e407380e640840038fe9031a08cc4d787ab10da122431f83f921c61a04301836d2179063685e86150303001c7f480732042122431f81450302438c05382a11f2906060a28489048901ce85e80071fd2001485681470d0a153c870842500e643920a4c16f067900b621390e0800f00b400390e502923cf40c090e70a7a063482e81d3061a001485e909d215a1b2c311814b04760ca432283630fda224a0e9c18121ce00b43428313215906360a48f3d031a438c0168313215a16840a5818121ce1a1400390e50a7a0c3485e909d0d96188c5d38899112622543b2887110fa017c2b880d10a3e062c11a8f94831b0604873802d062642b4342800721ca14f413f829b061a029c85e909d1f2a1b2c3118645112a21f40c68485046a43842c98320831b001c872818121ce14f485e86cb215a1a14016830d213a188c322889510fa2264424889103d6029c7ca856302923cf40a58e5307e612f425f90c923d608d428e84910bb21ccc2c88502829300b418c83f921c6439c340800721ca14dc016830d217a427436586230c8a224c438803904663bb40e94007805a06048738149062642b4342894304660954130905d1e7a052c186909d0652) (q (ReplayFast.packedGroup 6 0x8a4020808e846b0ca41ba833f0e861734307832925ba10a49d7837306ce00e49e7829904690cfe194833f0ba610a4212820106c60c5c00e43638402001c00280472bae0d8c41a88e307ca0de21b1c007000608041858aff2bfa0f44a018868867f0ca41009357084a5d0c0088835000e238c13b837907ca4ada194d7c52f3e4d5c10088ad15c90a8e83f8f9905464302172ce2b000d0a06003924f04ed085e194821723460d8a11ac03907ee109400381e1133e27da04fc09f0341083e277823483cf044490c88f883a75b9c7a140d58a561ce46c681592115013e06285d1000a03141638317084e5c4c062804f276617b418580170af2074c3a182c7057e109c14081a30c5e1c1406a845d041e0f5a0e9c2e5000a58620bac0170b9d013e2e68563009e1baa062c0050c1e03142c195d6818b161c1fb829b1d025b140ba8deb276614240e9830b018a241c8b840c5ad8a3a0414d8175002e03140d141d3ad8a3a0414d81751d3e37ac2f683f70c3245f430e4175ad8a14bc0e985e709e63a0435183f30cae0c92062c52f1bd63a7c8e681b30fc9013e76a8425018a079c1008083000a10a47cd92492186013c0ba8fed067e299a0f3c6950402183c041974308521a22062d0ef07f23d0400383f3219a005c20e80c521ae20b42148f98818b1a5411980c50c1e079a1f1c7110e0a17e21f0c5ff000d0f5689d869f04710f0e29f8f20876f0ab4b42438790520bccb0f822122fa1af45d4425f84be49321c1caa7185e12cc6204379883a0db621f808323dd0d1656e815916d10cb65898963155109fe9cd884d2661061e2039274830702d446481830bba1134763860b24a2124c13f41838c4214f443291f10bc221e41cc88370cbe118a090cddf12a5010e0908317002e060c0c380a100861464192c0a707f50c8e742811e82330fdc00b8323000a046419282070c2e10942e6841d2f0e0feca8280650dea52bc6d782f7065a091485b432dafd20f5c87942f7868a0bdc907432586464d8208cc80f02310c8e2c380a707f20c8c78280051f72160c45690ed06490c8e1fc83231e8d0c961fb85768647161c2c18005115a0fdc06b857701ae161c10385791aca0fdc04180050b06005c2fd9125227a3adc896841b2272242449e840f081a26020afc15f19850c862ae826c862b0fcca9c430181e60ca436842fd97e62fec1ce8bf485db0bb4b1842efa49e1e1a176c587040d013e042804e84471b8411142c18b960b020ddc53f03750b6e396908685a71c1419142bd827225fa159ce8d07050ab63368532854300142e0428d8e6a2fba13fc3d513d909ee6ee871e84f30af44b542758972136a130c3bf178d0416002810484b71ce483442538536366a128c0171635091650b860d1b2508f63d09036847323645f5423591964e5c0cf88c310b508be22780068457177c9b540ed81da03a206dc04d01b507fe1d2808b056507be4c7829883d7167cac682928023109400841d38b46169c27141c184f6288a0d1c5790a6901fe00b807e83031ce4474846482e305c401580291ed905c67bc80271fad046639f8612822b1ce4474882681fb48d43f982d281bb08f49aa8006817b1194931867b0d3902de6c980dd0892229204ac7310e5a3062048ca05131e0a643e5408faa461564222406b86a6430a027c10d09ba05c41f0402d887e01fc07e89ea801b0fe403380bd005a003402783190d3e045400e404f805a00342128429017a0fd41fc804f24923e3c81c901b21720244853404f80ce020c027811900c222fa027c0670106575a006c00d1f1e013c04a808f00d600b405e83f507f2005c20f8979286e185c05b80792f5226ac32c40b7a86e14dcb628f63030202dc2dc82430d0e06364c2887a830314dc81d903f181a13542ff8674809f0034047806b017a0fd41fc9047223e45148aa8fc5009e14ec12186871dda107c2888875229a20cc218943708a10256047806b017a0fd41fc829b058e107ca1b80b70d0e33042b9886f10ee21cc3a487af10fa02548239145229a14ec0ff97cb236d025629b91f11d1640f2006c08f00d602f41fa83f9031a0604042903f227e003404a8a8900521524724418da08e447c8a28243012300a40484181811e01ac05e83f507f2406c85c8ac91c75023e1fc90c280d700b405e83f500ce0fe40c5806b1f860c34881822f22ca454c8a190710382452c20d915322be14448389143223a0ca4047915b063206046b5869f2822326a0c0d15f22ca005c18c953b1ad61a7c8b386f1081e10343649073194101ae1fc9437005a019c0c580bd00d60a6c753950506320c34863909712f6415a035c3f90c2e00b405e9313063235ac34f8c46805b0fe401684290c2e50dc20f8fe3017a0fd485c80072176429c3498431028e2bb2016c0bd07ea019c0168425083a06547f1800721822bfc34984870ee500b60169313005a01ac21680bd07ea0fe4a82933d286e56fc0ca869f0ca200dc94783b6829311f485f40b7816e4462035c02d083601aa05bd11f223a44540c4911680d70fd41178f8f2172001c86290bb0382415a016cfe3017a0fd403383f9002e01ac1928bcf030202dc27b8425084e106c0808149005a11f468688e28293591418d40b787ea02f4192806b179e005c05b8101083a4ee40a49623008d040665984410c5e18c46e940b787f2) (ReplayFast.packedGroup 6 0xf9c1f283e9019a346c144828b199623740ee82e705e6324c3b7940480eb4ddc5f187111c3d016e72c9262803701f400d833319c1006e00d805b2b8601d457c405bab7e0ddc0468d3301722ddc00d8a4500b60e0c0458d2b01aa33840f88d252b7e005c32a8589022a596a06ac0d5011b34acadf80b916ee006c522805b0706083c046811681ab5814699405b80b601f669880fd15f1016e02d841319c1016e094815b069a0efc05c8b770036291400b8af91b7e036c335807d05fe016c65d857f0736054406e8d330e72195406a833f16d504a60978d3106ee04bc6988017027204bc0948d30825f2be409784af1a3904be57c812f01fa34c2097c669025e34cc39c96ca825f1b04094cd2b1a6602e45bb808d035d02e6003801b0172338457c807502b2570a08bcce10173006cadf81170172238a08bd5c30036291457c80550072238c08b8f3506de32545dc80cd00820b2a08bd5b91a620d34be240fd896e34aa05fc2e7077502e62c480171dc65d9432c408d8036238c00b8af90cb201d4bb295c30b123b8a00dc1f3011a34cc00d808f2b7d023600d8ce115f24c64ae1835b19c2006c0688af905360234692872b03a20f2440587971002201444280bf01722dda05fc6a70e5607440a983a909d209fcbf2801303ce05ea05cc0170339006e00d808d817e196200dc017060e0e046928b7702a633841c183a500362be40e883b5133234cc2418e1104fe13a4046880b10064e143cb9235054e05e4aab810f022e04a405c81a4817f07cc07e8067017e58e40de40bf803604bc1c18ce101fa0ff40c38cff0176179400b80bf16ee34ac1d285111d5e509a097c0fd081a103c00b80a92c1a0eda07ec01b030e33fc05d85e50592080403381f319c203f461793190152570c999842d0cb613e46998b771a5656fc1d48b53025e082c64a40fd95f207cc67081d10036061c67f80fd09f213dc5bb8d331182384465d8803246a0ca4aab40fd853607cc670801b030e33fc05d8017017e4c745bb8b331a5632eca1380fd100507ce0ef820100ce03b469b8c2e837b005c05f8d5f19fe06f46708af916ee071c00d80bb0bca019c00b8d2b2b7e1cdc33486611a660ea410a883103e508566708147028a0f147a9880306ee0dac91a95c31e3632520f9cce11e22052c7f08377000a570c7eb8237025d06f600b80bf16ee357c67f8201037a34cc00d82c91a6e0e0c7b088c1197506f6359877c82e303b41c140bf83b64c8444f880d017e332a0acd5bf0cb2005c0ac830711c505662c48ee32ec901d6522805506b607546959215100e202c3db877f02b2291402a95bf0cb25d94230972b2eaa598c64a80cd00ea09320acca4519fe238c92841398e721954308833f02b21bb206dc0b3016a03345608cfe80b7291410282330536005c33c841302e2338469981d500b6036c3958cbb07920e74401911d205a3a2c29d87a710e215b42a3854509f5036e02d801702e234cc33c820504660a6c06d8b77075206f206dc05b148a075400b81711a661cac1e48803246a202c3bf80cd040a020c06d8cff0cb225b41f28061080245fc09c97a9262906f688e902d187a3a2a02dca45019a02cc1df81d5002e0d3402d815b16ee05c469983a9273636fc401866b05fe32ec3548151097505c60de8d5c82b7187c69840db816623f4977827104120b14135808501b503760ea86a90de612ec401407d86b623ccae1405b869a49cc67080171b7e2be41ad835f2b8634c433593570cc5004e13f84cb09864e12008c011000610a421280dc8023056c2e8807d06e607cc20e800502b610a400b807d0b0e17ec11994af0022004c1e9943d00ca158402d859f1d2a109445483d702e2418487789dd2049016e002821514ce005c00682b302ca2dca009c07d06d2056c1fb81f3000e1094009841700fa095c2c386f5083a0014214801700b6087410d8db107ae17147cc90250c6a0aa4860405ba9a6016c27683d7263a094c26c401380fa07cc008800502b610a42f6842506d2592c00996cd04f107ce2e6815a82c308b41bc415b8402020c20e807d06ee0dcc1b481612e7e2b742ea874500225d0c21285750cee07cc0ad800682c301f41bb820102c200720f9c3e506d90586100807d06e60ddc20e83170006194c0238083002e289c00380f9027621a447181131fc501f60038201010601f4307871d084a1ae45b4820100fa183c041871d0d72153400b83c081230a742738d3880fb0244214842500fa173406ec011032901f6048807d0402020c0028017083a000c2ea973f2c4200449b78429084a033c2858aa305324cfc8fa40cf819622ba048c07d0402020c00280170852107421280cf0122085459287c91c62004c00c8c370532037428591730c622da2067c2010106001421284290b9a00442e1807d083a033c1eb931d052609e2067c0cf0b9a0044212842900fa001413c82010106001459291f4819f1734212820101060784860838d06ea235a03ec363000a4b5c2148011084a09e41b1803925ae08040418429083a110c2e18425002217b415b8235000a06540f980cf0b7601f47308161263a3f341eb8dfc86c700e41008083083a110c11a850b084a00148fa8363000604ec74c43638886005cb9f92cf17062a8a19fc6b10d5e39bc647432984e254d2114c44d24a1023e9ab85268083))))) (q (q (q (ReplayFast.packedGroup 6 0x140f683f5087e54e465988fb055a011a01bd505000a0fe40f683f50816102401b80471ece57fa01bccc5006e237206ac14505b902fe00b843303c608b2034d7b300d1012ea8992a50639007e0028333036a0f341e59273107235bc3828709034e06ac00f830d0726012c0c5801d1d4a001c1668a048097590c148401f800a0f2c0d581a9034e0f343828333036a53f400b81dd017e0be41ca82fb01aa0a3c00f83f3009503564908206817f077419981b5000a0f3438383cb03520d246b780d9066606d400283cd0e0e0f2c0d4834903ba52d4bcf80bf060a2b740538ea5093e30e205fc333000a20e49398b95003a3a94aeb40b9a9722df432b407180e2142a04bc3830892304c6128a9e8117005c12f4083802e1cecb588466809f013c185808b0b02098c04180170d2a025c29783df0366011c15e8164812f005c29a862f0c561f940d88de08117020c0278695012e162c2a8808b2bc23b22046c08d13ad022e34a80971bbe022c1bd40978106013c18580170d2a00442bc82d30726069c0d88a3f1259023652e84b714c5020e027830b0d2a09642aa808d255a094413e80c4809f1a540418259255a013c046c2590d2a4ab4046837b06162354023408d84b200441b385092501020e34a80830172020c1b986950117005c04b80468107022c18b80830d2a4afc05f808d0b62034e2b28fe2817f163495f808b062e0c2c00280830d2a00446c886c1008e4e641bd8233017e0a6c0698f091fa6087c7f740d3828a3c5c7a2802b0ea902feaeb83ad1ac21592045c30b01061a5404580bf2cae0014008834d0ac6011cade939906f6161cadf80d3023a34dc09a9619010a09c458688db0bbe506c97d89bb139607044ea85111e25034eaeb96c51d02168ca5293f9281603e400340bf81161a5405cc3731bbe179c3a18466816b14bc2048a2681171a54045804706e6005c34a80979ece025c32b94b90b2e432c24f4097802e244c6a0925881170c5c18580830d2a022c046c0170d2a244c2c0855313e5022ea5c88f51fc60fcc0a486368113001400882c681070c5c1fc8b610106109c05580a121260644044869500060314562408987e60c5c185869504b2000c02594b90ea5020e18b83f3002e1a5490994b903b2011a03ec0110ec2031203ac00b012501c607c83611429004e009800300e1004e038816b002632e400d833319be1cd452181d51a5e404c35486f3101620143bf882b110a2bdc03e819f02ae0554691808309f2022c044863f303e10ec36985ad09ea01d442a948501be1ddc0108096811700441bb8075279a2f62044d7d12bde4dd41fe91af19f9020e3798805110a1aa439a808501061ee499b863f19fa01545ec858926ea0ddc647407d8666337c5218013197234bc3798805110a200c3f986a9202601c400d946505ce01f4041863f03ba062c021831c8107607c0558c2c80fb004c65c8d2f0666404c66f8a430de6200c3f9946505ce201c3c980710cf2006c041810d01122bdc8c18d9719261dbc03e812b1f5a608c1bb8bd8811332e435486f310061fcc1c5827128ca201444292351016200439a81d51326265c26e85c928fe498490c8c2d0b5a16bc311864909f20b144488961040a46ec2ec87a317b21f5410688b68107337c52186f310061fcca3282e7100a2214354801b032a137418f926080eb231c48240718666337c00d80131972290c5ba92f310061fcc405879702a232940ea801700e234bca3382e700ea1ee4bf2817d02ee33f469184dd021a101c0ee865122e61aea03acb75002632e41998cdf0036290c97988030fe601c4697946705ce4e3413886a9100a221465281d5002e021476c8c2d01061b543e1843b09ba0f5c67e863f00ea101c18e8199040a324c690844717b2343c06640839db230b40428b75002632e41998cdf00364bcc40187f300e234bc9cf938c80eb2dd497988030fe634bc9c6827128ce2014442815103aa19e41bb836b000a4ae403a8bd919262bdc69183d70396015417586d70222526478f407d83aa0ebc649876f02562324069814c80eb200c91a880b0efe201c3f1834d06ee0dac5ec8c9315ee04ac02a833704524222038c33319be006c0098cb914862dd497988030fe6202c3cb8151194a1cd400b865500e230b476c89690f72137467e80752eae16b40c087c50bee033203ac01b0d4a066c2f1940f019901c632a81510ba65cec67584dd0d4a4b0c05f838880270ccc03a80131a5e195435a860719d5004e5ba8a4319be006c9cd88050f8e004c61685b50db207fc1948d2280272dd49cd8809111220144428803246a202c41588010efe1e5c1d486c106fa1cd40ea83af13260a6c04595351a460f5c27f815304fe132cbf280130dae1a9c84797e100e203d40448183104501d657b83331486337c00b801b02ba56d40018d2f00ea0e9c616808327be22f403e8803246a022c05593772fae0b143878705000a0c3c34d407d9ef60a343b782ff17b101d61998a4319be075400d930f00ea33f405a83331486337c0ea801b261e2024444880b10561dfc0b58af70e6a19e403a88e319fa252c9ac80df0bba1f0c763843517b201bc010860b0b5a14dc77683770c9a21d469787750b6a025a03ac803246a290c00b807d185a01d4045c27104fa4974066407d900648d440387e3053601d413881c324ba) (q (ReplayFast.packedGroup 6 0x5860339625038209941a1830f0159057e03381c111e6005c074817d013a25c40f483fa82ab02740d040d580ce02fc79b81c110720114119800707ee034405b82010cf21624861917b08ae006a05fc839008a34dc1c28d7101aa055405f859b105105560aa88391a6e2cd20aac04501aa070441c8d37070a005c0aa870f0e0a1af4720869b07ce23720aacd3710720e140af804501aa05540968067208a34dc171415f9a6e019c29787e505f6069c915958c82ab005c69b8711087217bc2fb958d05f6345a06ac8391a6e0e1406a80672cd221140e1841f0e224ba206acd37107235c41c280d505e602fe0b0815f0756055405f40d5838220e469b8385002e019c95e93d90fca0e4cc0987110d7a51e49fc40b9800e0fdc5ac404583b64af40c78047008a109c100806707e6589425093b9017101160c7804711de12340ed92bd084e080402283191fc2070411983f72b7e06f40d78335090e03520c7d2bd040201140ed83191fc20c3c0f688390382001c03383f70b12357493186512c2e4c9420f83fb01c6345c2d58391031e23745a583eb22f219620edc06701d207040228e2f008e080469b81ed00ce0fdc05383252bae0fb4004864f083e109c6b195bf1f0e0f5c19a418f9a6e063c53341158b120702022c067038209bc2c48067038209bc132855501d258bc9ec962507e6011c2509411093a19b408a81db083e109c45484752cd601120f3cb21074a2eea0f1c0c300ce485a0ecc3f703a303b480041cba186091c79b41c19a6e32f20dec00700ce3d542ff8f56836344a42ff912a835f001c224972f11a65c6a031cde3162e018c69a41a581ba570a0cfc4791c35067670a85ff0f521e9c43e8871049d020e00b803d1a92020c744419b86b64b520cbc51f1d9506461ce8fe2812f001c1fb80971885063e00383f7153e044cb7d409987ee001c80088ef0131058600383f70706058454f866706a2304a0c0d0f521ee1b2487741658bfe15cc29b8d7a82c330042248bfe82ab001c1fb844902a9057e003859502be112453884b316c9057e0c08b5c82af0e541c7830f191d05262048d168277107c096411b8c5e052200ec03d04020072075c03d2699037601e861681b3051424486850c0622643de87650571033e35486fe818f059421e4091840200f400e8006807b00443078f31085210942e885cd083a170c00b8011007a031c98e8037001a02444568385266a460c0af86b72d0902460088bce807b08d4067803d006e055c20e83f52f0e183c00384250b9a0fdc00882ef01224612067c5d100222cc2063c5d10022047c01ec5c3002e004457985870ba2170c2e683f7002e004437a826d1d0a0bb421283fb046a00f420e80471b5e2c2c1f28007048a0b7c48490b0817f3364648835115e102461778e65048a493c06e401da6ae033c008801d0ce60fcc2c481611b950076067801d02c20fd49ab8011023e004404880cf003a50e40b0401d803a1c2438b80110d42372a048c01d019e171c9ab8011006e0644048801707f6155c48982e481234d5c00b8011017e0d148b9401d819e171c9ab841d002e004400e8037040e024422180cb0be6469c0638535036606ac109832081230364067401d819e171c212842926ae107400b8011003a046c07581e304460c441168599000619547b388e3140a04e476b800d10d204ec04897bf23f104e61358d948237033c2e38011002e065a00ec0cf083a00748d380d98b8e005c08d8dca803b066c06785c7084a10a420e8017036606e40c792f72c8a00741fa849d0236011a00ec5c7002e004406c852b0b3216a400e40d98022005c29a85f311c603e40398fe101b209bc503835b0a1503660d58011079d033e067842526ae2b742ea97352c42107400b8011033a032c05a843f076638641fa83f3033e5d0c0d0813906320c3c06c419fa5ce011a0cec42526ae238c4d18a0510d20eacbf840cfa6ae27842ea97352c4210a4212841d002e4cd40678a0515460a8a067c0cb019e0ecc665419b80220c6a0abc0110c1e4d5c19194af2ec20fd42e694b902ad0666868957920c906460f697732cb617520c3cf4720ce4a5c11d8313216d061602783190149060e2a083c2808350ec0204181968a0d4453b417d84da001413440fd81fa09a20bdc04f104905e600290b482d72e5c2da8bec82b740a487c90f50b4a3fba0acc629131a12cc5824157808e364425c871a812b1cd404a8c1a82ab2c5469984b31aa5052607f891f08e504e61fa87df007a157c9658443046100f601e9678825f09bc11c41298e9256c208bc53f040501b603693e92af504569ec922b0e2503f6033859d009e099207ac3f707062e241d28cf481bf0d6c74940db940e48442854037a62600da06ccdd31fed00de06c800d006e0bb4033818b083e001c00283f903da0fd408080db00ce00dc0c5841f03da03641fa810105da372c00340d9806e0bb4033818b040e00141fc84271c5e20d4140403787f2001406c869f01be00dc033841d0c2e0b9206fc20700ca0fd41fc803700ce001ca82800503da0364717924f05ca1e1c30b94af0dea36a42e6823505ee36bc12280dd89be42c206cc3f9006e019c0038005001a036479880db9d865f1429640d9806e019c0038dcb001a0c3c103800507f2185c37a8da90b9a22b40c281eb07225f3c2d84037806e) (ReplayFast.packedGroup 6 0x52e41f9800711ae029c93380a505a6122408c410387e60a0424d85e70e0e119a01ec5870af21c0c01c8007007a0fcc08182810402126c143841103fd040e1f994b92cd6029c11286051c260464933808d05a6190405d84b302050b4e169817c818b00f40628616816b02d406e41a3ae56011a05ac03d05d217ac023849708a615bc05a81a282374fc400c83c6807700ec00340c785ae475200bc017023501ce00b80c6801300240394139801204e2046c00901190b4e0048db4816b005c05a40db8012036a038c00900e1004e004801280b7005c02d42cd80120b92165c017070d09160048244857b0024296402d802e00b2080c0170201068e00b81a28563005c15842b9802e3b8a15bc0170bad0ace00486f6854f005c57442a3802e48c214ec0170cc509de00482768527005c6654291802e289a147c0171241016600b8058851b0024551418b8012062a145c0090f3d0a2600b84a28503005c38d427980124c32139c01724f1099600484cc84c700244ec425f8012281a12bc0171b5d094e00b8e1e84a3002478c424f8012292a126c017111903e600480f8846f00242524231802e3d9a116c009172908a60048646844b005c6a74223801228c210fc0091465086e00b8cb2842b002449e42118012276a107c009134508360049006841700247e54201802e26aa0ffc017105d07e600488e283e7005c6d841f1801247120f6c0090a1501de004807683d7002450f41e9802e26020f3c0171115078e004980483c3002450241df802e5ea20edc0172d09076600b975a83a3005caff41c7802e25c20e0c009239506f60048a14835f002430e41a1801247220c7c017233105f600489ca82f700244e94177801227c20b8c009141105ae00489be82c30024501415f801228320acc0091401055600489c4829300244ff413f8012284a09dc009146d04b60048a38824300244e441158012275a081c00914b503f60048a4881eb002451440ed801228b2074c009137903960048a1881ab00244e040d180122742060c009138502ee00489d4817300244dd40ad8012297a054c0091435027600489c6813300245154067801228ba022c00914b901064e78009860e019c022800906e60102033c04500ce08440044041808a00241bb804500ce0024412830b00ce01140048825257a02a420f800501fa4f64b12809d02f600441fb8edb07f6110c7e68e8307be02e408140098012019c020809b008a013c0564041808a0264020837b01760ce40608baf002e089403393d912ad0306022809900820dec05d800500124af406880c10152500c05c40d1808a0ce40339625002e0fdc09040c3809e029a060c0671d3102ee060806727b25894022809900820dec95e8e9701524dc2020d2bd01524af400480bb1ac6010205dc04506d6019c02780b7a69e0a62020c099257a002405b8d71070a01141b580050022001c03380bb05325b3c4b987b300821b2c07a85ff08920d4c61340bb80ce4f643f28017008a1a5c3478e59117a0d2c1ca40b7808a0dac002806711ee3a643d9804f0649026695e842700ce0114002809900122d9c0228067245a02dc1b39280816f4af404c8009008a0014033842723e902669e0806703be011400880ed257a02ec04c80b681774af405489ee813302640f184dd00ce48b495e80a91ec2019c91692bd010a02a45528c2117f2245c60581c7076a02ec79b8145027e0d540bb409980ce077c9e09345008a019c0ef92bd00220fdc0548171008a4af4054806703be004404c80ed14cd02660038449008a019c0ef801109de03b46134009a57a02a400481df0185002600383f72b864af4054809920020344590800900ce4f6420f84270cb638e45f290c081a35c2c22481e681334af400489910275002695e80a901320fdcae18085008a00440038bed16522e745e48449001207c45e98be72d4a0f940ac40998d82078404c40c3818610bc06a40c383be0114008800700ce076204cd2bd008a0044003806707ee034403c809903be48b469b88a72c9a04b40e84099a57a02a404c83f72b86001c022834d257a021406882712cae1b041c680e5089217fc061409987ee570c0038045069a4af404280d104e2595c360838d01ca112403c87270022026458f8b8f1776490c004850d080e2f0204cd2bd010a01141a69215100a27d404c40e58d822f0c5cb816b244e22aa06ac0450022019cb1293d901da14c45c840d1808a4af41fb80070152001400880d12d8a4002068c8ef0a1d030e360838d2cae0fdcae18045069a02646748bbf11de2eea05fc64108d902de0548a66812f0ff42644045860e01140728096808b080405f80c31072011400383f71aba02da061c1c11072011400383f70b1202de05b899126e6011a05fc0c30cf2035421780bf038208cc08a90c301a2055400340c38292035405f81c11072005c0228d3700ce381c0be80c304aa03a49ec906d20f6502c36e81610be1030e02281c1018650e4a1d40c39072019c0748d370402381c061815e82fb20e4003820107ee341a0b0c27303f1052606a80e5802e070403380e52ba20524808415fa1ba5b12068c00701a211542b940d5812e03520aac20122f5025e02281c100ce057c07480970cd64e9c0aa409780ce4f6407481c111e620e400b8d37012e02744b8820102c209541a095a92d89))) (q (ReplayFast.packedGroup 6 0x540c5831921f21a7c02981a0802f013401a801704de42d48148169004a5b3c87a801510261a1c255878120ca08e486880490f66548cb0b866b0235005e00b8e81002a0c5c87c80171f3a40a40128035009a5b3c87a91fd0f5a1dd40298075165d005e00a8035205205a4012804d2d9e43d4213841f00ba42d4137881309560f5483290d1002e092202ec015006a001c21390f1083e436c814804d2d9e43d402e91fd0f4a1eac3d38749106e21b44388d7521a201cc87c8681090a22c48d84073a1b643c400a8017061243ac0cf90a280bb010c0c5829b035e5b1201ac3f321a2001c01a842708363e7402990db004220b40b6806f04661db4049829b1a2500d6878803d000e0fcc00a8023006a07e408c848521f100d607f83f300fe101c2048315014a54ea011c0070a2243448758479091e00f468d936703f1005600a800500e60314814805d2d9e43d47f78f45004621843d687bd0eca1fdc02f803510a501ce0628fef028a3d1202ecfef018a3d140a2803d00ba43c47f78015009e43e473d8563069a03147a2890120ca122412c841b131e097202ec03d1fde005402790f91cf603147a2848b027a2404003823320ca144400992ac802b42d47f780c51e8a008c02e906504764c443af87a7002a40a469e829b03f500560628f451fde42d402e9065047600cc0a1801521ea09b4343854b07aa085c03e4015802a0fcc868405d802a434402480c51fde3d1485a814307e643d4123800700ba40a413780870a0a113c547405da16a43d434380c51e8a091c7f7814300ba1a7c7619263016a014c074820500e64314be28138816b001c20f842704ae43c4288814e80bb03147a28fef15f602ec01ac4870e2a014a00acfef018a3d1485a8143004600d400a90292a2a090428d851702d239ec02e87f7136e0a6c3ae90eb1a7a1d243178555293e464c24695332e82041c206865b067609d200ac03d01ba43d41ed80c51fde3d1485a8143000e0054119823b20ca06d407c943b19b609ca00ac03d01ba43d40628f45006a0f6c7f790b502861fdc3ae8749002a527c904854320ca09540da88e11519005601e80c51e8a00d47f787f70ec6211c3c4875d000e037487a83db216a050c246848f21d6005487c84890d0a036425f91d1053e13bc07890f101f2106c03f4015807a42d40628f451fde18bca9992a5002a428c180906504aa155499c81b505b202d206ec3db1c4203167f783f921ea0fd4868854901ba42d40628037205103767f7803907f243d41fa90d10466333c91d902920ca00ac07580dd10c25764253881881d700e41fc8233199e0c2c0ad40dd9fde333c814802b2476419401c83f921ea0fd4868823321462184aec980902521e92062c02b01071a1ca74407d861e428a01ec0dd007a03140758b31007b01f42c18175007901f6041807c81870014158408381ba030c0414139851607ac0ac839d02c1020e04185832c61020e04180dd007b00f402340e5840a5e7c5e740a1815603e40508139031a5da412f81f916621de425981a506a2039464596b4831b04e407c818d034b0514040418d83fe07ba09cc0f9056602acbb481391989061603c92a1294904e612f807b1fc23f8c0ff8655057901ee18b807b02330fcc1fc81f901f212cc25482b30afa16240f6818511c2046203dc1f901f212cc25482b324c6038418c865100f6046632c9541049d01ee04893f3080219c40d4818f07ea464c208813900f62a6a070d513292259ac11284f907d6500408c400f855205bc6c3800f01c106261ec95cb1261029611881d081033cd401b8f35014a001c0c4818d083e063401c83f500ca106c80c823307f206947db8faf1f6a17fc71a808110e5069611981bf0349063604881b1085a19e41fc83f5031a011c6e384f70ca6086caf294af037506c61fc80dd084e19e41fc809107ea011cadc85ff03620cd48918511086227e403f829108d6125a0ddc2b301f106361fc8b2d0402369c5c641899e6a00e479a80a503120fe41199019031a44a40df8fb100ca03741fa83f9012206c4adf869f0caa585c9318427087e095c1469126831b3cd4052841f031a406411983f9083601940d28939037e21cc7da808190fa06ec7c1808103be037400d41df890e11e47f081df1f6506961fc90b2831b0fe44cd418987f202442c98189047a40d429b83f507fa37a4817854907ba15ac40f886f08061d24005889c831300341fa83f921660624854400d85560032093c5ff031a47ca052c0912169021e137870b034901b6277925510b622143ca88590fe6218c227872907625e8ca33815124ae1aa43fd80870da6188c09380a500da2322058c6550e725702036c0b100d9076632a87390dd2076412d42d38caa024466e81d92de105962c981648397072c85340cf8746033a04ac5fb012908d611a941e85970dc416542b1846a0b1a143c0111311064e0088f0680a3009c02840198032064a121c243072d0a063b88384841714bc1584201ad7236720ffc1bd06be03e20f7d27304bd04c60fc81ef0415039604c80e506a2034207ac0f5089e337a08cc66903a100ee01d8fec817f1c9405f41038c5a1af48c940c9a87607b205ac1310c721f3c335891a814b0ed40598468807b161c59885870192370438180b5000e00f44568244807b00f47f086a30b0e032466687030206) (q (ReplayFast.packedGroup 6 0x5e7c753812701fa056e0ad812881fb06b4b2395e30cde06cc045405d81223a02022d6c5035e3a02018c2b7253100be022800300623554117802e80630d3402280910006513c02e803119e21cd41ad835117da3274165866b11e6332414e8c73188a5de491b940680bb000c07e834d289e0114117805c81fb0d6c02280070006046422781530b120ae4bb280dc808b000c02284b301f9052609e8149089e2fe20b0c707038d01c603880091fc102860788006807b00f4050407b807a01ea0adc03d03fd032601e80c882b300f42c54009807a002200fc03d003d01c601e8070803700f400d4013807a004a0a9c03d2b85053e01e832c827b00f41c14139807a0af2098c03d0e1904be01e81b4825b00f413d4129807a097a093c03d04a103e601e80f8823f00f4130411b807a24aa08cc03d041d042e01e8596820f00f40fc40ff807a07b207bc03d114903c601e81e081db00f46ef40eb807a56fa06ec03d0cb1036e01e8c2281b300f4adc40d7807a0702065c03d0379031601e8744816b00f40bd40ad807a2ada054c03d1919028e01e812c812700f45894087807a3262042c03d01d9020e01e8cf280ff00f4676407d807a29e203ac03d015101ce01e8c6e80df00f4570405f807a2c5202ec03d19e900c601e8d52805f00f46ab401d9f360044000853700163e7c48c8489006e3dcc00e8f8b2926226c3d789af24760a6200ec00b1f3600f401b8011000e0a1c00e8e810705002e7b5805d1f363be42438f99083602447c9800100163e343438247067a049c49c816510ee1d6c7c783a706c9002e7cd8091000214dc2438f9908363e4c2448f9f1df2368c002830b1ee646cc7c580f31c2a5d1c3d287ad0f5220443b2887d0fee017c005802f00620724bcd8153095a134c45c91f280bb00f402e4053800a00d2028c0511f3212040378ef900a63e6c1f980071f2214444204053807a01447cc848100a501be01e83f900bb3e6c029c007003a006a028c03d021a0244000847d0036106c19e85ff1f360fe47b59563020200f41f98f9b003a11f400d404b806a0014813804b002e3e6c87b8035002200048f280530f5621b420d830921de06dc850404b802e00d40088001287e409c7cd90f71fda39dc44b848900a61eb4028804a80a729bc86c401980fe082ca1d85f30031010e87b86cb2185005e01e8007002e00d400884271ac622c41074017806a004400b84271161005e213803d000e00d400280110002107c00b8835003604c400e8233204e43dc49390c2802f17cc06581f3000e00d4002801100023ba4021801707ea014c1eb90251e8247d40ce90ee80a700443784035805a00d41fa841f084e00f4003924f0d3e0b3413b8017106900b6927869f006a02441fa802d085a00f400381bd0416102c0528046805b00f401a80070d3e493c01681f50122013404083f5083606f4a1d821b1526082ca9c81f70426268201ac02d03ea00d2025c41b21dd00d634f924f0069007600e803f8bfe0002016c02d000e007400085ff007e00dc025803d1e8e1a7c92780ad00a6062c876404b807a00fc01b8007005a007400085ff0d3e493c056805303160b7c00d84850b8a106c02580d7048e3e4c0b286cb1f1d012e01b804b1df1014e01e8b3f1625012e01e8037003a00042ff801b09123c241868f331e6e188c36591eb1b7a2e9a01fc03d000e00b400e80010bfe021c80c902b0d061a7c1fa803f204a121400d403f807a40748158007007e006c23d9023083603fc80f807f0862345201fc03d20563f4c244801a806b1c2c097402da04e00dc85990f70d3e00b4119811f004600d47cd402d806e3d0c85990f7012200b4213818b030203647f6402d806e3d0c859869f21ee00b47cd40359e8600b656681a080530afc011c029006a00fc01180052f3e081418782bb0146109c85382d300064ee4860907711c9008e20f803d05360aec15a8029006a00fc102800700060b4c016830f000a5e7c025818b0146109c01193b902e641dc131834f11e1012e0c58fdd1fbe3f841bf8007007a036c2178823083e3f9a024c03d1846599c2278210807f109c20f8029061e00d415d8001056a062c14d80ab007e042c7f1403f807a001c01186cf07ae083c2f980cb03e5008e01e8feb004610bc0044035807a00d400d80290576062c20f80ab084e001c10681f902020fcc01d8173007d00d601e801b00520aec0c5841f000e50dc0fc83f3020100b618792ba805302ac01e82b5057600a400d802d084e001c45880fd089e34ba016c03d0036000404286f12c360b4c26e8421000e083413b81f90c024bc421f91a704f206cc0d5927b24b203d4257907507ca32d2014c18b1d61008e1f78b26802f01fc07f802c8003005c7a2800107ea4342000c0171e8a0fe487a83db000243e401a90290046106c213800721b63e74218802900de090c85a8039247608cc0cc8e8109f9008e01e80171e8a0fe487a800121f21a048788485004609dc0034023a5721a7a000c0171e8a0fd40008049004643c2024c00121d6005c7a283f921ea00541fa90d10a9200d481481e50836109c18890db1f3a428c014806f01ee0624832923b010642d2000c0171e8a0fe487a801507ea43442a48035205205a418b804b216a38b424686871dda0004aec4035802e00dc7a24017802e05e400b8035069a) (ReplayFast.packedGroup 6 0x5642a8806b07f220c48de82df042901b6048801900d60b1c097806707f25fda00dc091003201ac163812f00ce0fe4bfb8091003201ac03391d724e603141fc83f30262006c085870f07c60b7c601808d09f23a4a00cc06b0046019c1f98091014e109c20f82bf003201b418d807b000d01b6a598ec1277249ba033c04f00d6019c036804f00d6029c143406d809e0772035c3f3000e002c0789539041607a445f40678626004405382c680c30b3caab82d10166177c051405d883642aa020c02f000d006e023834d0016247445991e305ea56cc04891dd282237041f682a3058e0c340828195232e133c5b640138026010400d84b300dd0106009822f000e021400980f50966009a009c0130252001a009c0990082004c02a8ade8027002c60b805d011e33c403081e30132010400984f115be044c0338c810bea04ac0a687910f1e329c91a87e1066e4fac62d406789525cac67340618132010456f805500c2019c04085f52e563762033c0610016305c5ae8dd900ba11840f3808880c3002c60b8b5d00fe017404c8adf039e010402a812919a64944397877b07b61e4c6ec941100c217d4092937b2629017e099813705460a5a02ec00700ba020c03f84b700dd017602e844f00ce12dc013405d813233bc02081291d6a2b7c02a84af0102339cb95837a80af0544393844f09de015a020c15302ee08bc5e1403d8ace1944062402780be017404e8027008200f405c806b05a60452035c0910d8209fcbf284ff0ab5017e05d80d1096205f202ec0d102fa12c402f402780ba009c05a80d101f2101c0be84b1046e011405d402781a201ac08a806d004e05f2038d39710b622143ca88590fe613bc35483a328ce4b041de926080db00f405c86990139009e199806b022a00f405c939710ba222442d88850122009c06a80b501760b6c06780e902aa08141b981350d7e34fc94c82c72dea0be48d480e280d7034404886b3016205f425880ba80a713dc04880f927fe014a013c17d004e04543598091016202ec25880d0804f0344013932301f1009e01e80b90d32027401e80b9272e216c442879510b21fcc277822905924e440aa81cd264e1fec96094672af61f04035802701e61e2a035c03d0172033c02fc333017500f6001811500be00f40be405f801649cc0b580ab01850176005816a807b02d402f809d01a213ac97f942701f2202c258823700ba200405d803d0081017e04e83af016a1c9c1d3839d02d6055404880d104ca13ac035805f01f2048428a8edd0bba35f442c834d20121b1491a83990ac619f405d806d04e209f4aab80d480db05740ab82c480bf0344275805f013a0e740aa95b5011501ae04e83a7015605aa02fc09d074e05ac05581ab015e0994068809d073a05541d780b50e4e34ec0bf80d5049a177c07c851525ea3b7442c86c5069a48d41cc82d504120cac41480c080bb13e46af405780ae043c197405b84ce00dc1364057a4aa216c3ca81d700da04449604053880e4cac41384f729ee058c6af9532808b11840dc931a807b118424b83e50372116404b8440805300a4161401fa966007a019c04d010100be005803f0279007e0b0960e801b01c408340098012041a005c091001600bc000800d0b6a00cc00f96c500f20a6c07580dd0676063c156863303b500be005801f2d8a0a6c01c802f035e0614880402f800200342da80eb2572002c14d801f2d8a06bc01c8065005e01e48d48001001a16d47559273007a086407b831b0212575406e403da81600f4003402f8016007cb628079052500360178001001a002c00f802f007208cc000841f07ea0fe480f8007203a32a4035402f8066002c00f96c501fa0a6c017804f0a0d00be029803301fa007c02283171d5649cc81c826f0c1200bc54a4053800203f400f806b075a014c78b814507c2017a029c00101fa0aac069943700bd01461fc8016808b011400fc01f0316002a00fc01f006705a4005401f81fa007c14d800501223a9c7548207006e038a00fc09100660d3400f80348067000400580fd00663f8c0a38165090e0d5a019c34d003e002c00082a500a249cc01981f100ad0146005829b069a0004028950501fa0c3c0298057035e0a6c880940b0272001a02bc147198d014e07e829b074227f414a805b07c5014600082a505360d3400f800b040e03f41878b3f06ba00cc02983a113fa087466a403381fa0d3414d97c524e6053c0f886872101007e1a6800100160a6c150805729fa08cc2c08b3f01fa007c187803300a649cc6b7807700a2604c1cf83ab15ad014e14d83a113fa040c14a40339fc6415c79b909700660c043ae87f6803f029c005c05d006e0244005805d01fa0a6c0298005054216241f98ea51d4e007c00381c3048a504410a8063125e0e9c6c740538016014c02e400b80ba002c18c8f69012200041578fe280170174005814701220014753400b82ea002c07e82af02da00dc6c7405194fa16d403e400b81fa0a6c0488e81000a2cc401b800b1d4a05e40288f9708b652e20bcc0911d0200147c68147000203f47cf848902c905d6048800082db04542da80b482cb2bf42da801a81fb05b407e816501225b0c0b6800503b25e7c001829b045a06bc129800702b63aa20b6c0910006011614d804482d3029c00b4165884e017407ec0911d4a0b4c003829b000a)))) (q (q (ReplayFast.packedGroup 6 0xbc8bd849521b1006e0fa80250036003c0288015009e47b48d98e9900163bcc00081170f5a1ef409e8007007601940e9401b801a00940078051002a07d48f6897300163bcc00081170f5621b409e81b723ea106c0364015802a0c5c0fa8169058d0056012800f03ba013c14c801500360d9c3d9805107f5006e012800f00a2077402781f523da0a6410496cf005209c400580150026006c1be96970062548c1dc802b01e6045c3d280ef05e2148c31286271aa21cd426b401b802a004c0fa8051004a003c0ee804f1d320a640148271058e02aca59834d12de00b410880db03aa131439a941b10162024018877f11120cc400d943b0f660dac47a811b1ced00b600a8013004a003c0ee804f03ea0a640148271058e02ac1a686550ca6595c08f8803246a00b4238837a805b08240189523059e01840578444804b00cc00ac01503ea0144006826e802b00540088000802b005418b81690022003400a831703ea01441348193008200760068043009500560088015003a0094028800d1e85009629f801d00a200942138f37083e00b47a0402583ea003402882690326019a00ec011002a0094119800d003a109c005800f1fda428487784870b1d00960058233004a07ec3d687bd03ea003402882690326019c8618025001a003c7f690a100ca3e6a033c011008100760058233004a07ec3d38871003a001a016c2330556039c3d4887d001e014436787571e1a3d2c0b9802c80cb051411f402d890e492a00ec2330bfe065c6d9400f803a00b40b4801d001e00b61858064801f0034016800b001a01440fa80110612060c77982030f5a1dd4007401d801a01440fa826f0616005c00681f500a209bc008800b04660c2c0c181fd0f5a1dd4184800f801600440fa82c7027a00340c18051286e00ec003801d001e05140e9406580a207d4019805f801a1c2a028c051001601ac00683f5117e575c95c8cc524c60384200405180d607d402f831700a2047202fc06b159e00cc9ab942103ea0194b35803d000e017c113804680bf07d40358acf0066019401e804d0102056c0d18126807b4d5ca10800d011e104c717961724c6016c09196432d6600f403380fb00520e4c02f406b80d6002c03792b92bad01be567803300d60044a1083f525720034037841f002e0404004c0070012032c01d80d880df07d408e406d800e00440c1800b007600fc015801d299a4362035c06b01220134040800d001604f401d8147000e009c005813d089e2a92035c3f5009a0204567803300d603947668127000d01ae5678033012250840fa800d23560fd40268081006a104cb0b806700d6001c07c812900120d4401d808700ea112c054406b9d9e0b1a033c77904420b04625405f818e4d9202bcd9129720a22029c00d006600e404d4045853200ce00380ff11ae01142874031806601ac02988db082600c4019806f156100ce03c806b00a600c462d80710826015c0488029050a2ad41b985012372081462881a706b200cc3f280768063017c018808c80bf00c4033805791b631c2018c07300f60b4c03580530b12002c066805f00ae113c036979909d63b741a69263096601fc5348031040a56949bb82f9255e0fec7e6826a80db0b4c036805f956a01ac0298377019a0b4c048800b18e62fe4102807d021a044c0d28b3d06a2050c628866b02824e9c02f809f012e0b8498b839d1e6d01f6066807d095231b203ec06b00a6002c5fc820505a631cc2c4897506ee01f41a88c510282478c04b8311032101f62c4897506ee00cc7f0826b062225dc1fd407b810a04fa039c0ad00de01ca02bc05700db01bc55d405780fa01b40388097010a01ec4a4894d16720e8c02b8ab080f701ec041408580de009a041c39d26bd01f603e807105fa2fec0a4808325fe01ee27580cc80e3025c03d8085157601c4046c8db156901c60358053015a009c9ea9769156a07140388a68810b023455a407b80f602640428c728133026446d407b80f601ac02980a3013a2cf2051c0970d5205441d1809911b631c405f80cc81331d0404c409d8826236a04cc06b2c1e014a04bcaaf00de315a046c2d311b50216035960500a5020e0058bf480ff002c54b407d812201aca10805280f701acbdd805280ef0a3c1374045808a102c03b406b846601aa03cc00b17f101de1f2820b014901c6227807080df12cc066406d819a12cc056406b80a600e4006809a80cf12d40664053974603342598a8080371efc0b3401991ea0a040cd8210801b019c0358091001a15f400c86910d1600a405e8665054d0066006857d00d6019cbe8801b0606390c1fc8589066602440148283050a2f3412982ad0031006e035809107e6006c371802880370fe4033800d0b120ccc1f9801305a6024400d8007003203fc08c80f900022cfc666835b0e7a061a00dc01305a6024400380c901f2041c1ad801b1e6a12cc02a813b043e31f200dc0c9023203e420d80de8033004c00380ff01f2041c0cd824e801b006c048801900d60b1c097806707f20034bfb80672f3e0fcc1fc8159021615440378007167e014c601400d8036006403383f900da05647648077001a001c59f802724ce4b246c7868521d100361e581ab1cd2003400340778122006403582c700da03b400d812f00ce0c3403783cd079635bcb2187051dc901be033830d025a) (q (ReplayFast.packedGroup 4 0xc200bc00300024d5c014808f20720b1c00d831b006602acbb592af0092001a001c001003a4ae41b58377016d000600b804f040a000c007802b0d0e005c1a680090412013c137804d26ae000411994212cd65acc012802f00420c9c8f18ead042a24bc3eb88710ae624e41154021a6ae0084000402b8006005c1a6804f26ae0814137804d069a00241048001001e0104343814715c6024c05d85df0bfe4daa00bc003069a00249ab8001002e003c81c8033008600861f080f6802f46f402580288013016c0224003800600ac0048319006900260018fe10056008c7c6829b26ae000404090a702de0084859800921621b3c125800680130004859853700ba29d481940038076000c9ab8089002e107c18b865300120a44023403ba6ae0004002801701123644a5c84272966006c02c803b0d9e018a00bc005002e0472027c2c900a500c6bd7803080970414018404391e600c2007c00f204d01060078fd28077003c812402f801e405a016c00f1e2d00ae0079018804b003c811401d86ee00ca00dc00f203500561b98032801f0244007805103ea017c012400f8016005409e80010036009400683170016003c02881f523da25cc3118e990d9605a400e904d0ad244c200dc00d004a006c00a8001001604f402881f5084e107c003803b23ea) (ReplayFast.packedGroup 3 0x2c55482230cba035c0a5919480070004b0b800b117e5d940504001801a0004004800324e5002600b8009002600042098068802f004c004800100d2583c3838831008d004e001800126ae002401b8035063618c41998029079a00e4383801f255e366402340098002000c9ab80290026000c000803320720f3438383cb03520024199979f002e0c3c1a387b300ae011a00bc0030069004ebfe8234800700041b38373002a00e405b400180024d5c00980030d3e0c6481c91d300665ecc01e40138002000c34f8651002e00dc01182050066072c59f8013243e022c07c8006802708140098023006e4d5c0478019009e))) (q (ReplayFast.packedGroup 2 0xc0008b308037000409e40198002575a00bc00102e1004e000815e801300045524003801a000400180050022002c09e800f000f00fc0034003801a0004005813d012229d4000805b0412002c09e8003012a088c70380430bbe22dc3e892350efe221c0048c430002002c09e85df089e1a1c30540098002) (q (ReplayFast.packedGroup 1 0x14be240038002000c005800706e6005401c802d00aa08bc00440078002002cbe280188007002c00d4001801a002c00d8001000a003c00880068003) (ReplayFast.packedGroup 0 0x58003002e009c00084b70025000619980008007002c00c80010006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38041 : (runProg 6 (evenMask 217) (s38041,get4 s38041 0) p38041).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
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
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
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
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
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
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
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
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 23] [30] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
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
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h44 h76 h88 h90 h94 h98 h100 h102 h104 h108 h112
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u106 := (R u102 (R u100 (R u98 Z1749 98) 100) 102)
  have u114 := (R u102 (R u100 (R u98 Z1750 98) 100) 102)
  have u66 := (R u102 (R u100 (R u98 Z1751 98) 100) 102)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s38041 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3613,Z7173,(R u1 Z3 1)⟩,⟨(R Z888 u26 26),Z4787,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R Z1893 u38 38),(R Z5348 u112 112),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2873,Z6184,Z2873,Z2873⟩⟩,⟨⟨(R u65 Z239 65),Z3816,(R (R Z7408 u24 24) u88 88),(R u65 Z239 65)⟩,⟨Z1053,(R Z4922 u76 76),Z1053,Z1053⟩,⟨Z2143,(R Z5604 u112 112),Z2143,Z2143⟩,⟨(R u44 Z3085 44),Z6448,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u65 Z446 65),Z4130,(R Z7584 u94 94),(R u65 Z446 65)⟩,⟨Z1277,(R Z5044 u76 76),Z1277,Z1277⟩,⟨Z2401,(R Z5821 u106 106),Z2401,Z2401⟩,⟨(R u63 Z3241 63),(R Z6724 u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z697,Z4542,Z697,Z697⟩,⟨Z1453,Z5186,Z1453,Z1453⟩,⟨(R u100 Z2683 100),(R Z6002 u104 104),(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3399,(R (R Z6932 u24 24) u88 88),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3665,(R (R (R Z7208 u24 24) u88 88) u104 104),(R u1 Z36 1)⟩,⟨Z952,(R Z4845 u112 112),Z952,Z952⟩,⟨(R u102 Z1959 102),(R Z5393 u112 112),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u49 Z2920 49),Z6248,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u102 Z282 102),Z3861,(R (R Z7498 u24 24) u88 88),(R u102 Z282 102)⟩,⟨Z1083,(R (R Z4945 u76 76) u106 106),Z1083,Z1083⟩,⟨(R Z2240 u108 108),Z5652,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3122 u108 108),Z6570,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u90 Z491 90),Z4234,(R Z7642 u94 94),(R u90 Z491 90)⟩,⟨(R u90 Z1338 90),Z5065,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u49 Z2515 49),(R Z5842 u106 106),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3263 127),Z6761,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4670 u106 106),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1509,(R Z5215 u106 106),Z1509,Z1509⟩,⟨(R u113 Z2738 113),Z6044,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3465,(R Z6960 u94 94),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3725,(R Z7242 u94 94),(R u65 Z126 65)⟩,⟨Z984,(R Z4884 u106 106),Z984,Z984⟩,⟨(R Z2025 u104 104),(R Z5412 u112 112),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2977,(R (R Z6355 u24 24) u88 88),Z2977,Z2977⟩⟩,⟨⟨(R u79 Z334 79),Z3915,(R (R (R Z7518 u24 24) u88 88) u94 94),(R u79 Z334 79)⟩,⟨(R Z1125 u88 88),(R Z4983 u76 76),(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨Z2295,(R Z5694 u112 112),Z2295,Z2295⟩,⟨Z3177,Z6616,Z3177,Z3177⟩⟩,⟨⟨Z576,Z4310,(R Z7699 u94 94),Z576⟩,⟨Z1382,Z5116,Z1382,Z1382⟩,⟨(R u49 Z2550 49),(R Z5859 u112 112),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3297 127),(R (R Z6802 u24 24) u88 88),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4736 u76 76),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1627 u24 24),Z5263,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2781,Z6079,Z2781,Z2781⟩,⟨Z3524,(R Z6988 u94 94),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3763,(R (R Z7316 u24 24) u88 88),(R Z167 u36 36)⟩,⟨Z1012,Z4902,Z1012,Z1012⟩,⟨Z2104,(R Z5488 u106 106),Z2104,Z2104⟩,⟨(R u63 Z3036 63),(R (R Z6388 u24 24) u88 88),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z380,(R Z4054 u76 76),(R (R (R Z7548 u24 24) u88 88) u104 104),Z380⟩,⟨(R Z1179 u88 88),(R Z5009 u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2351,(R Z5735 u106 106),Z2351,Z2351⟩,⟨Z3214,Z6668,Z3214,Z3214⟩⟩,⟨⟨(R u79 Z656 79),Z4450,(R Z7728 u94 94),(R u79 Z656 79)⟩,⟨Z1414,Z5146,Z1414,Z1414⟩,⟨Z2645,Z5962,Z2645,Z2645⟩,⟨Z3353,(R Z6866 u104 104),Z3353,Z3353⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),Z4763,(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R Z1788 u36 36),(R Z5299 u112 112),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u63 Z2823 63),Z6136,(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3572,(R (R Z7083 u24 24) u88 88),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3617,(R Z7181 u104 104),(R u1 Z7 1)⟩,⟨Z917,(R Z4795 u112 112),Z917,Z917⟩,⟨(R u102 Z1900 102),(R Z5356 u106 106),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R Z2883 u24 24),Z6204,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨Z258,Z3829,(R Z7423 u94 94),Z258⟩,⟨Z1063,(R Z4929 u76 76),Z1063,Z1063⟩,⟨(R u44 Z2152 44),(R Z5625 u106 106),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3093,Z6472,Z3093,Z3093⟩⟩,⟨⟨(R u65 Z452 65),Z4158,Z7609,(R u65 Z452 65)⟩,⟨(R u90 Z1317 90),(R Z5049 u76 76),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5826,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3250 127),(R (R Z6734 u24 24) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z710,Z4630,Z710,Z710⟩,⟨Z1470,Z5191,Z1470,Z1470⟩,⟨(R u100 Z2693 100),Z6008,(R u100 Z2693 100),(R u100 Z2693 100)⟩,⟨Z3417,Z6944,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3684,(R (R Z7213 u24 24) u88 88),(R u1 Z41 1)⟩,⟨Z964,(R Z4852 u106 106),Z964,Z964⟩,⟨(R u102 (R u98 Z1969 98) 102),(R Z5397 u106 106),(R u102 (R u98 Z1969 98) 102),(R u102 (R u98 Z1969 98) 102)⟩,⟨(R u49 Z2932 49),Z6283,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u102 Z289 102),Z3874,(R (R Z7503 u24 24) u88 88),(R u102 Z289 102)⟩,⟨Z1093,(R Z4950 u76 76),Z1093,Z1093⟩,⟨(R u44 Z2246 44),Z5660,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u63 Z3128 63),(R Z6576 u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z517 15),Z4250,Z7664,(R u15 Z517 15)⟩,⟨Z1343,Z5072,Z1343,Z1343⟩,⟨(R u113 Z2530 113),(R Z5846 u106 106),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3267 63),(R Z6768 u94 94),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4694 u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1516,(R Z5240 u106 106),Z1516,Z1516⟩,⟨(R u113 Z2745 113),(R (R Z6048 u24 24) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3491,Z6968,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3730,(R Z7275 u104 104),(R u65 Z130 65)⟩,⟨(R Z991 u24 24),(R Z4888 u106 106),(R Z991 u24 24),(R Z991 u24 24)⟩,⟨Z2038,Z5416,Z2038,Z2038⟩,⟨(R Z2989 u26 26),(R (R (R Z6360 u24 24) u88 88) u94 94),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u79 Z343 79),Z3986,(R (R (R Z7532 u24 24) u88 88) u104 104),(R u79 Z343 79)⟩,⟨Z1129,(R Z4988 u76 76),Z1129,Z1129⟩,⟨Z2316,(R Z5704 u112 112),Z2316,Z2316⟩,⟨Z3194,Z6628,Z3194,Z3194⟩⟩,⟨⟨(R u44 Z584 44),Z4325,(R Z7706 u94 94),(R u44 Z584 44)⟩,⟨Z1392,Z5125,Z1392,Z1392⟩,⟨(R u49 Z2597 49),(R Z5864 u112 112),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3318,(R Z6807 u94 94),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z760 15),(R Z4743 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1631 u24 24),Z5267,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2788,Z6091,Z2788,Z2788⟩,⟨Z3531,Z7015,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u76 76),Z3771,(R Z7332 u94 94),(R (R Z188 u66 66) u76 76)⟩,⟨(R Z1019 u88 88),(R Z4906 u76 76),(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z2122,(R Z5492 u106 106),Z2122,Z2122⟩,⟨(R u127 Z3050 127),(R (R Z6395 u24 24) u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4074 u76 76),(R (R Z7554 u24 24) u88 88),(R (R Z402 u88 88) u104 104)⟩,⟨Z1247,(R Z5030 u76 76),Z1247,Z1247⟩,⟨Z2358,Z5741,Z2358,Z2358⟩,⟨Z3224,Z6696,Z3224,Z3224⟩⟩,⟨⟨(R u79 Z660 79),Z4466,(R Z7819 u104 104),(R u79 Z660 79)⟩,⟨(R u90 Z1422 90),(R Z5168 u112 112),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2665,(R (R Z5974 u24 24) u88 88),Z2665,Z2665⟩,⟨Z3363,(R (R Z6887 u24 24) u88 88),Z3363,Z3363⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4767,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u100 Z1798 100),(R Z5307 u112 112),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u127 Z2837 127),(R Z6144 u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3579,(R (R (R Z7088 u24 24) u88 88) u104 104),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3642,(R Z7195 u104 104),(R u1 Z18 1)⟩,⟨Z926,(R Z4806 u106 106),Z926,Z926⟩,⟨(R u102 Z1907 102),Z5362,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨Z2896,Z6212,Z2896,Z2896⟩⟩,⟨⟨(R Z269 u38 38),Z3842,(R Z7442 u94 94),(R Z269 u38 38)⟩,⟨Z1070,(R Z4934 u76 76),Z1070,Z1070⟩,⟨(R u44 Z2197 44),Z5631,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3108,(R Z6500 u94 94),Z3108,Z3108⟩⟩,⟨⟨Z470,Z4182,Z7628,Z470⟩,⟨(R u90 Z1324 90),(R (R Z5053 u76 76) u112 112),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u44 Z2465 44),(R Z5833 u112 112),(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨(R u127 Z3254 127),Z6744,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z720 u94 94),(R Z4650 u106 106),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R Z1495 u94 94),Z5200,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2705 49),Z6022,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3433,(R (R Z6950 u24 24) u88 88),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3692,Z7230,(R u1 Z90 1)⟩,⟨Z969,Z4858,Z969,Z969⟩,⟨Z1978,(R Z5401 u106 106),Z1978,Z1978⟩,⟨(R u113 Z2947 113),(R (R Z6296 u24 24) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3879,(R (R Z7508 u24 24) u88 88),(R u15 Z305 15)⟩,⟨(R Z1097 u24 24),(R Z4955 u76 76),(R Z1097 u24 24),(R Z1097 u24 24)⟩,⟨(R u44 Z2254 44),(R Z5683 u112 112),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u127 Z3152 127),Z6591,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4270,(R Z7671 u104 104),(R u15 Z531 15)⟩,⟨Z1357,(R Z5084 u112 112),Z1357,Z1357⟩,⟨(R u113 Z2536 113),(R Z5850 u106 106),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3271 63),Z6790,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4714 u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5246,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2757,(R Z6060 u94 94),Z2757,Z2757⟩,⟨Z3498,Z6974,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z147,Z3741,(R Z7296 u94 94),Z147⟩,⟨Z998,(R Z4894 u112 112),Z998,Z998⟩,⟨(R (R Z2051 u36 36) u38 38),(R Z5439 u112 112),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u90 Z2995 90),(R (R Z6372 u24 24) u88 88),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨Z353,Z4006,(R (R Z7537 u24 24) u88 88),Z353⟩,⟨(R Z1151 u24 24),(R (R Z4995 u76 76) u106 106),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2327,(R Z5725 u106 106),Z2327,Z2327⟩,⟨Z3199,(R Z6639 u104 104),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z621 15),Z4350,(R (R Z7714 u94 94) u104 104),(R u15 Z621 15)⟩,⟨Z1400,(R Z5134 u112 112),Z1400,Z1400⟩,⟨(R u113 Z2622 113),(R Z5869 u112 112),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3323,(R Z6818 u94 94),Z3323,Z3323⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z4747 u76 76) u112 112),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R Z1656 u88 88) u94 94),Z5290,(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R u102 Z2795 102),Z6104,(R u102 Z2795 102),(R u102 Z2795 102)⟩,⟨Z3542,Z7032,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3794,(R Z7350 u94 94),(R u1 Z213 1)⟩,⟨Z1023,(R Z4913 u76 76),Z1023,Z1023⟩,⟨(R (R Z2131 u97 97) u106 106),(R Z5504 u112 112),(R (R Z2131 u97 97) u106 106),(R (R Z2131 u97 97) u106 106)⟩,⟨(R u127 Z3061 127),(R (R Z6400 u24 24) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z406,(R (R Z4095 u76 76) u106 106),(R (R Z7562 u24 24) u88 88),Z406⟩,⟨(R Z1260 u26 26),(R Z5035 u76 76),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2367,(R Z5749 u112 112),Z2367,Z2367⟩,⟨(R Z3228 u94 94),Z6712,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨Z689,(R Z4498 u112 112),Z7852,Z689⟩,⟨Z1429,(R Z5172 u106 106),Z1429,Z1429⟩,⟨(R Z2671 u36 36),Z5982,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3375,Z6902,Z3375,Z3375⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4773,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1817 u97 97),Z5312,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u127 Z2847 127),Z6162,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3587,(R (R Z7094 u24 24) u88 88),Z3587,Z3587⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3649,(R (R Z7203 u24 24) u88 88),(R u65 Z28 65)⟩,⟨Z948,(R Z4834 u112 112),Z948,Z948⟩,⟨(R Z1923 u97 97),Z5370,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R (R Z2909 u88 88) u104 104),Z6232,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R Z273 u38 38),Z3848,(R (R Z7492 u24 24) u88 88),(R Z273 u38 38)⟩,⟨Z1075,(R Z4939 u76 76),Z1075,Z1075⟩,⟨Z2231,(R Z5647 u112 112),Z2231,Z2231⟩,⟨(R Z3118 u108 108),(R Z6512 u94 94),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R Z482 u26 26),Z4202,(R (R Z7636 u94 94) u104 104),(R Z482 u26 26)⟩,⟨(R u90 Z1334 90),Z5057,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u49 Z2510 49),(R Z5838 u106 106),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3258 127),Z6752,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4661 u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1502,Z5205,Z1502,Z1502⟩,⟨(R u113 Z2727 113),Z6032,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3458,(R (R Z6955 u24 24) u88 88),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3699,Z7237,(R u65 Z115 65)⟩,⟨Z974,Z4880,Z974,Z974⟩,⟨Z2015,Z5406,Z2015,Z2015⟩,⟨(R u113 Z2956 113),Z6342,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z317 15),Z3885,(R (R (R Z7513 u24 24) u88 88) u94 94),(R u15 Z317 15)⟩,⟨Z1112,(R Z4964 u76 76),Z1112,Z1112⟩,⟨(R u44 (R Z2263 u36 36) 44),(R (R Z5689 u106 106) u112 112),(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨(R u127 Z3163 127),(R Z6602 u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4298 u112 112),Z7684,(R u79 Z556 79)⟩,⟨Z1369,Z5091,Z1369,Z1369⟩,⟨(R u49 Z2543 49),Z5855,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3291 127),(R (R Z6797 u24 24) u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4730,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5257,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2776 u38 38),Z6071,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3512,Z6981,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3758,(R (R Z7311 u24 24) u88 88),(R Z163 u36 36)⟩,⟨Z1005,(R Z4898 u112 112),Z1005,Z1005⟩,⟨Z2083,(R Z5457 u106 106),Z2083,Z2083⟩,⟨Z3018,(R (R (R Z6376 u24 24) u88 88) u104 104),Z3018,Z3018⟩⟩,⟨⟨Z371,Z4042,(R (R Z7543 u24 24) u88 88),Z371⟩,⟨Z1168,(R Z5004 u76 76),Z1168,Z1168⟩,⟨Z2345,Z5731,Z2345,Z2345⟩,⟨Z3203,(R Z6648 u104 104),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z645 79),Z4366,(R Z7719 u94 94),(R u79 Z645 79)⟩,⟨Z1404,Z5140,Z1404,Z1404⟩,⟨(R u113 Z2633 113),Z5883,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3327,(R (R Z6832 u94 94) u104 104),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z768 15),Z4756,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5294 u106 106) u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u63 Z2808 63),Z6120,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3557,(R (R Z7054 u24 24) u88 88),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3810,(R (R Z7399 u24 24) u88 88),(R u65 Z226 65)⟩,⟨Z1046,(R Z4918 u76 76),Z1046,Z1046⟩,⟨(R u44 Z2137 44),(R Z5594 u112 112),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨Z3071,(R Z6424 u104 104),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z434 65),(R Z4114 u76 76),(R (R Z7566 u24 24) u88 88),(R u65 Z434 65)⟩,⟨(R u90 Z1267 90),(R (R Z5039 u76 76) u106 106),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u102 Z2383 102),(R Z5817 u106 106),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3235 63),(R (R Z6717 u24 24) u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z693,(R Z4526 u106 106),Z693,Z693⟩,⟨Z1438,(R Z5176 u106 106),Z1438,Z1438⟩,⟨(R u100 Z2679 100),Z5996,(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3392,Z6913,Z3392,Z3392⟩⟩,⟨⟨Z877,Z4781,Z877,Z877⟩,⟨(R u100 (R u98 Z1860 98) 100),(R Z5323 u112 112),(R u100 (R u98 Z1860 98) 100),(R u100 (R u98 Z1860 98) 100)⟩,⟨Z2855,Z6172,Z2855,Z2855⟩,⟨Z3595,Z7142,Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3614,(R (R Z7174 u24 24) u88 88),(R u1 Z4 1)⟩,⟨(R Z889 u26 26),Z4788,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R Z1894 u38 38),Z5350,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2880,Z6186,Z2880,Z2880⟩⟩,⟨⟨Z244,Z3817,(R (R Z7409 u24 24) u88 88),Z244⟩,⟨Z1057,(R Z4924 u76 76),Z1057,Z1057⟩,⟨Z2146,Z5605,Z2146,Z2146⟩,⟨Z3086,Z6460,Z3086,Z3086⟩⟩,⟨⟨(R u65 Z447 65),Z4138,(R Z7585 u94 94),(R u65 Z447 65)⟩,⟨Z1280,(R Z5045 u76 76),Z1280,Z1280⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5822 u106 106),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3247 63),Z6727,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z702,Z4546,Z702,Z702⟩,⟨Z1454,(R Z5187 u112 112),Z1454,Z1454⟩,⟨(R u100 Z2690 100),(R Z6004 u104 104),(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3412,Z6934,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3668,(R (R Z7209 u24 24) u88 88),(R u1 Z37 1)⟩,⟨Z960,Z4847,Z960,Z960⟩,⟨(R u102 Z1960 102),Z5394,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u49 Z2921 49),Z6260,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u102 Z283 102),Z3866,(R (R Z7499 u24 24) u88 88),(R u102 Z283 102)⟩,⟨Z1084,(R Z4946 u76 76),Z1084,Z1084⟩,⟨Z2241,Z5655,Z2241,Z2241⟩,⟨(R Z3123 u108 108),Z6571,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R (R (R Z507 u66 66) u76 76) u106 106),(R Z4238 u112 112),Z7657,(R (R (R Z507 u66 66) u76 76) u106 106)⟩,⟨(R (R u90 Z1339 90) u94 94),(R Z5066 u106 106),(R (R u90 Z1339 90) u94 94),(R (R u90 Z1339 90) u94 94)⟩,⟨(R u49 Z2518 49),(R (R Z5843 u106 106) u112 112),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3264,Z6764,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z735 15),(R Z4678 u112 112),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1510,(R Z5218 u112 112),Z1510,Z1510⟩,⟨(R u113 Z2739 113),(R (R Z6045 u24 24) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3467,Z6963,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3726,(R Z7244 u94 94),(R u65 Z127 65)⟩,⟨Z985,(R (R Z4885 u106 106) u112 112),Z985,Z985⟩,⟨(R Z2027 u104 104),(R Z5413 u112 112),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2986,(R (R Z6356 u24 24) u88 88),Z2986,Z2986⟩⟩,⟨⟨(R u79 Z335 79),(R Z3974 u76 76),(R (R (R Z7519 u24 24) u88 88) u94 94),(R u79 Z335 79)⟩,⟨(R (R Z1126 u88 88) u94 94),(R (R Z4984 u76 76) u106 106),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨Z2300,(R Z5698 u112 112),Z2300,Z2300⟩,⟨Z3183,Z6619,Z3183,Z3183⟩⟩,⟨⟨Z579,Z4311,(R Z7702 u94 94),Z579⟩,⟨Z1388,(R Z5120 u106 106),Z1388,Z1388⟩,⟨Z2594,Z5860,Z2594,Z2594⟩,⟨(R u127 Z3299 127),(R (R Z6803 u24 24) u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4738 u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1628 u24 24),(R Z5264 u112 112),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u102 Z2782 102),Z6080,(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3525,(R Z6989 u94 94),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3764,(R (R Z7317 u24 24) u88 88),(R u100 Z174 100)⟩,⟨Z1016,Z4903,Z1016,Z1016⟩,⟨Z2107,(R Z5489 u106 106),Z2107,Z2107⟩,⟨(R u63 Z3037 63),(R (R Z6390 u24 24) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z390,(R Z4058 u76 76),(R (R (R Z7549 u24 24) u88 88) u104 104),Z390⟩,⟨(R Z1180 u88 88),(R Z5010 u76 76),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2352,(R Z5736 u106 106),Z2352,Z2352⟩,⟨Z3215,Z6670,Z3215,Z3215⟩⟩,⟨⟨(R u79 Z657 79),(R Z4454 u112 112),(R Z7729 u94 94),(R u79 Z657 79)⟩,⟨(R Z1418 u26 26),Z5147,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨Z2647,Z5964,Z2647,Z2647⟩,⟨Z3355,(R Z6867 u104 104),Z3355,Z3355⟩⟩,⟨⟨Z811,(R Z4764 u112 112),Z811,Z811⟩,⟨(R Z1789 u36 36),Z5300,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u63 Z2824 63),Z6139,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3575,(R (R (R Z7084 u24 24) u88 88) u94 94),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3618,Z7185,(R u1 Z8 1)⟩,⟨Z922,Z4796,Z922,Z922⟩,⟨(R u102 Z1901 102),(R Z5359 u112 112),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R Z2884 u24 24),(R Z6206 u104 104),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨Z261,Z3830,(R Z7436 u94 94),Z261⟩,⟨Z1064,(R (R Z4930 u76 76) u106 106),Z1064,Z1064⟩,⟨Z2155,(R Z5628 u112 112),Z2155,Z2155⟩,⟨Z3099,Z6483,Z3099,Z3099⟩⟩,⟨⟨Z455,Z4170,Z7610,Z455⟩,⟨(R u90 Z1318 90),(R Z5050 u76 76),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5828 u112 112),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3251 127),(R Z6737 u94 94),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z715,(R Z4634 u112 112),Z715,Z715⟩,⟨Z1471,Z5192,Z1471,Z1471⟩,⟨(R Z2695 u114 114),Z6015,(R Z2695 u114 114),(R Z2695 u114 114)⟩,⟨Z3418,(R (R Z6946 u24 24) u88 88),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3686,(R (R Z7214 u24 24) u88 88),(R u1 Z43 1)⟩,⟨Z965,(R Z4855 u112 112),Z965,Z965⟩,⟨(R u102 Z1970 102),(R Z5398 u106 106),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u113 Z2940 113),Z6288,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u102 Z293 102),Z3875,(R (R Z7504 u24 24) u88 88),(R u102 Z293 102)⟩,⟨Z1094,(R Z4951 u76 76),Z1094,Z1094⟩,⟨(R u44 Z2248 44),Z5661,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u63 Z3137 63),Z6580,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4254,Z7665,(R u15 Z518 15)⟩,⟨Z1350,Z5080,Z1350,Z1350⟩,⟨(R u113 Z2531 113),(R (R Z5847 u106 106) u112 112),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3268 63),(R Z6772 u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4698,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1520,(R Z5243 u112 112),Z1520,Z1520⟩,⟨Z2750,Z6052,Z2750,Z2750⟩,⟨Z3493,Z6969,Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z139,Z3732,Z7288,Z139⟩,⟨(R Z992 u24 24),(R Z4890 u112 112),(R Z992 u24 24),(R Z992 u24 24)⟩,⟨Z2039,Z5417,Z2039,Z2039⟩,⟨(R Z2990 u26 26),(R (R Z6366 u24 24) u88 88),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u79 Z344 79),Z3990,(R (R Z7533 u24 24) u88 88),(R u79 Z344 79)⟩,⟨Z1141,(R Z4989 u76 76),Z1141,Z1141⟩,⟨Z2318,Z5705,Z2318,Z2318⟩,⟨Z3195,(R Z6630 u104 104),Z3195,Z3195⟩⟩,⟨⟨(R u44 Z585 44),Z4326,(R Z7709 u94 94),(R u44 Z585 44)⟩,⟨Z1393,Z5127,Z1393,Z1393⟩,⟨(R u49 Z2598 49),(R Z5865 u112 112),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3319,Z6810,Z3319,Z3319⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4744 u76 76) u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R Z1653 u88 88) u94 94),(R Z5285 u106 106),(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨(R u102 Z2789 102),Z6096,(R u102 Z2789 102),(R u102 Z2789 102)⟩,⟨Z3536,(R Z7018 u104 104),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z194,Z3773,Z7340,Z194⟩,⟨Z1020,(R Z4908 u76 76),Z1020,Z1020⟩,⟨Z2125,(R Z5493 u106 106),Z2125,Z2125⟩,⟨(R u127 Z3051 127),(R (R Z6396 u24 24) u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z4078 u76 76),(R (R Z7555 u24 24) u88 88),(R (R Z403 u88 88) u104 104)⟩,⟨Z1248,(R (R Z5032 u76 76) u112 112),Z1248,Z1248⟩,⟨Z2360,(R Z5743 u112 112),Z2360,Z2360⟩,⟨(R Z3225 u94 94),Z6700,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨Z671,Z4470,(R Z7828 u104 104),Z671⟩,⟨(R u90 Z1424 90),Z5169,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R Z2668 u36 36),(R (R Z5976 u24 24) u88 88),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3366,(R Z6894 u104 104),Z3366,Z3366⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4768,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u100 Z1799 100),(R Z5308 u112 112),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u127 Z2840 127),Z6148,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3581,(R (R Z7091 u24 24) u88 88),Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3644,Z7198,(R u65 Z24 65)⟩,⟨Z934,(R Z4809 u112 112),Z934,Z934⟩,⟨Z1911,Z5365,Z1911,Z1911⟩,⟨(R Z2906 u104 104),Z6219,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R Z270 u38 38),Z3843,Z7484,(R Z270 u38 38)⟩,⟨Z1071,(R Z4935 u76 76),Z1071,Z1071⟩,⟨Z2204,(R (R Z5634 u106 106) u112 112),Z2204,Z2204⟩,⟨Z3110,(R Z6504 u94 94),Z3110,Z3110⟩⟩,⟨⟨Z472,Z4186,Z7630,Z472⟩,⟨(R u90 Z1328 90),(R Z5054 u76 76),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u44 Z2466 44),(R Z5834 u112 112),(R u44 Z2466 44),(R u44 Z2466 44)⟩,⟨(R u127 Z3255 127),Z6748,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z721 u94 94),(R (R Z4657 u106 106) u112 112),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R Z1496 u94 94),(R Z5201 u106 106),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2706 49),Z6024,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3434,(R (R Z6951 u24 24) u88 88),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3694,(R Z7231 u104 104),(R u1 Z91 1)⟩,⟨Z970,(R Z4876 u106 106),Z970,Z970⟩,⟨Z1998,(R Z5402 u106 106),Z1998,Z1998⟩,⟨(R u113 Z2952 113),Z6314,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3880,(R (R Z7509 u24 24) u88 88),(R u15 Z308 15)⟩,⟨(R Z1100 u24 24),(R (R Z4959 u76 76) u106 106),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u44 Z2255 44),Z5686,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u127 Z3153 127),Z6594,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4282,Z7674,(R u79 Z550 79)⟩,⟨Z1363,Z5085,Z1363,Z1363⟩,⟨(R u113 Z2538 113),(R Z5851 u106 106),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3272 63),(R (R Z6793 u24 24) u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4718 u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5247,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2766,Z6066,Z2766,Z2766⟩,⟨Z3501,Z6976,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z149,Z3746,(R (R Z7307 u24 24) u88 88),Z149⟩,⟨Z999,Z4895,Z999,Z999⟩,⟨(R (R Z2052 u36 36) u38 38),Z5441,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u90 Z2998 90),(R (R (R Z6373 u24 24) u88 88) u104 104),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z354,Z4018,(R (R Z7538 u24 24) u88 88),Z354⟩,⟨(R Z1153 u24 24),(R (R Z4998 u76 76) u112 112),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2342,(R Z5728 u112 112),Z2342,Z2342⟩,⟨Z3200,(R Z6640 u104 104),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z622 15),(R Z4354 u112 112),(R (R Z7715 u94 94) u104 104),(R u15 Z622 15)⟩,⟨Z1401,Z5135,Z1401,Z1401⟩,⟨(R u113 Z2623 113),(R Z5870 u112 112),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3324,Z6825,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z765 15),(R Z4748 u76 76),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1657 u88 88),Z5291,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u102 Z2799 102),Z6108,(R u102 Z2799 102),(R u102 Z2799 102)⟩,⟨Z3543,(R (R Z7039 u24 24) u88 88),Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z218,Z3795,(R Z7351 u94 94),Z218⟩,⟨Z1025,(R (R Z4914 u76 76) u106 106),Z1025,Z1025⟩,⟨(R (R Z2133 u97 97) u106 106),(R Z5505 u112 112),(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,⟨(R u127 Z3062 127),Z6416,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4098 u76 76),(R (R Z7563 u24 24) u88 88),(R u1 Z414 1)⟩,⟨(R u90 Z1262 90),(R (R Z5036 u76 76) u106 106),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R Z2369 u38 38),Z5750,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R Z3229 u94 94),Z6713,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨Z690,Z4502,Z690,Z690⟩,⟨(R u90 Z1431 90),(R Z5173 u106 106),(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R Z2672 u36 36),Z5984,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3376,(R (R Z6903 u24 24) u88 88),Z3376,Z3376⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4776,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u100 (R u98 Z1847 98) 100),Z5315,(R u100 (R u98 Z1847 98) 100),(R u100 (R u98 Z1847 98) 100)⟩,⟨(R u127 Z2849 127),Z6163,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3589,Z7099,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3651,(R (R (R Z7204 u24 24) u88 88) u94 94),(R u65 Z29 65)⟩,⟨Z949,Z4835,Z949,Z949⟩,⟨(R u102 (R u98 Z1955 98) 102),Z5371,(R u102 (R u98 Z1955 98) 102),(R u102 (R u98 Z1955 98) 102)⟩,⟨(R (R Z2910 u88 88) u104 104),(R (R Z6238 u24 24) u88 88),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨Z275,Z3849,(R (R Z7493 u24 24) u88 88),Z275⟩,⟨Z1076,(R Z4940 u76 76),Z1076,Z1076⟩,⟨(R Z2236 u108 108),(R Z5648 u112 112),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3119,(R Z6520 u94 94),Z3119,Z3119⟩⟩,⟨⟨(R Z483 u26 26),Z4206,(R Z7639 u94 94),(R Z483 u26 26)⟩,⟨(R (R u90 Z1335 90) u94 94),Z5060,(R (R u90 Z1335 90) u94 94),(R (R u90 Z1335 90) u94 94)⟩,⟨(R u49 Z2511 49),(R (R Z5839 u106 106) u112 112),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3259 127),(R Z6753 u94 94),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4662 u106 106),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1503,Z5206,Z1503,Z1503⟩,⟨(R u113 Z2731 113),Z6036,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3460,(R (R Z6956 u24 24) u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3703,(R Z7239 u94 94),(R u65 Z116 65)⟩,⟨Z978,Z4881,Z978,Z978⟩,⟨Z2016,(R Z5408 u112 112),Z2016,Z2016⟩,⟨(R u113 Z2958 113),Z6344,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3886,(R (R (R Z7514 u24 24) u88 88) u94 94),(R u15 Z320 15)⟩,⟨Z1121,(R Z4965 u76 76),Z1121,Z1121⟩,⟨(R u44 (R Z2264 u36 36) 44),(R Z5690 u106 106),(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨(R u127 Z3164 127),(R Z6604 u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4302,Z7685,(R u79 Z557 79)⟩,⟨Z1375,(R Z5095 u106 106),Z1375,Z1375⟩,⟨(R u49 Z2545 49),Z5856,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3292 127),(R (R Z6798 u24 24) u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4733 u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5260,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2777 u38 38),Z6072,(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3517,(R Z6984 u94 94),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3759,(R (R Z7312 u24 24) u88 88),(R Z164 u36 36)⟩,⟨Z1006,(R Z4899 u112 112),Z1006,Z1006⟩,⟨Z2084,(R Z5460 u112 112),Z2084,Z2084⟩,⟨(R u63 Z3025 63),(R (R Z6378 u24 24) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z374 u24 24),Z4046,(R (R Z7544 u24 24) u88 88),(R Z374 u24 24)⟩,⟨Z1171,(R (R Z5005 u76 76) u106 106),Z1171,Z1171⟩,⟨Z2347,(R Z5732 u106 106),Z2347,Z2347⟩,⟨Z3208,(R Z6652 u104 104),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z646 79),Z4422,(R Z7720 u94 94),(R u79 Z646 79)⟩,⟨Z1411,(R Z5141 u106 106),Z1411,Z1411⟩,⟨(R u113 Z2634 113),Z5954,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3328,(R Z6836 u94 94),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z786 79),Z4757,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1765,(R Z5295 u106 106),Z1765,Z1765⟩,⟨(R u63 Z2811 63),Z6122,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3559,Z7065,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3811,(R (R (R Z7400 u24 24) u88 88) u94 94),(R u65 Z232 65)⟩,⟨Z1048,(R Z4919 u76 76),Z1048,Z1048⟩,⟨(R u44 Z2139 44),Z5596,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z3073,Z6428,Z3073,Z3073⟩⟩,⟨⟨(R u65 Z437 65),(R Z4118 u76 76),(R Z7567 u94 94),(R u65 Z437 65)⟩,⟨(R u90 Z1268 90),(R (R Z5040 u76 76) u106 106),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2384,(R Z5818 u106 106),Z2384,Z2384⟩,⟨(R u63 Z3237 63),Z6718,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z694,Z4530,Z694,Z694⟩,⟨(R Z1445 u76 76),(R Z5177 u106 106),(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨Z2680,Z5998,Z2680,Z2680⟩,⟨Z3394,Z6917,Z3394,Z3394⟩⟩,⟨⟨(R Z885 u26 26),Z4782,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u108 108),Z5326,(R (R (R u100 Z1869 100) u104 104) u108 108),(R (R (R u100 Z1869 100) u104 104) u108 108)⟩,⟨Z2859,(R (R Z6178 u24 24) u88 88),Z2859,Z2859⟩,⟨Z3596,(R Z7154 u104 104),Z3596,Z3596⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3615,Z7176,(R u1 Z5 1)⟩,⟨(R u90 Z901 90),Z4791,(R u90 Z901 90),(R u90 Z901 90)⟩,⟨(R Z1896 u38 38),Z5352,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2881 u24 24),Z6200,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z247,Z3823,(R (R Z7410 u24 24) u88 88),Z247⟩,⟨Z1058,(R Z4925 u76 76),Z1058,Z1058⟩,⟨(R u44 Z2148 44),Z5606,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u44 Z3087 44),Z6464,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u65 Z449 65),Z4142,(R Z7586 u94 94),(R u65 Z449 65)⟩,⟨Z1287,(R Z5046 u76 76),Z1287,Z1287⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5824 u112 112),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3248 127),Z6730,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z704,Z4550,Z704,Z704⟩,⟨Z1464,(R Z5188 u112 112),Z1464,Z1464⟩,⟨Z2691,Z6006,Z2691,Z2691⟩,⟨Z3413,(R Z6935 u94 94),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3670,(R (R Z7211 u24 24) u88 88),(R u1 Z38 1)⟩,⟨Z961,Z4848,Z961,Z961⟩,⟨(R u102 (R u98 Z1967 98) 102),Z5395,(R u102 (R u98 Z1967 98) 102),(R u102 (R u98 Z1967 98) 102)⟩,⟨(R u49 Z2927 49),Z6272,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z287,Z3868,(R (R Z7500 u24 24) u88 88),Z287⟩,⟨Z1085,(R (R Z4948 u76 76) u112 112),Z1085,Z1085⟩,⟨(R u44 Z2243 44),(R Z5656 u106 106),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3124,Z6572,Z3124,Z3124⟩⟩,⟨⟨Z512,Z4242,Z7659,Z512⟩,⟨(R (R u90 Z1340 90) u94 94),(R Z5069 u112 112),(R (R u90 Z1340 90) u94 94),(R (R u90 Z1340 90) u94 94)⟩,⟨(R u49 Z2519 49),(R Z5844 u106 106),(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨(R u63 Z3265 63),(R (R Z6765 u24 24) u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z741 15),Z4682,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1514,Z5220,Z1514,Z1514⟩,⟨(R u113 Z2743 113),(R (R Z6046 u24 24) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3488,(R Z6964 u104 104),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3727,(R Z7245 u94 94),(R u65 Z128 65)⟩,⟨Z986,(R Z4886 u106 106),Z986,Z986⟩,⟨(R Z2028 u104 104),(R Z5414 u112 112),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z2987 u26 26),(R (R (R Z6358 u24 24) u88 88) u94 94),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u79 Z340 79),Z3978,(R (R (R Z7520 u24 24) u88 88) u94 94),(R u79 Z340 79)⟩,⟨(R Z1127 u94 94),(R Z4985 u76 76),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2303,Z5701,Z2303,Z2303⟩,⟨Z3186,Z6622,Z3186,Z3186⟩⟩,⟨⟨(R u44 Z580 44),Z4318,(R Z7703 u94 94),(R u44 Z580 44)⟩,⟨Z1389,(R Z5123 u112 112),Z1389,Z1389⟩,⟨(R u49 Z2595 49),Z5862,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R Z3316 u112 112),(R (R Z6804 u24 24) u88 88),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨Z758,(R Z4739 u76 76),Z758,Z758⟩,⟨Z1629,Z5265,Z1629,Z1629⟩,⟨Z2783,Z6087,Z2783,Z2783⟩,⟨Z3527,(R Z6990 u94 94),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3765,(R (R Z7318 u24 24) u88 88),(R u100 Z177 100)⟩,⟨(R Z1017 u88 88),(R Z4904 u76 76),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z2108,(R (R Z5490 u106 106) u112 112),Z2108,Z2108⟩,⟨(R u127 Z3045 127),(R (R Z6392 u24 24) u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4062 u76 76),(R (R (R Z7550 u24 24) u88 88) u104 104),(R Z400 u88 88)⟩,⟨Z1181,(R Z5011 u76 76),Z1181,Z1181⟩,⟨Z2354,(R Z5737 u106 106),Z2354,Z2354⟩,⟨Z3217,Z6672,Z3217,Z3217⟩⟩,⟨⟨(R u79 Z658 79),Z4458,(R Z7730 u94 94),(R u79 Z658 79)⟩,⟨(R Z1420 u26 26),(R Z5165 u106 106),(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨Z2652,Z5968,Z2652,Z2652⟩,⟨Z3357,Z6881,Z3357,Z3357⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4765,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u100 Z1796 100),(R Z5303 u112 112),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u63 Z2826 63),Z6140,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3577,(R (R Z7086 u24 24) u88 88),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3619,(R (R Z7188 u24 24) u88 88),(R u1 Z9 1)⟩,⟨Z924,Z4797,Z924,Z924⟩,⟨(R u102 Z1905 102),Z5360,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R Z2885 u24 24),(R Z6208 u104 104),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨Z264,Z3831,(R (R Z7437 u94 94) u104 104),Z264⟩,⟨Z1065,(R Z4931 u76 76),Z1065,Z1065⟩,⟨Z2189,Z5629,Z2189,Z2189⟩,⟨Z3101,Z6488,Z3101,Z3101⟩⟩,⟨⟨Z459,(R Z4174 u112 112),(R Z7614 u104 104),Z459⟩,⟨(R u90 Z1322 90),(R (R Z5051 u76 76) u112 112),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5831,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3252 127),Z6740,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z718 u94 94),Z4638,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1493,Z5195,Z1493,Z1493⟩,⟨Z2700,Z6016,Z2700,Z2700⟩,⟨Z3420,(R (R Z6947 u24 24) u88 88),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z88,Z3690,(R Z7227 u94 94),Z88⟩,⟨Z966,Z4856,Z966,Z966⟩,⟨(R (R u102 Z1974 102) u104 104),(R (R Z5399 u106 106) u112 112),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u113 Z2943 113),Z6292,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z294 u66 66),Z3877,(R (R (R Z7505 u24 24) u88 88) u104 104),(R Z294 u66 66)⟩,⟨Z1095,(R Z4953 u76 76),Z1095,Z1095⟩,⟨(R u44 Z2249 44),Z5662,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u63 Z3140 63),Z6587,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4262,Z7666,(R u15 Z519 15)⟩,⟨Z1355,(R Z5081 u106 106),Z1355,Z1355⟩,⟨(R u113 Z2533 113),(R (R Z5848 u106 106) u112 112),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3269 63),Z6776,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4706,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1525 u26 26),Z5244,(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨Z2753,Z6054,Z2753,Z2753⟩,⟨Z3495,(R Z6971 u94 94),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z141,Z3735,Z7291,Z141⟩,⟨(R Z995 u24 24),Z4891,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2040,Z5432,Z2040,Z2040⟩,⟨(R Z2991 u26 26),(R (R Z6368 u24 24) u88 88),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u79 Z346 79),Z3998,(R (R Z7535 u24 24) u88 88),(R u79 Z346 79)⟩,⟨Z1142,(R Z4990 u76 76),Z1142,Z1142⟩,⟨Z2319,Z5706,Z2319,Z2319⟩,⟨Z3196,(R Z6632 u104 104),Z3196,Z3196⟩⟩,⟨⟨Z586,Z4327,(R Z7710 u94 94),Z586⟩,⟨Z1394,Z5130,Z1394,Z1394⟩,⟨(R u49 Z2610 49),Z5866,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3320,Z6814,Z3320,Z3320⟩⟩,⟨⟨(R u15 Z762 15),(R Z4745 u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R Z1654 u88 88) u94 94),(R Z5288 u112 112),(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R u102 Z2793 102),Z6100,(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3538,(R Z7020 u104 104),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3774,(R (R Z7346 u94 94) u104 104),(R u1 Z200 1)⟩,⟨(R Z1021 u88 88),(R Z4909 u76 76),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2128,(R Z5495 u112 112),Z2128,Z2128⟩,⟨(R u127 Z3056 127),(R (R Z6398 u24 24) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (R Z4093 u76 76) u106 106),(R (R Z7556 u24 24) u88 88),(R (R Z404 u88 88) u104 104)⟩,⟨(R Z1256 u26 26),(R Z5033 u76 76),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2361,(R Z5747 u112 112),Z2361,Z2361⟩,⟨(R Z3226 u94 94),Z6702,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨Z680,Z4482,(R Z7830 u104 104),Z680⟩,⟨Z1425,Z5170,Z1425,Z1425⟩,⟨Z2669,Z5978,Z2669,Z2669⟩,⟨Z3372,Z6897,Z3372,Z3372⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4771,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u100 Z1800 100),(R Z5309 u112 112),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u127 Z2841 127),Z6156,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3582,(R (R Z7092 u24 24) u88 88),Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3645,Z7200,(R u65 Z25 65)⟩,⟨Z935,Z4811,Z935,Z935⟩,⟨Z1913,(R Z5366 u106 106),Z1913,Z1913⟩,⟨(R Z2907 u88 88),Z6220,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R Z271 u38 38),Z3845,(R (R Z7489 u24 24) u88 88),(R Z271 u38 38)⟩,⟨Z1072,(R Z4936 u76 76),Z1072,Z1072⟩,⟨Z2229,(R Z5635 u106 106),Z2229,Z2229⟩,⟨Z3112,(R (R Z6507 u94 94) u104 104),Z3112,Z3112⟩⟩,⟨⟨(R Z480 u26 26),Z4190,(R Z7634 u94 94),(R Z480 u26 26)⟩,⟨(R u90 Z1329 90),(R Z5055 u76 76),(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨Z2478,Z5835,Z2478,Z2478⟩,⟨(R u127 Z3256 127),Z6749,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z722 u94 94),(R (R Z4658 u106 106) u112 112),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R Z1497 u94 94),Z5202,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2707 49),Z6026,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3452,(R (R (R Z6952 u24 24) u88 88) u104 104),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3696,Z7235,(R u1 Z92 1)⟩,⟨Z972,Z4877,Z972,Z972⟩,⟨Z2001,(R Z5404 u112 112),Z2001,Z2001⟩,⟨(R u113 Z2953 113),(R Z6322 u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3881,(R (R Z7510 u24 24) u88 88),(R u15 Z309 15)⟩,⟨Z1108,(R (R Z4962 u76 76) u112 112),Z1108,Z1108⟩,⟨(R u44 Z2258 44),(R Z5687 u106 106),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u127 Z3154 127),Z6596,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4290,Z7682,(R u79 Z551 79)⟩,⟨Z1364,Z5086,Z1364,Z1364⟩,⟨(R (R u113 (R Z2540 u97 97) 113) u114 114),(R Z5852 u106 106),(R (R u113 (R Z2540 u97 97) 113) u114 114),(R (R u113 (R Z2540 u97 97) 113) u114 114)⟩,⟨(R u63 Z3273 63),(R (R Z6794 u24 24) u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z749 79),Z4722,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5251 u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2768,Z6068,Z2768,Z2768⟩,⟨Z3505,Z6978,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z158,Z3749,(R (R Z7308 u24 24) u88 88),Z158⟩,⟨Z1000,Z4896,Z1000,Z1000⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z5447 u106 106),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u90 Z3004 90),(R (R (R Z6374 u24 24) u88 88) u104 104),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨Z360,(R Z4034 u112 112),(R (R (R Z7539 u24 24) u88 88) u104 104),Z360⟩,⟨(R Z1154 u24 24),(R Z5000 u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2343,Z5729,Z2343,Z2343⟩,⟨Z3201,(R Z6646 u104 104),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z632 15),Z4358,(R (R Z7716 u94 94) u104 104),(R u15 Z632 15)⟩,⟨Z1402,Z5136,Z1402,Z1402⟩,⟨(R u113 Z2624 113),(R Z5871 u112 112),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3325,Z6826,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z766 15),(R Z4749 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5292 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2801 u114 114),(R (R Z6114 u24 24) u88 88),(R Z2801 u114 114),(R Z2801 u114 114)⟩,⟨Z3553,(R Z7046 u104 104),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3799,(R Z7380 u104 104),(R u65 Z221 65)⟩,⟨Z1031,(R Z4916 u76 76),Z1031,Z1031⟩,⟨(R (R Z2134 u97 97) u106 106),Z5506,(R (R Z2134 u97 97) u106 106),(R (R Z2134 u97 97) u106 106)⟩,⟨(R u127 Z3063 127),Z6420,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4106 u76 76) u112 112),(R (R Z7564 u24 24) u88 88),(R u1 Z415 1)⟩,⟨(R u90 Z1264 90),(R (R Z5037 u76 76) u106 106),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R Z2370 u38 38),Z5751,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u63 Z3232 63),Z6714,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z691,Z4510,Z691,Z691⟩,⟨(R u90 Z1433 90),(R (R Z5174 u106 106) u112 112),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R Z2673 u36 36),(R Z5986 u94 94),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3378,(R Z6906 u94 94),Z3378,Z3378⟩⟩,⟨⟨Z864,(R Z4777 u106 106),Z864,Z864⟩,⟨(R u100 (R u98 Z1848 98) 100),Z5316,(R u100 (R u98 Z1848 98) 100),(R u100 (R u98 Z1848 98) 100)⟩,⟨(R u127 Z2850 127),Z6164,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3591,Z7114,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3661,(R (R Z7206 u24 24) u88 88),(R u65 Z31 65)⟩,⟨Z950,Z4836,Z950,Z950⟩,⟨(R u102 (R u98 Z1956 98) 102),Z5372,(R u102 (R u98 Z1956 98) 102),(R u102 (R u98 Z1956 98) 102)⟩,⟨(R (R Z2911 u88 88) u104 104),(R (R Z6240 u24 24) u88 88),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R u102 Z277 102),Z3854,(R (R (R Z7494 u24 24) u88 88) u104 104),(R u102 Z277 102)⟩,⟨Z1081,(R Z4941 u76 76),Z1081,Z1081⟩,⟨(R Z2237 u108 108),(R Z5649 u112 112),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3120 u108 108),(R Z6528 u94 94),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R Z484 u26 26),Z4210,(R Z7640 u94 94),(R Z484 u26 26)⟩,⟨(R (R u90 Z1336 90) u94 94),Z5061,(R (R u90 Z1336 90) u94 94),(R (R u90 Z1336 90) u94 94)⟩,⟨(R u49 Z2512 49),(R Z5840 u106 106),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u127 Z3260 127),(R Z6757 u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4663 u106 106),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1504,Z5207,Z1504,Z1504⟩,⟨(R u113 Z2732 113),Z6040,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3462,(R (R Z6957 u24 24) u88 88),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3704,(R Z7240 u94 94),(R u65 Z117 65)⟩,⟨Z979,Z4882,Z979,Z979⟩,⟨Z2022,Z5409,Z2022,Z2022⟩,⟨Z2961,(R (R Z6350 u24 24) u88 88),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z328 79),Z3907,(R (R (R (R Z7515 u24 24) u88 88) u94 94) u104 104),(R u79 Z328 79)⟩,⟨(R (R Z1123 u88 88) u94 94),(R Z4979 u76 76),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨(R u44 (R Z2266 u36 36) 44),(R Z5691 u106 106),(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨(R u127 Z3165 127),Z6608,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z567,Z4306,Z7687,Z567⟩,⟨Z1376,(R Z5098 u112 112),Z1376,Z1376⟩,⟨(R u49 Z2546 49),(R Z5857 u112 112),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3294 127),(R (R (R Z6799 u24 24) u88 88) u104 104),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4734 u76 76),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5261 u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2778 u38 38),(R Z6074 u104 104),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3521,(R (R Z6985 u94 94) u104 104),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3761,(R (R (R Z7313 u24 24) u88 88) u104 104),(R Z165 u36 36)⟩,⟨Z1010,(R Z4900 u112 112),Z1010,Z1010⟩,⟨Z2095,Z5462,Z2095,Z2095⟩,⟨(R u63 Z3031 63),(R (R Z6380 u24 24) u88 88),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R Z377 u24 24),(R Z4050 u76 76),(R (R Z7545 u24 24) u88 88),(R Z377 u24 24)⟩,⟨(R Z1176 u88 88),(R Z5006 u76 76),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2348,(R Z5733 u106 106),Z2348,Z2348⟩,⟨Z3209,Z6660,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z647 79),Z4426,(R Z7721 u94 94),(R u79 Z647 79)⟩,⟨Z1412,(R Z5144 u112 112),Z1412,Z1412⟩,⟨(R u113 Z2635 113),Z5958,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3351,(R Z6837 u94 94),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z787 79),Z4760,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1786 u36 36),(R Z5296 u106 106),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u63 Z2814 63),Z6123,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3560,(R (R Z7068 u24 24) u88 88),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3813,(R (R (R Z7404 u24 24) u88 88) u104 104),(R u65 Z237 65)⟩,⟨Z1051,(R Z4920 u76 76),Z1051,Z1051⟩,⟨(R u44 Z2140 44),Z5600,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3080,Z6442,Z3080,Z3080⟩⟩,⟨⟨(R u65 Z440 65),Z4122,(R Z7580 u94 94),(R u65 Z440 65)⟩,⟨(R u90 Z1271 90),(R (R Z5041 u76 76) u106 106),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u102 Z2394 102),(R (R Z5819 u106 106) u112 112),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3238 63),(R Z6720 u94 94),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z695,Z4534,Z695,Z695⟩,⟨Z1447,(R Z5179 u112 112),Z1447,Z1447⟩,⟨(R u100 Z2681 100),Z5999,(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3395,(R (R Z6918 u24 24) u88 88),Z3395,Z3395⟩⟩,⟨⟨(R Z886 u26 26),Z4783,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨Z1871,Z5341,Z1871,Z1871⟩,⟨Z2862,(R (R Z6180 u24 24) u88 88),Z2862,Z2862⟩,⟨Z3598,(R Z7156 u104 104),Z3598,Z3598⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3616,(R Z7177 u94 94),(R u1 Z6 1)⟩,⟨(R (R Z913 u66 66) u114 114),(R Z4792 u106 106),(R (R Z913 u66 66) u114 114),(R (R Z913 u66 66) u114 114)⟩,⟨(R u102 Z1899 102),Z5355,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R Z2882 u24 24),Z6203,(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨Z249,Z3826,(R Z7412 u94 94),Z249⟩,⟨Z1059,(R Z4926 u76 76),Z1059,Z1059⟩,⟨(R u44 Z2149 44),Z5607,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u44 Z3091 44),(R Z6468 u104 104),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u65 Z450 65),Z4146,(R Z7605 u104 104),(R u65 Z450 65)⟩,⟨(R u90 Z1316 90),(R (R Z5047 u76 76) u112 112),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5825,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3249 127),Z6731,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z708,(R Z4622 u106 106),Z708,Z708⟩,⟨Z1465,(R Z5189 u112 112),Z1465,Z1465⟩,⟨(R u100 Z2692 100),Z6007,(R u100 Z2692 100),(R u100 Z2692 100)⟩,⟨Z3415,Z6942,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3680,(R (R Z7212 u24 24) u88 88),(R u1 Z40 1)⟩,⟨Z963,Z4851,Z963,Z963⟩,⟨(R u102 (R u98 Z1968 98) 102),Z5396,(R u102 (R u98 Z1968 98) 102),(R u102 (R u98 Z1968 98) 102)⟩,⟨(R u49 Z2930 49),Z6280,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u102 Z288 102),Z3873,(R (R (R Z7501 u24 24) u88 88) u94 94),(R u102 Z288 102)⟩,⟨Z1086,(R Z4949 u76 76),Z1086,Z1086⟩,⟨(R u44 Z2245 44),(R Z5659 u112 112),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u63 Z3127 63),(R Z6574 u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z513 15),Z4246,Z7663,(R u15 Z513 15)⟩,⟨Z1341,Z5071,Z1341,Z1341⟩,⟨(R u49 Z2524 49),(R Z5845 u106 106),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3266 63),Z6767,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4686,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1515,Z5236,Z1515,Z1515⟩,⟨(R u113 Z2744 113),(R (R Z6047 u24 24) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3489,Z6967,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3729,(R Z7246 u94 94),(R u65 Z129 65)⟩,⟨Z990,(R Z4887 u106 106),Z990,Z990⟩,⟨Z2029,Z5415,Z2029,Z2029⟩,⟨(R Z2988 u26 26),(R (R (R Z6359 u24 24) u88 88) u94 94),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u79 Z341 79),Z3982,(R (R (R Z7521 u24 24) u88 88) u94 94),(R u79 Z341 79)⟩,⟨(R (R Z1128 u88 88) u94 94),(R (R Z4987 u76 76) u112 112),(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨Z2304,(R Z5703 u112 112),Z2304,Z2304⟩,⟨Z3189,Z6624,Z3189,Z3189⟩⟩,⟨⟨(R u44 Z581 44),Z4322,(R (R Z7705 u94 94) u104 104),(R u44 Z581 44)⟩,⟨Z1390,Z5124,Z1390,Z1390⟩,⟨(R u49 Z2596 49),(R Z5863 u112 112),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3317,(R (R Z6805 u24 24) u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z759 15),(R Z4740 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1630 u24 24),Z5266,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u102 Z2787 102),Z6088,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3528,Z7012,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3769,(R (R Z7319 u24 24) u88 88),(R u100 Z186 100)⟩,⟨(R Z1018 u88 88),(R Z4905 u76 76),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z2121,(R Z5491 u106 106),Z2121,Z2121⟩,⟨(R u127 Z3049 127),(R (R Z6394 u24 24) u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z401 u104 104),(R Z4070 u76 76),(R (R (R Z7551 u24 24) u88 88) u104 104),(R Z401 u104 104)⟩,⟨Z1235,(R (R Z5029 u76 76) u106 106),Z1235,Z1235⟩,⟨Z2355,(R Z5739 u112 112),Z2355,Z2355⟩,⟨Z3220,Z6691,Z3220,Z3220⟩⟩,⟨⟨(R u79 Z659 79),Z4462,(R Z7731 u94 94),(R u79 Z659 79)⟩,⟨(R u90 Z1421 90),Z5167,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2658,Z5970,Z2658,Z2658⟩,⟨Z3359,Z6884,Z3359,Z3359⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4766,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u100 Z1797 100),Z5306,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u127 Z2834 127),(R Z6142 u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3578,(R (R Z7087 u24 24) u88 88),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3620,(R Z7191 u94 94),(R u1 Z12 1)⟩,⟨Z925,Z4798,Z925,Z925⟩,⟨(R u102 Z1906 102),Z5361,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2886,Z6210,Z2886,Z2886⟩⟩,⟨⟨Z268,Z3832,(R Z7440 u94 94),Z268⟩,⟨Z1069,(R (R Z4933 u76 76) u112 112),Z1069,Z1069⟩,⟨(R u44 Z2191 44),Z5630,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3106,Z6492,Z3106,Z3106⟩⟩,⟨⟨Z460,Z4178,Z7627,Z460⟩,⟨(R u90 Z1323 90),(R (R Z5052 u76 76) u112 112),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5832 u112 112),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3253 127),(R Z6741 u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z719,Z4646,Z719,Z719⟩,⟨(R Z1494 u94 94),Z5197,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2701 49),Z6019,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3432,(R (R (R Z6948 u24 24) u88 88) u94 94),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3691,Z7229,(R u1 Z89 1)⟩,⟨Z967,Z4857,Z967,Z967⟩,⟨Z1977,(R Z5400 u106 106),Z1977,Z1977⟩,⟨(R u113 Z2946 113),(R (R Z6294 u24 24) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z300,Z3878,(R (R Z7506 u24 24) u88 88),Z300⟩,⟨Z1096,(R Z4954 u76 76),Z1096,Z1096⟩,⟨(R u44 Z2252 44),(R Z5680 u106 106),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u127 Z3151 127),Z6588,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z524 15),Z4266,(R Z7669 u104 104),(R u15 Z524 15)⟩,⟨Z1356,Z5083,Z1356,Z1356⟩,⟨(R u113 Z2534 113),(R (R Z5849 u106 106) u112 112),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3270 63),(R (R Z6779 u24 24) u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4710 u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5245,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2755,Z6056,Z2755,Z2755⟩,⟨Z3496,Z6973,Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z146,Z3739,(R (R Z7293 u24 24) u88 88),Z146⟩,⟨(R Z996 u24 24),Z4892,(R Z996 u24 24),(R Z996 u24 24)⟩,⟨Z2050,(R Z5436 u106 106),Z2050,Z2050⟩,⟨Z2992,(R (R Z6370 u24 24) u88 88),Z2992,Z2992⟩⟩,⟨⟨Z349,Z4002,(R (R Z7536 u24 24) u88 88),Z349⟩,⟨(R Z1150 u24 24),(R Z4991 u76 76),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2326,Z5707,Z2326,Z2326⟩,⟨Z3197,(R Z6638 u104 104),Z3197,Z3197⟩⟩,⟨⟨Z618,(R Z4342 u106 106),(R (R Z7712 u94 94) u104 104),Z618⟩,⟨Z1399,(R Z5131 u106 106),Z1399,Z1399⟩,⟨(R u113 Z2621 113),Z5868,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3321,Z6815,Z3321,Z3321⟩⟩,⟨⟨(R u15 Z763 15),(R Z4746 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1655 u94 94),Z5289,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2794,Z6102,Z2794,Z2794⟩,⟨Z3540,Z7031,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3793,(R Z7349 u94 94),(R u1 Z201 1)⟩,⟨(R Z1022 u88 88),(R Z4910 u76 76),(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨(R (R Z2130 u97 97) u106 106),(R Z5503 u112 112),(R (R Z2130 u97 97) u106 106),(R (R Z2130 u97 97) u106 106)⟩,⟨(R u127 Z3057 127),(R (R Z6399 u24 24) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R (R Z4094 u76 76) u106 106),(R (R Z7561 u24 24) u88 88),(R (R Z405 u88 88) u104 104)⟩,⟨(R Z1259 u26 26),(R Z5034 u76 76),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2364,(R Z5748 u112 112),Z2364,Z2364⟩,⟨(R Z3227 u94 94),Z6703,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨Z688,Z4494,Z7839,Z688⟩,⟨Z1427,Z5171,Z1427,Z1427⟩,⟨(R Z2670 u36 36),Z5980,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3373,Z6901,Z3373,Z3373⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4772,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1808,Z5310,Z1808,Z1808⟩,⟨(R u127 Z2846 127),Z6159,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3586,(R (R Z7093 u24 24) u88 88),Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3647,(R (R Z7202 u24 24) u88 88),(R u65 Z26 65)⟩,⟨Z941,Z4827,Z941,Z941⟩,⟨Z1917,(R Z5369 u112 112),Z1917,Z1917⟩,⟨(R (R Z2908 u88 88) u104 104),Z6228,(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R Z272 u38 38),Z3847,(R (R (R Z7490 u24 24) u88 88) u94 94),(R Z272 u38 38)⟩,⟨Z1074,(R Z4937 u76 76),Z1074,Z1074⟩,⟨Z2230,(R Z5636 u106 106),Z2230,Z2230⟩,⟨Z3115,(R (R Z6508 u94 94) u104 104),Z3115,Z3115⟩⟩,⟨⟨Z481,Z4194,(R Z7635 u94 94),Z481⟩,⟨(R u90 Z1330 90),(R Z5056 u76 76),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u49 Z2509 49),Z5836,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3257 127),(R (R Z6750 u24 24) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z723 u94 94),(R (R Z4659 u106 106) u112 112),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1499,(R Z5204 u112 112),Z1499,Z1499⟩,⟨(R u49 Z2719 49),Z6031,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3456,(R (R Z6953 u24 24) u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3697,Z7236,(R u1 Z104 1)⟩,⟨Z973,(R Z4879 u112 112),Z973,Z973⟩,⟨Z2002,Z5405,Z2002,Z2002⟩,⟨(R u113 Z2955 113),Z6328,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z314 15),Z3882,(R (R Z7511 u24 24) u88 88),(R u15 Z314 15)⟩,⟨Z1109,(R Z4963 u76 76),Z1109,Z1109⟩,⟨(R u44 Z2261 44),(R Z5688 u106 106),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u127 Z3162 127),Z6600,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4294,Z7683,(R u79 Z555 79)⟩,⟨Z1366,Z5087,Z1366,Z1366⟩,⟨(R u49 Z2542 49),(R Z5853 u112 112),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3274 63),(R (R (R Z6795 u24 24) u88 88) u94 94),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4726,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5254 u112 112),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2774 u38 38),Z6070,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3510,Z6979,Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z162,Z3756,(R (R (R Z7309 u24 24) u88 88) u94 94),Z162⟩,⟨Z1004,Z4897,Z1004,Z1004⟩,⟨(R (R Z2056 u36 36) u38 38),(R Z5450 u112 112),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R (R Z3012 u106 106) u114 114),(R (R (R Z6375 u24 24) u88 88) u104 104),(R (R Z3012 u106 106) u114 114),(R (R Z3012 u106 106) u114 114)⟩⟩,⟨⟨Z366,Z4038,(R (R Z7542 u24 24) u88 88),Z366⟩,⟨Z1167,(R Z5001 u76 76),Z1167,Z1167⟩,⟨Z2344,Z5730,Z2344,Z2344⟩,⟨Z3202,(R Z6647 u104 104),Z3202,Z3202⟩⟩,⟨⟨(R u15 Z634 15),Z4362,(R (R Z7717 u94 94) u104 104),(R u15 Z634 15)⟩,⟨Z1403,Z5137,Z1403,Z1403⟩,⟨(R u113 Z2632 113),Z5872,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3326,Z6827,Z3326,Z3326⟩⟩,⟨⟨(R u15 Z767 15),(R Z4750 u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5293 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2806,(R (R Z6116 u24 24) u88 88),Z2806,Z2806⟩,⟨Z3555,Z7049,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3800,Z7393,(R u65 Z225 65)⟩,⟨Z1032,(R (R Z4917 u76 76) u112 112),Z1032,Z1032⟩,⟨(R Z2135 u97 97),Z5587,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3068,(R Z6422 u104 104),Z3068,Z3068⟩⟩,⟨⟨(R u1 Z426 1),(R Z4110 u76 76),(R (R Z7565 u24 24) u88 88),(R u1 Z426 1)⟩,⟨(R u90 Z1265 90),(R (R (R Z5038 u76 76) u106 106) u112 112),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u102 Z2382 102),Z5752,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3234 63),Z6716,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z692,Z4522,Z692,Z692⟩,⟨(R u90 Z1435 90),(R Z5175 u106 106),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨Z2678,Z5994,Z2678,Z2678⟩,⟨Z3380,(R Z6910 u104 104),Z3380,Z3380⟩⟩,⟨⟨Z876,(R Z4780 u112 112),Z876,Z876⟩,⟨(R u100 Z1854 100),(R Z5320 u106 106),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u127 Z2852 127),Z6168,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3594,(R (R Z7121 u94 94) u104 104),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3663,(R (R Z7207 u24 24) u88 88),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z951,Z4838,Z951,Z951⟩,⟨(R u102 (R u98 Z1957 98) 102),(R Z5390 u106 106),(R u102 (R u98 Z1957 98) 102),(R u102 (R u98 Z1957 98) 102)⟩,⟨Z2912,Z6244,Z2912,Z2912⟩⟩,⟨⟨Z281,Z3860,(R (R Z7497 u24 24) u88 88),Z281⟩,⟨Z1082,(R Z4944 u76 76),Z1082,Z1082⟩,⟨(R Z2238 u108 108),Z5650,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3121 u108 108),(R Z6532 u94 94),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R Z485 u26 26),(R Z4226 u106 106),(R Z7641 u94 94),(R Z485 u26 26)⟩,⟨(R (R u90 Z1337 90) u94 94),Z5062,(R (R u90 Z1337 90) u94 94),(R (R u90 Z1337 90) u94 94)⟩,⟨(R u49 Z2514 49),(R Z5841 u106 106),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3261 127),Z6760,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4666 u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1508,Z5209,Z1508,Z1508⟩,⟨(R u113 Z2733 113),Z6042,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3464,(R (R Z6958 u24 24) u88 88),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3706,(R (R Z7241 u94 94) u104 104),(R u65 Z118 65)⟩,⟨Z980,(R Z4883 u106 106),Z980,Z980⟩,⟨(R Z2024 u104 104),Z5411,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2965,(R (R Z6354 u24 24) u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z331 79),Z3911,(R (R (R Z7516 u24 24) u88 88) u94 94),(R u79 Z331 79)⟩,⟨(R (R Z1124 u88 88) u94 94),(R Z4980 u76 76),(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨(R u44 (R Z2268 u36 36) 44),(R Z5692 u106 106),(R u44 (R Z2268 u36 36) 44),(R u44 (R Z2268 u36 36) 44)⟩,⟨(R u127 Z3166 127),Z6615,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u44 Z574 44),Z4309,(R (R Z7698 u94 94) u104 104),(R u44 Z574 44)⟩,⟨Z1381,Z5100,Z1381,Z1381⟩,⟨(R u49 Z2548 49),(R Z5858 u112 112),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3295 127),(R (R Z6800 u24 24) u88 88),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4735 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1606,Z5262,Z1606,Z1606⟩,⟨(R Z2779 u38 38),(R Z6076 u104 104),(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3522,(R Z6986 u94 94),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3762,(R (R Z7314 u24 24) u88 88),(R Z166 u36 36)⟩,⟨Z1011,Z4901,Z1011,Z1011⟩,⟨Z2096,(R Z5481 u106 106),Z2096,Z2096⟩,⟨(R u63 Z3035 63),(R (R Z6386 u24 24) u88 88),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R Z378 u24 24),(R Z4051 u76 76),(R (R (R Z7546 u24 24) u88 88) u104 104),(R Z378 u24 24)⟩,⟨(R Z1177 u88 88),(R (R Z5008 u76 76) u112 112),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2349,(R (R Z5734 u106 106) u112 112),Z2349,Z2349⟩,⟨Z3211,Z6663,Z3211,Z3211⟩⟩,⟨⟨(R u79 Z648 79),Z4438,(R Z7727 u94 94),(R u79 Z648 79)⟩,⟨Z1413,Z5145,Z1413,Z1413⟩,⟨(R u113 Z2636 113),Z5959,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3352,(R Z6865 u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z792 79),(R Z4761 u106 106),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1787 u36 36),(R Z5297 u106 106),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u63 Z2815 63),Z6135,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3561,(R (R Z7082 u24 24) u88 88),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3814,(R (R Z7407 u24 24) u88 88),(R u65 Z238 65)⟩,⟨Z1052,(R Z4921 u76 76),Z1052,Z1052⟩,⟨Z2142,(R Z5601 u106 106),Z2142,Z2142⟩,⟨Z3082,Z6444,Z3082,Z3082⟩⟩,⟨⟨(R u65 Z441 65),Z4126,(R (R Z7581 u94 94) u104 104),(R u65 Z441 65)⟩,⟨Z1273,(R (R Z5043 u76 76) u112 112),Z1273,Z1273⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z5820 u106 106),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u63 Z3239 63),Z6723,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z696,(R Z4538 u112 112),Z696,Z696⟩,⟨Z1452,(R Z5183 u112 112),Z1452,Z1452⟩,⟨Z2682,Z6000,Z2682,Z2682⟩,⟨Z3397,(R Z6921 u94 94),Z3397,Z3397⟩⟩,⟨⟨Z887,Z4784,Z887,Z887⟩,⟨(R Z1892 u38 38),Z5344,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2871,Z6182,Z2871,Z2871⟩,⟨Z3602,Z7159,Z3602,Z3602⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38041 ok38041)
