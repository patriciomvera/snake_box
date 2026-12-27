import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1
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
private def s26650 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424633) (lf 57349) (lf 57349)) (node (lf 1564815) (lf 136349911810076) (lf 1564815) (lf 1564815)) (node (lf 15906480269) (lf 1044946177043005514) (lf 15906480269) (lf 15906480269)) (node (lf 16712130743) (lf 7453367414664683094076) (lf 16712130743) (lf 16712130743))) (node (node (lf 13745036271621) (lf 878304192388087836) (lf 13745036271621) (lf 13745036271621)) (node (lf 1400997) (lf 138553095848026) (lf 1400997) (lf 1400997)) (node (lf 136354006220952) (lf 8707691939896383438856) (lf 136354006220952) (lf 136354006220952)) (lf 1056887)) (node (node (lf 3422773267) (lf 1135014320695902262) (lf 3422773267) (lf 3422773267)) (node (lf 136901614297241) (lf 860277698176778252) (lf 136901614297241) (lf 136901614297241)) (node (lf 1990851) (lf 972867689397911572) (lf 1990851) (lf 1990851)) (lf 3408153)) (node (node (lf 7969714099905612644488) (lf 1135030262339436640) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1026932878448541828) (lf 891817740720455718) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9224444023324234301610) (lf 1044953871812460580) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3342663))) (node (node (node (lf 1204359) (lf 3441023) (lf 1204359) (lf 1204359)) (node (lf 1335331) (lf 112155286896686) (lf 1335331) (lf 1335331)) (node (lf 8781650092016033906830) (lf 14496464991) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13872528070710125199416) (lf 7453376426261984362564) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 5033517067) (lf 1335342) (lf 5033517067) (lf 5033517067)) (node (lf 25841409253391) (lf 112157702848576) (lf 25841409253391) (lf 25841409253391)) (node (lf 16980336845) (lf 972892977360420872) (lf 16980336845) (lf 16980336845)) (lf 1958111)) (node (node (lf 10182728842672787832836) (lf 1135014320964337722) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 7010609527555859234970) (lf 945860934504169484) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 15906676933) (lf 7305739396888977145876) (lf 15906676933) (lf 15906676933)) (lf 3260709)) (node (node (lf 12550627475) (lf 12214255632) (lf 12550627475) (lf 12550627475)) (node (lf 1035941177349128326) (lf 93466273767466) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1135037413930598604) (lf 945847188998209574) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3162451))) (node (node (node (lf 4630618117) (lf 1335312) (lf 4630618117) (lf 4630618117)) (node (lf 1876133) (lf 138550948364346) (lf 1876133) (lf 1876133)) (node (lf 1089990970954113218) (lf 630578722407284744) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8255332443) (lf 1044953874094161990) (lf 8255332443) (lf 8255332443))) (node (node (lf 9887580933094851559428) (lf 12482797626) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1089973376620322978) (lf 1135019264605814860) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1843423) (lf 765688910251900940) (lf 1843423) (lf 1843423)) (lf 3162371)) (node (node (lf 10268893319) (lf 13087146056) (lf 10268893319) (lf 10268893319)) (node (lf 16980091037) (lf 882810540257738772) (lf 16980091037) (lf 16980091037)) (node (lf 16040911015) (lf 8707745989688981749780) (lf 16040911015) (lf 16040911015)) (lf 3408175)) (node (node (lf 10478020867438799912972) (lf 136347495432208) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 99740291179273090748661770) (lf 118759604346936) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1990771) (lf 8560136024794692288562) (lf 1990771) (lf 1990771)) (lf 3408225))) (node (node (node (lf 2617368583) (lf 138551552344080) (lf 2617368583) (lf 2617368583)) (node (lf 1515685) (lf 16643981384) (lf 1515685) (lf 1515685)) (node (lf 135804250415303) (lf 972868788104249352) (lf 135804250415303) (lf 135804250415303)) (node (lf 68727732019261) (lf 129756868542572) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 3154239495) (lf 15033983072) (lf 3154239495) (lf 3154239495)) (node (lf 100617327796375) (lf 860280996443275272) (lf 100617327796375) (lf 100617327796375)) (node (lf 942183) (lf 8560181039900245147660) (lf 942183) (lf 942183)) (lf 3293449)) (node (node (lf 84122774184073) (lf 1135020366734786638) (lf 84122774184073) (lf 84122774184073)) (node (lf 565315) (lf 891817740586237988) (lf 565315) (lf 565315)) (node (lf 136355080093924) (lf 6936777502612443775012) (lf 136355080093924) (lf 136355080093924)) (lf 3375425)) (node (node (lf 778273) (lf 136349643374616) (lf 778273) (lf 778273)) (node (lf 1495254455082893380) (lf 945863686705791044) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 8389599349) (lf 8707746009480191049784) (lf 8389599349) (lf 8389599349)) (lf 3178861)))) (node (node (node (node (lf 90119) (lf 3539321) (lf 90119) (lf 90119)) (node (lf 4362346525) (lf 12214255662) (lf 4362346525) (lf 4362346525)) (node (lf 15906480269) (lf 111058459811914) (lf 15906480269) (lf 15906480269)) (node (lf 16577781943) (lf 8707746011679214305340) (lf 16577781943) (lf 16577781943))) (node (node (lf 9740205143286557491204) (lf 918841536836894748) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11476967565) (lf 16643981424) (lf 11476967565) (lf 11476967565)) (node (lf 12765696389844703002650) (lf 7453331357280361742344) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 1007727)) (node (node (lf 10403094675) (lf 918841538850160698) (lf 10403094675) (lf 10403094675)) (node (lf 33539064487979) (lf 765688908842614796) (lf 33539064487979) (lf 33539064487979)) (node (lf 7852597349) (lf 7231871355800711905300) (lf 7852597349) (lf 7852597349)) (lf 3391773)) (node (node (lf 7969822190145161560200) (lf 138549404860528) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 43435608825863) (lf 1062954526560845862) (lf 43435608825863) (lf 43435608825863)) (node (lf 68727060930661) (lf 6936777503711955402790) (lf 68727060930661) (lf 68727060930661)) (lf 3162443))) (node (node (node (lf 1335435) (lf 107212584542232) (lf 1335435) (lf 1335435)) (node (lf 417827) (lf 112162400469046) (lf 417827) (lf 417827)) (node (lf 15034073292) (lf 127556167565416) (lf 15034073292) (lf 15034073292)) (node (lf 141303956185273) (lf 909834884653596740) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 13624254603) (lf 107214866432046) (lf 13624254603) (lf 13624254603)) (node (lf 11142328850567594852366) (lf 138546787516480) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 15101173917) (lf 118756383555592) (lf 15101173917) (lf 15101173917)) (lf 8658067569)) (node (node (lf 702645114753925252) (lf 117658683621440) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 9224227823600260169882) (lf 1044940126306500620) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892455) (lf 8560117993903508357140) (lf 1892455) (lf 1892455)) (lf 3211559)) (node (node (lf 8043618171440365453450) (lf 13690830864) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 40136939708425) (lf 891817741525762098) (lf 40136939708425) (lf 40136939708425)) (node (lf 7584211023) (lf 972878685990748202) (lf 7584211023) (lf 7584211023)) (lf 3391829))) (node (node (node (lf 9463472261) (lf 107214866432016) (lf 9463472261) (lf 9463472261)) (node (lf 10846928735012479320070) (lf 14362001472) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8929206034056095482002) (lf 7231790284410349322248) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980599027) (lf 1062958371496099910) (lf 16980599027) (lf 16980599027))) (node (node (lf 9887797112474236461060) (lf 548928) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 1499191) (lf 1135043453861691504) (lf 1499191) (lf 1499191)) (node (lf 1843297) (lf 972878683977482252) (lf 1843297) (lf 1843297)) (lf 3227907)) (node (node (lf 14429642899) (lf 1008918477656555596) (lf 14429642899) (lf 14429642899)) (node (lf 516155) (lf 118760074805268) (lf 516155) (lf 516155)) (node (lf 9076870068535266164902) (lf 891794097865015316) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3162419)) (node (node (lf 10537361549) (lf 702645109585575960) (lf 10537361549) (lf 10537361549)) (node (lf 129207314800843) (lf 1062954527768805432) (lf 129207314800843) (lf 129207314800843)) (node (lf 7986896947) (lf 7748524321546269409330) (lf 7986896947) (lf 7986896947)) (lf 3514795))) (node (node (node (lf 10134560903) (lf 878304192119652376) (lf 10134560903) (lf 10134560903)) (node (lf 1908921) (lf 136353133035596) (lf 1908921) (lf 1908921)) (node (lf 135804116066455) (lf 8560054936911655288840) (lf 135804116066455) (lf 135804116066455)) (lf 68727329366077)) (node (node (lf 113259295359110) (lf 16643981347) (lf 113259295359110) (lf 113259295359110)) (node (lf 9076653869361651826838) (lf 882810539452432392) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 942115) (lf 972892977628856332) (lf 942115) (lf 942115)) (lf 3244301)) (node (node (lf 119307280507017) (lf 117658683834454) (lf 119307280507017) (lf 119307280507017)) (node (lf 1614019) (lf 118758262431780) (lf 1614019) (lf 1614019)) (node (lf 7315742795) (lf 7231952429390097743908) (lf 7315742795) (lf 7315742795)) (lf 3506497)) (node (node (lf 188431) (lf 918817891968155672) (lf 188431) (lf 188431)) (node (lf 15906480331) (lf 1062957271447494724) (lf 15906480331) (lf 15906480331)) (node (lf 2023543) (lf 8560181064089500958776) (lf 2023543) (lf 2023543)) (lf 3342701)))) (node (node (node (node (lf 548883) (lf 3391869) (lf 548883) (lf 548883)) (node (lf 6509830169) (lf 13690830894) (lf 6509830169) (lf 6509830169)) (node (lf 12322920488879339945998) (lf 1062964968028889170) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 66528440295481) (lf 891816088097570876) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10268778629) (lf 1008895937198424092) (lf 10268778629) (lf 10268778629)) (node (lf 1351821) (lf 918834387058524214) (lf 1351821) (lf 1351821)) (node (lf 14698569883) (lf 8707709954294892953608) (lf 14698569883) (lf 14698569883)) (lf 2105591)) (node (node (lf 14161207443) (lf 963877535123947578) (lf 14161207443) (lf 14161207443)) (node (lf 32439015923739) (lf 860290892316508172) (lf 32439015923739) (lf 32439015923739)) (node (lf 7315693637) (lf 972870987932844052) (lf 7315693637) (lf 7315693637)) (lf 3408159)) (node (node (lf 6107144219) (lf 10200743952) (lf 6107144219) (lf 6107144219)) (node (lf 98530627489893313900199942) (lf 860288695306485802) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13429788193594314408036) (lf 7231970444888118886438) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3293515))) (node (node (node (lf 7158066364012550996100) (lf 117660831105059) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1466531) (lf 136351656640566) (lf 1466531) (lf 1466531)) (node (lf 6107619411) (lf 5460866824533992112136) (lf 6107619411) (lf 6107619411)) (node (lf 1121531562716496056) (lf 1062968272469459012) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 13624369291) (lf 119859854393390) (lf 13624369291) (lf 13624369291)) (node (lf 63225878470707) (lf 1008923970718318664) (lf 63225878470707) (lf 63225878470707)) (node (lf 123159933714588) (lf 6936642381429482881036) (lf 123159933714588) (lf 123159933714588)) (lf 8658034785)) (node (node (lf 85772108734596) (lf 136350381572160) (lf 85772108734596) (lf 85772108734596)) (node (lf 68723570860061) (lf 105012756643852) (lf 68723570860061) (lf 68723570860061)) (node (lf 7449927719) (lf 7453331363877431509012) (lf 7449927719) (lf 7449927719)) (lf 3326247)) (node (node (lf 18143888187405) (lf 15033171984) (lf 18143888187405) (lf 18143888187405)) (node (lf 1663051) (lf 105015306780722) (lf 1663051) (lf 1663051)) (node (lf 7449731119) (lf 972886382572257322) (lf 7449731119) (lf 7449731119)) (lf 3424599))) (node (node (node (lf 13221601413) (lf 117660831105040) (lf 13221601413) (lf 13221601413)) (node (lf 15503646887) (lf 16643981376) (lf 15503646887) (lf 15503646887)) (node (lf 7852302357) (lf 6789140484234552836104) (lf 7852302357) (lf 7852302357)) (node (lf 16846315739) (lf 1062960570519355466) (lf 16846315739) (lf 16846315739))) (node (node (lf 13758603405) (lf 1597512) (lf 13758603405) (lf 13758603405)) (node (lf 65424767508519) (lf 105015709261880) (lf 65424767508519) (lf 65424767508519)) (node (lf 1585337444088922144) (lf 7453331359479384997900) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 3318163)) (node (node (lf 1253401) (lf 1117004870861127756) (lf 1253401) (lf 1253401)) (node (lf 1564855) (lf 1062930883168428052) (lf 1564855) (lf 1564855)) (node (lf 66528037642341) (lf 972892978165727252) (lf 66528037642341) (lf 66528037642341)) (lf 3178809)) (node (node (lf 10805813389) (lf 10201071640) (lf 10805813389) (lf 10805813389)) (node (lf 8634004080183119200394) (lf 945860937725395004) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16577880243) (lf 8560235103986494619698) (lf 16577880243) (lf 16577880243)) (lf 3228003))) (node (node (node (lf 13355835527) (lf 1008913529116033048) (lf 13355835527) (lf 13355835527)) (node (lf 32438747488267) (lf 13825343566) (lf 32438747488267) (lf 32438747488267)) (node (lf 9076798001593970114710) (lf 7748434226463977652232) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 14020102025498824900668)) (node (node (lf 1224988445433233416) (lf 16912449603) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 66524816023607) (lf 118760074706952) (lf 66524816023607) (lf 66524816023607)) (node (lf 1990885) (lf 1044912087149379596) (lf 1990885) (lf 1990885)) (lf 3408145)) (node (node (lf 119307817394325) (lf 119857707090010) (lf 119307817394325) (lf 119307817394325)) (node (lf 1613893) (lf 105014367256612) (lf 1613893) (lf 1613893)) (node (lf 7181262891) (lf 7305793448880598712356) (lf 7181262891) (lf 7181262891)) (lf 3195205)) (node (node (lf 1319063) (lf 10469507100) (lf 1319063) (lf 1319063)) (node (lf 15906480331) (lf 118760544919622) (lf 15906480331) (lf 15906480331)) (node (lf 8121147447) (lf 972892980581646392) (lf 8121147447) (lf 8121147447)) (lf 3441009)))) (node (node (node (node (lf 1204357) (lf 3539325) (lf 1204357) (lf 1204357)) (node (lf 10805813401) (lf 16643981358) (lf 10805813401) (lf 10805813401)) (node (lf 13893197967) (lf 129756869156972) (lf 13893197967) (lf 13893197967)) (node (lf 13872528070710259515496) (lf 1044953873423073340) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1812045835) (lf 1116999920441557020) (lf 1812045835) (lf 1812045835)) (node (lf 1941645) (lf 8265123232001670463546) (lf 1941645) (lf 1941645)) (node (lf 9224371956382669815962) (lf 882780301540491272) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 2056431)) (node (node (lf 1220629) (lf 107214866874426) (lf 1220629) (lf 1220629)) (node (lf 103916399648939) (lf 891817738975625228) (lf 103916399648939) (lf 103916399648939)) (node (lf 6778560549) (lf 972875385979420692) (lf 6778560549) (lf 6778560549)) (lf 3522847)) (node (node (lf 10537361555) (lf 85766202163216) (lf 10537361555) (lf 10537361555)) (node (lf 127008023109831) (lf 118758665084970) (lf 127008023109831) (lf 127008023109831)) (node (lf 15906726093) (lf 7748515307749944885286) (lf 15906726093) (lf 15906726093)) (lf 3440975))) (node (node (node (lf 2483101701) (lf 107212584452112) (lf 2483101701) (lf 2483101701)) (node (lf 1315106069256880132) (lf 112162668904506) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 6107586579) (lf 7231754255613330292744) (lf 6107586579) (lf 6107586579)) (node (lf 8389615731) (lf 1062957271984472132) (lf 8389615731) (lf 8389615731))) (node (node (lf 15944059559947) (lf 12215148598) (lf 15944059559947) (lf 15944059559947)) (node (lf 11289920815357025861650) (lf 9150548943038434689100) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 794719) (lf 8707529812508821061644) (lf 794719) (lf 794719)) (lf 8657838145)) (node (node (lf 3691175955) (lf 113262784528456) (lf 3691175955) (lf 3691175955)) (node (lf 1423205656064114716) (lf 860280997248581652) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 16040927463) (lf 846758101591228436) (lf 16040927463) (lf 16040927463)) (lf 3260715)) (node (node (lf 10477894764999764770828) (lf 4832362512) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 58829979639883) (lf 882810542673657912) (lf 58829979639883) (lf 58829979639883)) (node (lf 1657386792662171752) (lf 7231952437086679138354) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3391835))) (node (node (node (lf 7231862348606289805445) (lf 10939662352) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1368201) (lf 14362001480) (lf 1368201) (lf 1368201)) (node (lf 12617996332616565440534) (lf 7748371176069194350600) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16846119099) (lf 8707908153360427843666) (lf 16846119099) (lf 16846119099))) (node (node (lf 1140973575) (lf 14362894422) (lf 1140973575) (lf 1140973575)) (node (lf 65424633258007) (lf 630578720997998600) (lf 65424633258007) (lf 65424633258007)) (node (lf 1843361) (lf 972885281047347212) (lf 1843361) (lf 1843361)) (lf 3383707)) (node (node (lf 31338296188937) (lf 981897981551394894) (lf 31338296188937) (lf 31338296188937)) (node (lf 96718788228421268288241696) (lf 860285396368900132) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 13282160193960349040712) (lf 118757188861972) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3391803)) (node (node (lf 6936696433977169445004) (lf 117657945423896) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 59928551710789) (lf 1062954528037240892) (lf 59928551710789) (lf 59928551710789)) (node (lf 1126035163082014898) (lf 7453367412465659838520) (lf 1126035163082014898) (lf 1126035163082014898)) (lf 3211625))) (node (node (node (lf 7305658333200028598407) (lf 107212853067804) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 10994736881380117200906) (lf 14362214486) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 136904298930329) (lf 7453313342881852227592) (lf 136904298930329) (lf 136904298930329)) (lf 17249050813)) (node (node (lf 1204243) (lf 981891933365026870) (lf 1204243) (lf 1204243)) (node (lf 1405189058262908952) (lf 105012488208392) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 1990887) (lf 6936714443421567451156) (lf 1990887) (lf 1990887)) (lf 3522833)) (node (node (lf 101715631349897) (lf 123156241973344) (lf 101715631349897) (lf 101715631349897)) (node (lf 125358017388738) (lf 860288695038050342) (lf 125358017388738) (lf 125358017388738)) (node (lf 15906726059) (lf 882795694703280164) (lf 15906726059) (lf 15906726059)) (lf 3162439)) (node (node (lf 1269903) (lf 117658213859356) (lf 1269903) (lf 1269903)) (node (lf 15906480325) (lf 108864469893190) (lf 15906480325) (lf 15906480325)) (node (lf 7986667575) (lf 118759604781112) (lf 7986667575) (lf 7986667575)) (lf 3539313))))) (node (node (node (node (node (lf 90117) (lf 3449251) (lf 90117) (lf 90117)) (node (lf 8191210140627507527822) (lf 138548935098396) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 15906480325) (lf 1062960575552520266) (lf 15906480325) (lf 15906480325)) (node (lf 16577880279) (lf 7748515319844572790844) (lf 16577880279) (lf 16577880279))) (node (node (lf 40133852274697) (lf 89620667170844) (lf 40133852274697) (lf 40133852274697)) (node (lf 1548459) (lf 15033303136) (lf 1548459) (lf 1548459)) (node (lf 136354476007576) (lf 828737106011947016) (lf 136354476007576) (lf 136354476007576)) (lf 1056879)) (node (node (lf 5570256915) (lf 102265520652346) (lf 5570256915) (lf 5570256915)) (node (lf 16711622809) (lf 738667311078342668) (lf 16711622809) (lf 16711622809)) (node (lf 8929278100447367282850) (lf 738671710534139924) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3424537)) (node (node (lf 7969822190145161576596) (lf 1135030264486920288) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1630279) (lf 945860936248999974) (lf 1630279) (lf 1630279)) (node (lf 1941613) (lf 118758262603812) (lf 1941613) (lf 1941613)) (lf 3424585))) (node (node (node (lf 1335431) (lf 3473791) (lf 1335431) (lf 1335431)) (node (lf 303139) (lf 102266795671606) (lf 303139) (lf 303139)) (node (lf 15101190349) (lf 1062977068226936936) (lf 15101190349) (lf 15101190349)) (node (lf 136905775456473) (lf 972886384317087812) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 9597722763) (lf 548910) (lf 9597722763) (lf 9597722763)) (node (lf 61026049810471) (lf 1135019264605519936) (lf 61026049810471) (lf 61026049810471)) (node (lf 14698520733) (lf 945830696323792904) (lf 14698520733) (lf 14698520733)) (lf 1958079)) (node (node (lf 86321931657363) (lf 112161125400640) (lf 86321931657363) (lf 86321931657363)) (node (lf 9224227824150620029098) (lf 945832893937762316) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15906676901) (lf 7453313349478921994260) (lf 15906676901) (lf 15906676901)) (lf 3309861)) (node (node (lf 12550627467) (lf 12482723856) (lf 12550627467) (lf 12550627467)) (node (lf 1035945575395639430) (lf 860290894866645042) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1957999) (lf 118758396821542) (lf 1957999) (lf 1957999)) (lf 3277139))) (node (node (node (lf 2483200005) (lf 1597456) (lf 2483200005) (lf 2483200005)) (node (lf 1368103) (lf 589888) (lf 1368103) (lf 1368103)) (node (lf 981902380672499858) (lf 6051198663690790535176) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8255332411) (lf 1062968272603676742) (lf 8255332411) (lf 8255332411))) (node (node (lf 9887797105876965343236) (lf 13087752250) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1089971177395601554) (lf 8265123247394833252438) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1827035) (lf 6936777489418304241676) (lf 1827035) (lf 1827035)) (lf 3187075)) (node (node (lf 12282175639) (lf 138551552344136) (lf 12282175639) (lf 12282175639)) (node (lf 138551150198940) (lf 891817739512496148) (lf 138551150198940) (lf 138551150198940)) (node (lf 16577781959) (lf 882786898610257940) (lf 16577781959) (lf 16577781959)) (lf 3457327)) (node (node (lf 86322065875085) (lf 112155286896656) (lf 86322065875085) (lf 86322065875085)) (node (lf 99740291233316286277107722) (lf 118760075100216) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7986913395) (lf 8707709977384637136946) (lf 7986913395) (lf 7986913395)) (lf 3440993))) (node (node (node (lf 2617434119) (lf 878287699444989976) (lf 2617434119) (lf 2617434119)) (node (lf 1351817) (lf 16912449608) (lf 1351817) (lf 1351817)) (node (lf 135804116164807) (lf 6789167505832317108232) (lf 135804116164807) (lf 135804116164807)) (node (lf 70926889558125) (lf 1062977063193772136) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 5301985295) (lf 1335408) (lf 5301985295) (lf 5301985295)) (node (lf 7010591510958326464662) (lf 860285394489851912) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 942187) (lf 891789699818504204) (lf 942187) (lf 942187)) (lf 3326217)) (node (node (lf 101715094462613) (lf 1135020368882270286) (lf 101715094462613) (lf 101715094462613)) (node (lf 581699) (lf 909832139095752740) (lf 581699) (lf 581699)) (node (lf 1925227) (lf 7453286336677250744356) (lf 1925227) (lf 1925227)) (lf 3408193)) (node (node (lf 221207) (lf 138548666662936) (lf 221207) (lf 221207)) (node (lf 1495254455082844172) (lf 118760409915460) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 8121131109) (lf 882806689819557944) (lf 8121131109) (lf 8121131109)) (lf 3195245)))) (node (node (node (node (lf 155655) (lf 3187075) (lf 155655) (lf 155655)) (node (lf 6509830173) (lf 12482723886) (lf 6509830173) (lf 6509830173)) (node (lf 1695823) (lf 118761350226002) (lf 1695823) (lf 1695823)) (node (lf 16577650871) (lf 882808888842813500) (lf 16577650871) (lf 16577650871))) (node (node (lf 9740205143287027277830) (lf 927831143905607708) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 12684976269) (lf 16912449648) (lf 12684976269) (lf 12684976269)) (node (lf 12765696389844702937114) (lf 7748479262460251439112) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 974959)) (node (node (lf 12013707411) (lf 927843788759089210) (lf 12013707411) (lf 12013707411)) (node (lf 67624059232307) (lf 860285394758287372) (lf 67624059232307) (lf 67624059232307)) (node (lf 7047258181) (lf 7748380189865518874644) (lf 7047258181) (lf 7047258181)) (lf 3473693)) (node (node (lf 1269787) (lf 138551552344176) (lf 1269787) (lf 1269787)) (node (lf 56630687899719) (lf 105014501474342) (lf 56630687899719) (lf 56630687899719)) (node (lf 62129722662989) (lf 7231952430489609371686) (lf 62129722662989) (lf 62129722662989)) (lf 3195211))) (node (node (node (lf 1597579) (lf 10939293760) (lf 1597579) (lf 1597579)) (node (lf 1351843) (lf 113261912113206) (lf 1351843) (lf 1351843)) (node (lf 1835214) (lf 127551134302303) (lf 1835214) (lf 1835214)) (node (lf 1153058410315186392) (lf 972892981386952772) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 11476787339) (lf 13086818350) (lf 11476787339) (lf 11476787339)) (node (lf 11142328850567594819598) (lf 1135043453861691456) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16980385949) (lf 1044909888126124040) (lf 16980385949) (lf 16980385949)) (lf 8658067553)) (node (node (lf 85772108734610) (lf 119857706909760) (lf 85772108734610) (lf 85772108734610)) (node (lf 1548349) (lf 1044912086343999500) (lf 1548349) (lf 1548349)) (node (lf 7986815079) (lf 8707691946493453205524) (lf 7986815079) (lf 7986815079)) (lf 3227943)) (node (node (lf 1286173) (lf 13825064976) (lf 1286173) (lf 1286173)) (node (lf 57729259986953) (lf 909832140035276850) (lf 57729259986953) (lf 57729259986953)) (node (lf 7584210991) (lf 7305793452179133595690) (lf 7584210991) (lf 7584210991)) (lf 3424597))) (node (node (node (lf 10000343173) (lf 10939269136) (lf 10000343173) (lf 10000343173)) (node (lf 10847144907794593103878) (lf 14630469696) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7852417093) (lf 7748299118475156291592) (lf 7852417093) (lf 7852417093)) (node (lf 16980599019) (lf 1044953874362597450) (lf 16980599019) (lf 16980599019))) (node (node (lf 10537246859) (lf 1597504) (lf 10537246859) (lf 10537246859)) (node (lf 31339772796967) (lf 105013293342740) (lf 31339772796967) (lf 31339772796967)) (node (lf 193522637217886) (lf 8707691942095406694412) (lf 193522637217886) (lf 193522637217886)) (lf 3252619)) (node (node (lf 12282159239) (lf 1008918479804039244) (lf 12282159239) (lf 12282159239)) (node (lf 516151) (lf 118757188689940) (lf 516151) (lf 516151)) (node (lf 1908841) (lf 972888580119150612) (lf 1908841) (lf 1908841)) (lf 3277107)) (node (node (lf 12684861595) (lf 10200924184) (lf 12684861595) (lf 12684861595)) (node (lf 120410416439435) (lf 105015709433912) (lf 120410416439435) (lf 120410416439435)) (node (lf 8255332435) (lf 7748542335944778924082) (lf 8255332435) (lf 8255332435)) (lf 3539297))) (node (node (node (lf 11208302727) (lf 89620398735384) (lf 11208302727) (lf 11208302727)) (node (lf 1908873) (lf 138552156323916) (lf 1908873) (lf 1908873)) (node (lf 8191327264458147414166) (lf 6789203534629336137736) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 14020102025499227619436)) (node (node (lf 9346855575561) (lf 16643981379) (lf 9346855575561) (lf 9346855575561)) (node (lf 9076653868811560468630) (lf 891817738707189768) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 106994141370981130044981282) (lf 1044953870201847820) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3293453)) (node (node (lf 119309428007063) (lf 117660831318102) (lf 119309428007063) (lf 119309428007063)) (node (lf 1630403) (lf 1044940127917113380) (lf 1630403) (lf 1630403)) (node (lf 7315742763) (lf 972878685588095012) (lf 7315742763) (lf 7315742763)) (lf 3522881)) (node (node (lf 778263) (lf 10469359644) (lf 778263) (lf 778263)) (node (lf 13758980237) (lf 107764958265412) (lf 13758980237) (lf 13758980237)) (node (lf 8121147507) (lf 891813889074315320) (lf 8121147507) (lf 8121147507)) (lf 3285391)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3416479) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 4362346513) (lf 13825065006) (lf 4362346513) (lf 4362346513)) (node (lf 12322920488879339913230) (lf 115461539659858) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 70926621122617) (lf 8707773033276978577468) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 83572078723204) (lf 1008913529384468508) (lf 83572078723204) (lf 83572078723204)) (node (lf 1941669) (lf 9150503894947532996662) (lf 1941669) (lf 1941669)) (node (lf 16846119115) (lf 846751504521461768) (lf 16846119115) (lf 16846119115)) (lf 2105583)) (node (node (lf 12013756563) (lf 1008908582051905594) (lf 12013756563) (lf 12013756563)) (node (lf 67623924949035) (lf 846753702135431180) (lf 67623924949035) (lf 67623924949035)) (node (lf 7315693605) (lf 765693308298412052) (lf 7315693605) (lf 7315693605)) (lf 3440927)) (node (node (lf 3959644179) (lf 83567178874896) (lf 3959644179) (lf 3959644179)) (node (lf 98531217785703672605851654) (lf 882810541734133802) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13429734148749317144652) (lf 7305757421183091310630) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3342667))) (node (node (node (lf 1089541) (lf 119859854393379) (lf 1089541) (lf 1089541)) (node (lf 1351717) (lf 138550679928886) (lf 1351717) (lf 1351717)) (node (lf 7718232147) (lf 6051162634893771505672) (lf 7718232147) (lf 7718232147)) (node (lf 9445854497302006923448) (lf 118760410087492) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 13624500363) (lf 123158389325870) (lf 13624500363) (lf 13624500363)) (node (lf 63225878437907) (lf 1008926169741606984) (lf 63225878437907) (lf 63225878437907)) (node (lf 138553499271324) (lf 7231790286609372577804) (lf 138553499271324) (lf 138553499271324)) (lf 8658034753)) (node (node (lf 1237015) (lf 138549404860480) (lf 1237015) (lf 1237015)) (node (lf 68723839311901) (lf 76973599350796) (lf 68723839311901) (lf 68723839311901)) (node (lf 7986798663) (lf 972880883537641492) (lf 7986798663) (lf 7986798663)) (lf 3162411)) (node (node (lf 33537319477269) (lf 917520) (lf 33537319477269) (lf 33537319477269)) (node (lf 50033081294923) (lf 860290895269298232) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040943823) (lf 8560181056392919564330) (lf 16040943823) (lf 16040943823)) (lf 3490135))) (node (node (node (lf 11074183301) (lf 119857706909712) (lf 11074183301) (lf 11074183301)) (node (lf 1035927981061849222) (lf 16912449600) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 186922480205844) (lf 6936714436824497684488) (lf 186922480205844) (lf 186922480205844)) (node (lf 16846315707) (lf 1044953874899468370) (lf 16846315707) (lf 16846315707))) (node (node (lf 918820095354028164) (lf 13691543628) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 65424767508503) (lf 107764958093380) (lf 65424767508503) (lf 65424767508503)) (node (lf 1585337444088922144) (lf 972880883000770572) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 3326211)) (node (node (lf 13745439023113) (lf 1135019269370642508) (lf 13745439023113) (lf 13745439023113)) (node (lf 70922862567481) (lf 105013293514772) (lf 70922862567481) (lf 70922862567481)) (node (lf 62129454227529) (lf 8560235087493820203028) (lf 62129454227529) (lf 62129454227529)) (lf 3211577)) (node (node (lf 12684894365) (lf 10201137176) (lf 12684894365) (lf 12684894365)) (node (lf 8634058123378647646346) (lf 118760075132988) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16846315731) (lf 7231970454783723536440) (lf 16846315731) (lf 16846315731)) (lf 3309923))) (node (node (node (lf 11208417415) (lf 89620399128600) (lf 11208417415) (lf 11208417415)) (node (lf 58827831894059) (lf 136353267253326) (lf 58827831894059) (lf 58827831894059)) (node (lf 136904298930391) (lf 801715508247674888) (lf 136904298930391) (lf 136904298930391)) (lf 16980599021)) (node (node (lf 1224996691971784716) (lf 100066497396790) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 66524279136281) (lf 1044940126038065160) (lf 66524279136281) (lf 66524279136281)) (node (lf 1876163) (lf 1062926485658894348) (lf 1876163) (lf 1876163)) (lf 3440913)) (node (node (lf 101715094446217) (lf 119859854573658) (lf 101715094446217) (lf 101715094446217)) (node (lf 5167980613) (lf 90167738884132) (lf 5167980613) (lf 5167980613)) (node (lf 16040960235) (lf 972885282657959972) (lf 16040960235) (lf 16040960235)) (lf 3227973)) (node (node (lf 1319055) (lf 10469572636) (lf 1319055) (lf 1319055)) (node (lf 13758980237) (lf 1044943978019749958) (lf 13758980237) (lf 13758980237)) (node (lf 7986896983) (lf 945857084602859576) (lf 7986896983) (lf 7986896983)) (lf 3457393)))) (node (node (node (node (lf 1335429) (lf 3359103) (lf 1335429) (lf 1335429)) (node (lf 15100813469) (lf 16912449582) (lf 15100813469) (lf 15100813469)) (node (lf 16040714439) (lf 129756868477023) (lf 16040714439) (lf 16040714439)) (node (lf 13872528070710259515448) (lf 1062968271932588092) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 2885787659) (lf 1134996726765027356) (lf 2885787659) (lf 2885787659)) (node (lf 12684927117) (lf 112155286896704) (lf 12684927117) (lf 12684927117)) (node (lf 15101288653) (lf 972886380290555912) (lf 15101288653) (lf 15101288653)) (lf 2056383)) (node (node (lf 1677893651) (lf 1116994973108994106) (lf 1677893651) (lf 1677893651)) (node (lf 103916399648923) (lf 891789698409218060) (lf 103916399648923) (lf 103916399648923)) (node (lf 15906709733) (lf 8560090972305744085012) (lf 15906709733) (lf 15906709733)) (lf 3178789)) (node (node (lf 10537361547) (lf 1008892084880637968) (lf 10537361547) (lf 10537361547)) (node (lf 118211393151111) (lf 1044940128319766570) (lf 118211393151111) (lf 118211393151111)) (node (lf 16980484325) (lf 972885282792177702) (lf 16980484325) (lf 16980484325)) (lf 3457359))) (node (node (node (lf 4630585349) (lf 89620666875920) (lf 4630585349) (lf 4630585349)) (node (lf 1315106069256880132) (lf 123157785346106) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 7718199315) (lf 7305541231908302716936) (lf 7718199315) (lf 7718199315)) (node (lf 8389615723) (lf 972888583474593862) (lf 8389615723) (lf 8389615723))) (node (node (lf 15944059559941) (lf 12214362166) (lf 15944059559941) (lf 15944059559941)) (node (lf 102816619585683) (lf 8265123241897275113548) (lf 102816619585683) (lf 102816619585683)) (node (lf 778331) (lf 666609718449569804) (lf 778331) (lf 778331)) (lf 17249050873)) (node (node (lf 5838659603) (lf 119859854393416) (lf 5838659603) (lf 5838659603)) (node (lf 12685107357) (lf 860285395295158292) (lf 12685107357) (lf 12685107357)) (node (lf 16577798375) (lf 7453367392674450538516) (lf 16577798375) (lf 16577798375)) (lf 3309867)) (node (node (lf 10478020867438799962132) (lf 112155286831120) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 50033081278475) (lf 891817741928415288) (lf 50033081278475) (lf 50033081278475)) (node (lf 1657395039200723052) (lf 972878686527619122) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3490139))) (node (node (node (lf 1105927) (lf 13087146000) (lf 1105927) (lf 1105927)) (node (lf 1908903) (lf 14630469704) (lf 1908903) (lf 1908903)) (node (lf 12618104422856248672278) (lf 972867688592605192) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9298289549712696230074) (lf 1044950570056351826) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 3154255887) (lf 14631067738) (lf 3154255887) (lf 3154255887)) (node (lf 65424633159703) (lf 860268901815189512) (lf 65424633159703) (lf 65424633159703)) (node (lf 876645) (lf 8560172032700990390284) (lf 876645) (lf 876645)) (lf 3178761)) (node (node (lf 10330320810210796666888) (lf 1008919577168183374) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 11806492703664705601568) (lf 860288694903832612) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 13282196222757368004680) (lf 1044916485195890708) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3506491)) (node (node (lf 270363) (lf 119856968712216) (lf 270363) (lf 270363)) (node (lf 42336231399437) (lf 105015977869372) (lf 42336231399437) (lf 42336231399437)) (node (lf 68727597867123) (lf 7748515317645549535288) (lf 68727597867123) (lf 68727597867123)) (lf 3228009))) (node (node (node (lf 1122313) (lf 10940022812) (lf 1122313) (lf 1122313)) (node (lf 12550758539) (lf 138552827412566) (lf 12550758539) (lf 12550758539)) (node (lf 136354476007638) (lf 7748461248061741924360) (lf 136354476007638) (lf 136354476007638)) (lf 16980484285)) (node (node (lf 3422724115) (lf 1008913531129298998) (lf 3422724115) (lf 3422724115)) (node (lf 1405189058732695576) (lf 74774576095240) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 1892547) (lf 7231862348601457147924) (lf 1892547) (lf 1892547)) (lf 3277077)) (node (node (lf 119307817394313) (lf 123158389456992) (lf 119307817394313) (lf 119307817394313)) (node (lf 112163408068740) (lf 860290894061338662) (lf 112163408068740) (lf 112163408068740)) (node (lf 16040943819) (lf 972886382169604132) (lf 16040943819) (lf 16040943819)) (lf 3211591)) (node (node (lf 1564827) (lf 119857237147676) (lf 1564827) (lf 1564827)) (node (lf 13758931085) (lf 108859436556358) (lf 13758931085) (lf 13758931085)) (node (lf 16712130803) (lf 1044936276405190712) (lf 16712130803) (lf 16712130803)) (lf 3277173))))) (node (node (node (node (node (lf 155653) (lf 3473785) (lf 155653) (lf 155653)) (node (lf 2214830105) (lf 819740898920677404) (lf 2214830105) (lf 2214830105)) (node (lf 13758931085) (lf 1062960569982378058) (lf 13758931085) (lf 13758931085)) (node (lf 16577880247) (lf 972885284268572732) (lf 16577880247) (lf 16577880247))) (node (node (lf 9739988966106397196292) (lf 89620667236380) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1400973) (lf 136354475212896) (lf 1400973) (lf 1400973)) (node (lf 1794139) (lf 7231970428395444469768) (lf 1794139) (lf 1794139)) (lf 1056863)) (node (node (lf 5570453523) (lf 102265520717882) (lf 5570453523) (lf 5570453523)) (node (lf 136351858475160) (lf 747674510333100044) (lf 136351858475160) (lf 136351858475160)) (node (lf 1876069) (lf 6789149498030877360148) (lf 1876069) (lf 1876069)) (lf 3490073)) (node (node (lf 7969822186296669536392) (lf 136350381572208) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 47834058006599) (lf 118760074952742) (lf 47834058006599) (lf 47834058006599)) (node (lf 68727060930667) (lf 1044925281288912932) (lf 68727060930667) (lf 68727060930667)) (lf 3457353))) (node (node (node (lf 1597575) (lf 3506559) (lf 1597575) (lf 1597575)) (node (lf 319523) (lf 12214337590) (lf 319523) (lf 319523)) (node (lf 15034073292) (lf 1062977062656868447) (lf 15034073292) (lf 15034073292)) (node (lf 136905775456441) (lf 891820486144081988) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10403029131) (lf 1597486) (lf 10403029131) (lf 10403029131)) (node (lf 11142112669538808283150) (lf 123152819290176) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 16980336797) (lf 1044953869933412360) (lf 16980336797) (lf 16980336797)) (lf 9445859000902036996286)) (node (node (lf 86321931657349) (lf 112163272884288) (lf 86321931657349) (lf 86321931657349)) (node (lf 9224227824150620029082) (lf 118760074739724) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15369543845) (lf 7748461254658811691028) (lf 15369543845) (lf 15369543845)) (lf 3326245)) (node (node (lf 14698111115) (lf 524304) (lf 14698111115) (lf 14698111115)) (node (lf 8486466157489704943750) (lf 846774592856358962) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584211051) (lf 1044926380800540710) (lf 7584211051) (lf 7584211051)) (lf 3293523))) (node (node (node (lf 4630683653) (lf 107214597963792) (lf 4630683653) (lf 4630683653)) (node (lf 30239724199943) (lf 13690830912) (lf 30239724199943) (lf 30239724199943)) (node (lf 1089988771729391762) (lf 6789068426640514777096) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8255266875) (lf 118760544305222) (lf 8255266875) (lf 8255266875))) (node (node (lf 9887797112474236461066) (lf 524323) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 1089973376418857106) (lf 9298167937122211463254) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1827031) (lf 7231952416195958210572) (lf 1827031) (lf 1827031)) (lf 3195139)) (node (node (lf 14429659287) (lf 963882483530252364) (lf 14429659287) (lf 14429659287)) (node (lf 1564735) (lf 909832138022010900) (lf 1564735) (lf 1564735)) (node (lf 16577781927) (lf 972886381095862292) (lf 16577781927) (lf 16577781927)) (lf 3506479)) (node (node (lf 103914386186389) (lf 85772107743256) (lf 103914386186389) (lf 103914386186389)) (node (lf 99740291233317385788735498) (lf 122610043519032) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7852679251) (lf 972885283597484082) (lf 7852679251) (lf 7852679251)) (lf 3473761))) (node (node (node (lf 4765048839) (lf 107212584632344) (lf 4765048839) (lf 4765048839)) (node (lf 1908901) (lf 123158993305676) (lf 1908901) (lf 1908901)) (node (lf 118211661586583) (lf 7231889363602151653384) (lf 118211661586583) (lf 118211661586583)) (lf 70926889558077)) (node (node (lf 13892706443) (lf 917571) (lf 13892706443) (lf 13892706443)) (node (lf 9076653869361651925158) (lf 860288693024784392) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 876611) (lf 972888579582279692) (lf 876611) (lf 876611)) (lf 3178765)) (node (node (lf 119307280507029) (lf 981902379597906006) (lf 119307280507029) (lf 119307280507029)) (node (lf 614467) (lf 945860936114782244) (lf 614467) (lf 614467)) (node (lf 7449976939) (lf 7748434241857140441124) (lf 7449976939) (lf 7449976939)) (lf 3440961)) (node (node (lf 221199) (lf 819738699360550936) (lf 221199) (lf 221199)) (node (lf 13758980293) (lf 1044942878508122180) (lf 13758980293) (lf 13758980293)) (node (lf 8389566565) (lf 7748524324844804292664) (lf 8389566565) (lf 8389566565)) (lf 3244397)))) (node (node (node (node (lf 548871) (lf 3219847) (lf 548871) (lf 548871)) (node (lf 2214797329) (lf 524334) (lf 2214797329) (lf 2214797329)) (node (lf 61028197556295) (lf 118761349439570) (lf 61028197556295) (lf 61028197556295)) (node (lf 9150697582724241866934) (lf 972886383780216892) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 9740205143287027277828) (lf 963877533110681628) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 15906201741) (lf 138555109113976) (lf 15906201741) (lf 15906201741)) (node (lf 14698569931) (lf 972880882732335112) (lf 14698569931) (lf 14698569931)) (lf 115457138689183988937637950)) (node (node (lf 14161191059) (lf 927848738104918074) (lf 14161191059) (lf 14161191059)) (node (lf 33539064422427) (lf 801717705861644300) (lf 33539064422427) (lf 33539064422427)) (node (lf 7047258149) (lf 747678909788897300) (lf 7047258149) (lf 7047258149)) (lf 3490077)) (node (node (lf 1946378259) (lf 1135043458626453624) (lf 1946378259) (lf 1946378259)) (node (lf 47833655336967) (lf 91267250511910) (lf 47833655336967) (lf 47833655336967)) (node (lf 68727060930637) (lf 972878685722312742) (lf 68727060930637) (lf 68727060930637)) (lf 3244363))) (node (node (node (lf 1335443) (lf 112163272884259) (lf 1335443) (lf 1335443)) (node (lf 1368227) (lf 123157516910646) (lf 1368227) (lf 1368227)) (node (lf 1835212) (lf 129755190820972) (lf 1835212) (lf 1835212)) (node (lf 1153058410315186360) (lf 8560235113882099269700) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 13624270987) (lf 112163272884270) (lf 13624270987) (lf 13624270987)) (node (lf 91277957943849737030778894) (lf 927853678659469384) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 16980222109) (lf 6051198665889813790732) (lf 16980222109) (lf 16980222109)) (lf 8658067521)) (node (node (lf 83572884127876) (lf 123156241842240) (lf 83572884127876) (lf 83572884127876)) (node (lf 35738222026781) (lf 1062954524816015372) (lf 35738222026781) (lf 35738222026781)) (node (lf 7047274567) (lf 828743703081713684) (lf 7047274567) (lf 7047274567)) (lf 3260711)) (node (node (lf 15944730714125) (lf 14362001424) (lf 15944730714125) (lf 15944730714125)) (node (lf 57729259970569) (lf 118760075051058) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449960527) (lf 972885283060613162) (lf 7449960527) (lf 7449960527)) (lf 3359063))) (node (node (node (lf 13221568645) (lf 112163272884240) (lf 13221568645) (lf 13221568645)) (node (lf 10847144912192639614982) (lf 15033172032) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 5570600981) (lf 972858892499451912) (lf 5570600981) (lf 5570600981)) (node (lf 16980599003) (lf 1062968272872112202) (lf 16980599003) (lf 16980599003))) (node (node (lf 112710479093899) (lf 589859) (lf 112710479093899) (lf 112710479093899)) (node (lf 65424767508531) (lf 105014367084580) (lf 65424767508531) (lf 65424767508531)) (node (lf 193520556818464) (lf 828739305035202572) (lf 193520556818464) (lf 193520556818464)) (lf 3285391)) (node (node (lf 14429642887) (lf 112161125695564) (lf 14429642887) (lf 14429642887)) (node (lf 516143) (lf 1044940126843371540) (lf 516143) (lf 516143)) (node (lf 66528037642343) (lf 8707773011286746021908) (lf 66528037642343) (lf 66528037642343)) (lf 3326259)) (node (node (lf 88521223348365) (lf 100065759117336) (lf 88521223348365) (lf 88521223348365)) (node (lf 8634058124478226456770) (lf 882810542942093372) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7718199347) (lf 972888582132416562) (lf 7718199347) (lf 7718199347)) (lf 3162467))) (node (node (node (lf 13355786375) (lf 918823944382414872) (lf 13355786375) (lf 13355786375)) (node (lf 1044936279761125512) (lf 117661569302606) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 9076798002144061571222) (lf 6936777487219280986120) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 14020102025499227619388)) (node (node (lf 18143082815497) (lf 16912449571) (lf 18143082815497) (lf 18143082815497)) (node (lf 1515577) (lf 909832137216704520) (lf 1515577) (lf 1515577)) (node (lf 1892581) (lf 1062968268711362572) (lf 1892581) (lf 1892581)) (lf 3326221)) (node (node (lf 88520954912905) (lf 1135024766928781398) (lf 88520954912905) (lf 88520954912905)) (node (lf 1663171) (lf 1062954526426628132) (lf 1663171) (lf 1663171)) (node (lf 7449960491) (lf 828752499174735908) (lf 7449960491) (lf 7449960491)) (lf 3547567)) (node (node (lf 86441664369572614215221262) (lf 100066027552796) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 13758980293) (lf 107759924928580) (lf 13758980293) (lf 13758980293)) (node (lf 8121147495) (lf 972888582535069752) (lf 8121147495) (lf 8121147495)) (lf 3375473)))) (node (node (node (node (lf 1106053) (lf 3441021) (lf 1106053) (lf 1106053)) (node (lf 6509830161) (lf 15033172014) (lf 6509830161) (lf 6509830161)) (node (lf 13893198023) (lf 115456506323026) (lf 13893198023) (lf 13893198023)) (node (lf 66528306077753) (lf 972892980850081852) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1138699) (lf 89620667564060) (lf 1138699) (lf 1138699)) (node (lf 1548429) (lf 918836583665827898) (lf 1548429) (lf 1548429)) (node (lf 14698504347) (lf 7748515291257270468616) (lf 14698504347) (lf 14698504347)) (lf 2105535)) (node (node (lf 14161240211) (lf 1008913531397734458) (lf 14161240211) (lf 14161240211)) (node (lf 94905178124558541550665754) (lf 882810539720867852) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7852564549) (lf 7305712375291212873748) (lf 7852564549) (lf 7852564549)) (lf 3473695)) (node (node (lf 6107127827) (lf 1008889885857349648) (lf 6107127827) (lf 6107127827)) (node (lf 98531217821732469624815622) (lf 909832139498405930) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13429788191944845590604) (lf 7453331373773036159014) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3490125))) (node (node (node (lf 872488965) (lf 123156241842243) (lf 872488965) (lf 872488965)) (node (lf 160531180961796) (lf 12482773050) (lf 160531180961796) (lf 160531180961796)) (node (lf 5839151123) (lf 6789032397843495747592) (lf 5839151123) (lf 5839151123)) (node (lf 1153058409375531192) (lf 8707908145663846449220) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 7453250302387237781643) (lf 136352529055790) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11289920815357227327522) (lf 1135030259721961544) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 138553096503452) (lf 7453151215494289850380) (lf 138553096503452) (lf 138553096503452)) (lf 8657969249)) (node (node (lf 3691192343) (lf 112155286896675) (lf 3691192343) (lf 3691192343)) (node (lf 1423172670715281436) (lf 860277698713649172) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 7986798631) (lf 8560136008302017871892) (lf 7986798631) (lf 7986798631)) (lf 3195179)) (node (node (lf 33537319477261) (lf 16643981328) (lf 33537319477261) (lf 33537319477261)) (node (lf 58829174317131) (lf 846777891391242296) (lf 58829174317131) (lf 58829174317131)) (node (lf 62129856946281) (lf 1044928579823796266) (lf 62129856946281) (lf 62129856946281)) (lf 3539287))) (node (node (node (lf 13221666949) (lf 119859854393360) (lf 13221666949) (lf 13221666949)) (node (lf 1368229) (lf 13690830920) (lf 1368229) (lf 1368229)) (node (lf 186924761907220) (lf 7231862342004387381256) (lf 186924761907220) (lf 186924761907220)) (node (lf 16846250203) (lf 1062968273408983122) (lf 16846250203) (lf 16846250203))) (node (node (lf 1171471) (lf 13825761358) (lf 1171471) (lf 1171471)) (node (lf 30239992635415) (lf 14497079391) (lf 30239992635415) (lf 30239992635415)) (node (lf 1843417) (lf 8707709956493916209164) (lf 1843417) (lf 1843417)) (lf 3350935)) (node (node (lf 31337759301641) (lf 963883583041880142) (lf 31337759301641) (lf 31337759301641)) (node (lf 11806208975238779568160) (lf 860278799299035172) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 66528037642313) (lf 1044953870738718740) (lf 66528037642313) (lf 66528037642313)) (lf 3277113)) (node (node (lf 10537312397) (lf 112160387203096) (lf 10537312397) (lf 10537312397)) (node (lf 8634058124478159274122) (lf 118759873044540) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846315699) (lf 972880885953560632) (lf 16846315699) (lf 16846315699)) (lf 3342691))) (node (node (node (lf 13355901063) (lf 107212585173016) (lf 13355901063) (lf 13355901063)) (node (lf 10994520702000933650442) (lf 138552290541646) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 123709622509721) (lf 7231952413996934955016) (lf 123709622509721) (lf 123709622509721)) (lf 16980598973)) (node (node (lf 1224996691971784712) (lf 107214598111286) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 66524816023577) (lf 1062954524547579912) (lf 66524816023577) (lf 66524816023577)) (node (lf 1876131) (lf 6567779561946705330196) (lf 1876131) (lf 1876131)) (lf 3457297)) (node (node (lf 119307280490633) (lf 1117012567442522202) (lf 119307280490633) (lf 119307280490633)) (node (lf 97926681079912863791333380) (lf 860280998456541222) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16846266603) (lf 8560172045895129923620) (lf 16846266603) (lf 16846266603)) (lf 3293509)) (node (node (lf 1564833) (lf 112160655638556) (lf 1564833) (lf 1564833)) (node (lf 130305886871693) (lf 1062958376529264710) (lf 130305886871693) (lf 130305886871693)) (node (lf 7986896951) (lf 1044953873154637880) (lf 7986896951) (lf 7986896951)) (lf 3482023)))) (node (node (node (node (lf 1597573) (lf 3383707) (lf 1597573) (lf 1597573)) (node (lf 15100813465) (lf 1135009369000722478) (lf 15100813465) (lf 15100813465)) (node (lf 13893165199) (lf 14496464959) (lf 13893165199) (lf 13893165199)) (node (lf 13872496543863466164280) (lf 118759873216572) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 5033271307) (lf 1135014318951071772) (lf 5033271307) (lf 5033271307)) (node (lf 15906349197) (lf 123151745351744) (lf 15906349197) (lf 15906349197)) (node (lf 16980386011) (lf 891787500795248648) (lf 16980386011) (lf 16980386011)) (lf 2023663)) (node (node (lf 1946329107) (lf 1116999922454822970) (lf 1946329107) (lf 1946329107)) (node (lf 138001394393267) (lf 909832137485139980) (lf 138001394393267) (lf 138001394393267)) (node (lf 15638241477) (lf 6936804515414115024916) (lf 15638241477) (lf 15638241477)) (lf 3195173)) (node (node (lf 12550643867) (lf 376848) (lf 12550643867) (lf 12550643867)) (node (lf 1035945575865442498) (lf 1062954526829281322) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 15906676941) (lf 882796794214907942) (lf 15906676941) (lf 15906676941)) (lf 3490127))) (node (node (node (lf 1409392645) (lf 107212852920336) (lf 1409392645) (lf 1409392645)) (node (lf 1315106069256880132) (lf 12483166266) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 63227757748243) (lf 972854494452875272) (lf 63227757748243) (lf 63227757748243)) (node (lf 8389615707) (lf 972892981521170502) (lf 8389615707) (lf 8389615707))) (node (node (lf 42332338626565) (lf 13087719478) (lf 42332338626565) (lf 42332338626565)) (node (lf 133603213631667) (lf 9150566957436944203852) (lf 133603213631667) (lf 133603213631667)) (node (lf 778327) (lf 7231862344203410636812) (lf 778327) (lf 778327)) (lf 17249050849)) (node (node (lf 5838921751) (lf 123156241842248) (lf 5838921751) (lf 5838921751)) (node (lf 16980091067) (lf 860288693830090772) (lf 16980091067) (lf 16980091067)) (node (lf 15638257863) (lf 972885281584218132) (lf 15638257863) (lf 15638257863)) (lf 3326251)) (node (node (lf 10478020867438799962124) (lf 113254932676624) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 99740291233317385855918146) (lf 909832140437930040) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1657395039200723048) (lf 7231970451485188653106) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3318163))) (node (node (node (lf 2617319431) (lf 136352529055760) (lf 2617319431) (lf 2617319431)) (node (lf 12416508041) (lf 15033172040) (lf 12416508041) (lf 12416508041)) (node (lf 12618104422856248573974) (lf 8560027915313891016712) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2072701) (lf 1062964968565866578) (lf 2072701) (lf 2072701))) (node (node (lf 5301739535) (lf 14631329882) (lf 5301739535) (lf 5301739535)) (node (lf 93696104730989123407855638) (lf 860277697908342792) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 942181) (lf 882782500563746828) (lf 942181) (lf 942181)) (lf 3211529)) (node (node (lf 10330428900450345598996) (lf 113260637323342) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 11806492703664705568800) (lf 860290893927120932) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16712016103) (lf 1062930883705405460) (lf 16712016103) (lf 16712016103)) (lf 3277117)) (node (node (lf 270359) (lf 123155503644696) (lf 270359) (lf 270359)) (node (lf 59928551710733) (lf 891820491177246788) (lf 59928551710733) (lf 59928551710733)) (node (lf 8121131123) (lf 972885284000137272) (lf 8121131123) (lf 8121131123)) (lf 3309929))) (node (node (node (lf 13745036271623) (lf 10469531676) (lf 13745036271623) (lf 13745036271623)) (node (lf 15772115115) (lf 123159932829786) (lf 15772115115) (lf 15772115115)) (node (lf 123159866687640) (lf 972878683709046792) (lf 123159866687640) (lf 123159866687640)) (lf 1153060609606910140)) (node (node (lf 5570207763) (lf 100066497790006) (lf 5570207763) (lf 5570207763)) (node (lf 12416639129) (lf 860268902083624972) (lf 12416639129) (lf 12416639129)) (node (lf 1990891) (lf 7305649324896429572116) (lf 1990891) (lf 1990891)) (lf 3293461)) (node (node (lf 119309428007049) (lf 1117015863829921888) (lf 119309428007049) (lf 119309428007049)) (node (lf 1026932878448541828) (lf 846767995786592294) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16846250187) (lf 8560181053094384680996) (lf 16846250187) (lf 16846250187)) (lf 3227975)) (node (node (lf 1237135) (lf 123155772080156) (lf 1237135) (lf 1237135)) (node (lf 1941709) (lf 118760813355082) (lf 1941709) (lf 1941709)) (node (lf 16712130791) (lf 1062950674914705464) (lf 16712130791) (lf 16712130791)) (lf 3252619))))) (node (node (node (node (node (lf 286725) (lf 3506553) (lf 286725) (lf 286725)) (node (lf 2214830097) (lf 1008892084880932892) (lf 2214830097) (lf 2214830097)) (node (lf 130305886822541) (lf 111063493148746) (lf 130305886822541) (lf 130305886822541)) (node (lf 16577781975) (lf 8560172059089269456956) (lf 16577781975) (lf 16577781975))) (node (node (lf 9740205138888510980100) (lf 107212853280796) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1941675) (lf 138553498501216) (lf 1941675) (lf 1941675)) (node (lf 12765696389844703002698) (lf 7305757404690416893960) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 1007735)) (node (node (lf 10134659219) (lf 107214866546746) (lf 10134659219) (lf 10134659219)) (node (lf 1531963) (lf 860280996711710732) (lf 1531963) (lf 1531963)) (node (lf 7315726437) (lf 6936723450620822208532) (lf 7315726437) (lf 7315726437)) (lf 3375389)) (node (node (lf 7969822190145161576584) (lf 136352529055856) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 56630151028807) (lf 1044940128051331110) (lf 56630151028807) (lf 56630151028807)) (node (lf 62129722712141) (lf 1062939679798427684) (lf 62129722712141) (lf 62129722712141)) (lf 3539273))) (node (node (node (lf 1204363) (lf 3539327) (lf 1204363) (lf 1204363)) (node (lf 352291) (lf 12214403126) (lf 352291) (lf 352291)) (node (lf 1687756) (lf 127551134302271) (lf 1687756) (lf 1687756)) (node (lf 141303956185305) (lf 972888583340376132) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 11476770955) (lf 107214597963822) (lf 11476770955) (lf 11476770955)) (node (lf 11142328850567594852390) (lf 1135030259721961536) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 16980385997) (lf 1062968268442927112) (lf 16980385997) (lf 16980385997)) (lf 8658067577)) (node (node (lf 702645114753925252) (lf 113260637044800) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 9224227824150619963546) (lf 118756651819020) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1062977070777794724) (lf 972878684514353172) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3162407)) (node (node (lf 14698373275) (lf 589840) (lf 14698373275) (lf 14698373275)) (node (lf 57729259987013) (lf 882810542271004722) (lf 57729259987013) (lf 57729259987013)) (node (lf 7584211047) (lf 7231952432688632627242) (lf 7584211047) (lf 7584211047)) (lf 3342675))) (node (node (node (lf 4630814725) (lf 102265520603152) (lf 4630814725) (lf 4630814725)) (node (lf 56628540203047) (lf 13825065024) (lf 56628540203047) (lf 56628540203047)) (node (lf 1089990970752647314) (lf 6936642379230459625480) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8255135803) (lf 1044943972986585158) (lf 8255135803) (lf 8255135803))) (node (node (lf 9887797112474035109892) (lf 1335360) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 8929061901273685835922) (lf 1117015860944175200) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1827023) (lf 7453313345080875483148) (lf 1827023) (lf 1827023)) (lf 3219847)) (node (node (lf 12282159251) (lf 981896882039767116) (lf 12282159251) (lf 12282159251)) (node (lf 532543) (lf 945860935041040404) (lf 532543) (lf 532543)) (node (lf 15503777959) (lf 8560181044298291658772) (lf 15503777959) (lf 15503777959)) (lf 3522863)) (node (node (lf 10537361557) (lf 702645109048705048) (lf 10537361557) (lf 10537361557)) (node (lf 113813212455051) (lf 1044940129259290680) (lf 113813212455051) (lf 113813212455051)) (node (lf 7852679219) (lf 7453376416366379712562) (lf 7852679219) (lf 7852679219)) (lf 3490145))) (node (node (node (lf 9597689991) (lf 13087473688) (lf 9597689991) (lf 9597689991)) (node (lf 1515657) (lf 13691125836) (lf 1515657) (lf 1515657)) (node (lf 135804116164759) (lf 7305676339897124077576) (lf 135804116164759) (lf 135804116164759)) (lf 70926889492541)) (node (node (lf 13892706439) (lf 1597552) (lf 13892706439) (lf 13892706439)) (node (lf 9076653869361651925142) (lf 860290892048072712) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 942147) (lf 909804098328018956) (lf 942147) (lf 942147)) (lf 3195149)) (node (node (lf 101715094462601) (lf 1008923977362178134) (lf 101715094462601) (lf 101715094462601)) (node (lf 680003) (lf 118760074936356) (lf 680003) (lf 680003)) (node (lf 8255283307) (lf 6936804524210208047140) (lf 8255283307) (lf 8255283307)) (lf 3473729)) (node (node (lf 778267) (lf 1008889885857677336) (lf 778267) (lf 778267)) (node (lf 1679563) (lf 1062957277017636932) (lf 1679563) (lf 1679563)) (node (lf 13724936103172250681444) (lf 972886383511781432) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3309933)))) (node (node (node (node (lf 155659) (lf 3375485) (lf 155659) (lf 155659)) (node (lf 4362346521) (lf 589870) (lf 4362346521) (lf 4362346521)) (node (lf 43435743043599) (lf 1062964973599031378) (lf 43435743043599) (lf 43435743043599)) (node (lf 2039929) (lf 8560181066288524214332) (lf 2039929) (lf 2039929))) (node (node (lf 10268778631) (lf 981874339434151964) (lf 10268778631) (lf 10268778631)) (node (lf 1548453) (lf 100060390490166) (lf 1548453) (lf 1548453)) (node (lf 16846119123) (lf 8560136001704948105224) (lf 16846119123) (lf 16846119123)) (lf 2105595)) (node (node (lf 12013723795) (lf 963872585778118714) (lf 12013723795) (lf 12013723795)) (node (lf 67624059232299) (lf 860288693293219852) (lf 67624059232299) (lf 67624059232299)) (node (lf 7852630117) (lf 6789167512429386874900) (lf 7852630117) (lf 7852630117)) (lf 3359007)) (node (node (lf 3959660571) (lf 702645106632753168) (lf 3959660571) (lf 3959660571)) (node (lf 98531217821735768226848834) (lf 860285396771553322) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 110016824881924623630630988) (lf 828753598686363686) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3260747))) (node (node (node (lf 1597587) (lf 112161125400643) (lf 1597587) (lf 1597587)) (node (lf 1400995) (lf 12214730806) (lf 1400995) (lf 1400995)) (node (lf 1728595) (lf 129750157590623) (lf 1728595) (lf 1728595)) (node (lf 1153058410315055288) (lf 1044953873959944260) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 11476885643) (lf 117660831105070) (lf 11476885643) (lf 11476885643)) (node (lf 32439284424723) (lf 112157702848584) (lf 32439284424723) (lf 32439284424723)) (node (lf 138553499271372) (lf 6789068428839538032652) (lf 138553499271372) (lf 138553499271372)) (lf 8658034801)) (node (node (lf 85771907383428) (lf 10939662400) (lf 85771907383428) (lf 85771907383428)) (node (lf 68723839311931) (lf 1062926485121916940) (lf 68723839311931) (lf 68723839311931)) (node (lf 7047274535) (lf 7231970434992514236436) (lf 7047274535) (lf 7047274535)) (lf 3309863)) (node (node (lf 33537051025429) (lf 14630469648) (lf 33537051025429) (lf 33537051025429)) (node (lf 1477237857281671176) (lf 1062954527366152242) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 7449927727) (lf 8560172049193664806954) (lf 7449927727) (lf 7449927727)) (lf 3408215))) (node (node (node (lf 10000375941) (lf 113260637044752) (lf 10000375941) (lf 10000375941)) (node (lf 12282290311) (lf 917568) (lf 12282290311) (lf 12282290311)) (node (lf 7852417045) (lf 666607519426314248) (lf 7852417045) (lf 7852417045)) (node (lf 16980598971) (lf 118760812740682) (lf 16980598971) (lf 16980598971))) (node (node (lf 10537246853) (lf 589891) (lf 10537246853) (lf 10537246853)) (node (lf 31339772698647) (lf 105014501302310) (lf 31339772698647) (lf 31339772698647)) (node (lf 1585337444088922144) (lf 7231970430594467725324) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 3293443)) (node (node (lf 14429905047) (lf 112163273179212) (lf 14429905047) (lf 14429905047)) (node (lf 1564859) (lf 1062954525352886292) (lf 1564859) (lf 1564859)) (node (lf 62129454243913) (lf 909808496374530068) (lf 62129454243913) (lf 62129454243913)) (lf 3424567)) (node (node (lf 10805813397) (lf 102264782405656) (lf 10805813397) (lf 10805813397)) (node (lf 8043708269824413548682) (lf 909832140706365500) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16577880275) (lf 8560199075189475590194) (lf 16577880275) (lf 16577880275)) (lf 3195235))) (node (node (node (lf 11208351879) (lf 918841536568459288) (lf 11208351879) (lf 11208351879)) (node (lf 1400875) (lf 119860592590926) (lf 1400875) (lf 1400875)) (node (lf 9076798002144061472918) (lf 7453286321284087955464) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 14020102025499227553852)) (node (node (lf 10035172900632860393480) (lf 16912769148) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 35737953558553) (lf 945860934235734024) (lf 35737953558553) (lf 35737953558553)) (node (lf 1925349) (lf 118756651991052) (lf 1925349) (lf 1925349)) (lf 3375377)) (node (node (lf 101715631349909) (lf 1008926176385433690) (lf 101715631349909) (lf 101715631349909)) (node (lf 1728707) (lf 1062939679261450276) (lf 1728707) (lf 1728707)) (node (lf 8255266859) (lf 972880884611383332) (lf 8255266859) (lf 8255266859)) (lf 3178821)) (node (node (lf 1319067) (lf 102265050841116) (lf 1319067) (lf 1319067)) (node (lf 112713566560397) (lf 945864786217418822) (lf 112713566560397) (lf 112713566560397)) (node (lf 8121147479) (lf 8707773031077955321912) (lf 8121147479) (lf 8121147479)) (lf 3408241)))) (node (node (node (node (lf 1138821) (lf 3506557) (lf 1138821) (lf 1138821)) (node (lf 6510092321) (lf 917550) (lf 6510092321) (lf 6510092321)) (node (lf 16040714443) (lf 127557845901416) (lf 16040714443) (lf 16040714443)) (node (lf 70926621024313) (lf 945859283626115132) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 1006739467) (lf 107212853608476) (lf 1006739467) (lf 1006739467)) (node (lf 1941693) (lf 9150503897146556252218) (lf 1941693) (lf 1941693)) (node (lf 16846119067) (lf 972885280778911752) (lf 16846119067) (lf 16846119067)) (lf 2056439)) (node (node (lf 14161436819) (lf 102265521045562) (lf 14161436819) (lf 14161436819)) (node (lf 94905178124558541550600218) (lf 882782499154460684) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7852564517) (lf 7453286327881157722132) (lf 7852564517) (lf 7852564517)) (lf 3490079)) (node (node (lf 6107389979) (lf 10469212176) (lf 6107389979) (lf 6107389979)) (node (lf 98531217821735768159698950) (lf 118760074985514) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16980484331) (lf 8707709970787567370278) (lf 16980484331) (lf 16980484331)) (lf 3359055))) (node (node (node (lf 1409359877) (lf 136352529055779) (lf 1409359877) (lf 1409359877)) (node (lf 160535408844834) (lf 12482838586) (lf 160535408844834) (lf 160535408844834)) (node (lf 7718264915) (lf 6936606350433440595976) (lf 7718264915) (lf 7718264915)) (node (lf 2056315) (lf 1044942873474957380) (lf 2056315) (lf 2056315))) (node (node (lf 1155085) (lf 138551552344110) (lf 1155085) (lf 1155085)) (node (lf 11289920813158002606098) (lf 8265105227498765598796) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 138553499156636) (lf 972858892767887372) (lf 138553499156636) (lf 138553499156636)) (lf 8657969217)) (node (node (lf 5838675991) (lf 112163272884296) (lf 5838675991) (lf 5838675991)) (node (lf 1423205656265465914) (lf 860278798225293332) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 6912794663) (lf 8707709960891962720276) (lf 6912794663) (lf 6912794663)) (lf 3244331)) (node (node (lf 33537050976269) (lf 16912449552) (lf 33537050976269) (lf 33537050976269)) (node (lf 58829979623499) (lf 882806686598291512) (lf 58829979623499) (lf 58829979623499)) (node (lf 70926084186217) (lf 6936804531906789441586) (lf 70926084186217) (lf 70926084186217)) (lf 3359067))) (node (node (node (lf 13221798021) (lf 123156241842192) (lf 13221798021) (lf 13221798021)) (node (lf 1515687) (lf 13825065032) (lf 1515687) (lf 1515687)) (node (lf 1761367) (lf 7305649318299359805448) (lf 1761367) (lf 1761367)) (node (lf 16846250171) (lf 118761349611602) (lf 16846250171) (lf 16846250171))) (node (node (lf 1140973579) (lf 14362632278) (lf 1140973579) (lf 1140973579)) (node (lf 65424633258023) (lf 860264503768612872) (lf 65424633258023) (lf 65424633258023)) (node (lf 2105569) (lf 7305793435686459179020) (lf 2105569) (lf 2105569)) (lf 3482023)) (node (node (lf 31337759285257) (lf 981897979403911246) (lf 31337759285257) (lf 31337759285257)) (node (lf 11806492703664705601592) (lf 860280998322323492) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 13282196226605860044900) (lf 1062968269248233492) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3359035)) (node (node (lf 12684861589) (lf 113259898847256) (lf 12684861589) (lf 12684861589)) (node (lf 1679437) (lf 1044940129527726140) (lf 1679437) (lf 1679437)) (node (lf 16309182643) (lf 7305793459875714990136) (lf 16309182643) (lf 16309182643)) (lf 3178857))) (node (node (node (lf 13356032135) (lf 1135014318682636312) (lf 13356032135) (lf 13356032135)) (node (lf 10994736874783047434250) (lf 123159664394326) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 136903762043033) (lf 7305739390291907379208) (lf 136903762043033) (lf 136903762043033)) (lf 17249050861)) (node (node (lf 1224996691971768328) (lf 918841538581725238) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 1405158271937331224) (lf 1062924286098661384) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1925351) (lf 6789140490831622602772) (lf 1925351) (lf 1925351)) (lf 3490065)) (node (node (lf 119309428007061) (lf 1135026965952036954) (lf 119309428007061) (lf 119309428007061)) (node (lf 125907840311429) (lf 860285396503117862) (lf 125907840311429) (lf 125907840311429)) (node (lf 15906726091) (lf 8707745998485074772004) (lf 15906726091) (lf 15906726091)) (lf 3342661)) (node (node (lf 1269911) (lf 113260167282716) (lf 1269911) (lf 1269911)) (node (lf 1679557) (lf 1062958370959122502) (lf 1679557) (lf 1679557)) (node (lf 7986798679) (lf 1062968271664152632) (lf 7986798679) (lf 7986798679)) (lf 3506545)))) (node (node (node (node (lf 1138823) (lf 3408255) (lf 1138823) (lf 1138823)) (node (lf 123156108116120) (lf 123151745286190) (lf 123156108116120) (lf 123156108116120)) (node (lf 16040714383) (lf 14497079412) (lf 16040714383) (lf 16040714383)) (node (lf 13872528070710259417144) (lf 1044938475428446268) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 2885902347) (lf 376867) (lf 2885902347) (lf 2885902347)) (node (lf 1062952877562298508) (lf 138546787188800) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 15101288605) (lf 972888579313844232) (lf 15101288605) (lf 15101288605)) (lf 2023615)) (node (node (lf 1946361877) (lf 1135009369000796218) (lf 1946361877) (lf 1946361877)) (node (lf 102816351084699) (lf 909804096918732812) (lf 102816351084699) (lf 102816351084699)) (node (lf 15638241445) (lf 7231952420594004721684) (lf 15638241445) (lf 15638241445)) (lf 3227941)) (node (node (lf 14698127515) (lf 4295344144) (lf 14698127515) (lf 14698127515)) (node (lf 963883583311200390) (lf 105014769909802) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16980484301) (lf 972886382303821862) (lf 16980484301) (lf 16980484301)) (lf 3539279))) (node (node (node (lf 2483134469) (lf 13086605328) (lf 2483134469) (lf 2483134469)) (node (lf 1351813) (lf 136351925076026) (lf 1351813) (lf 1351813)) (node (lf 102158438020456222074355730) (lf 8559919828922833928200) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8389615675) (lf 8560235114981610897478) (lf 8389615675) (lf 8389615675))) (node (node (lf 42333143965709) (lf 12483584058) (lf 42333143965709) (lf 42333143965709)) (node (lf 837769598262853778) (lf 1117004865827897420) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 778319) (lf 6936723446222775697420) (lf 778319) (lf 778319)) (lf 17249018081)) (node (node (lf 10268893331) (lf 123158389325896) (lf 10268893331) (lf 10268893331)) (node (lf 139100906021021) (lf 860290892853379092) (lf 139100906021021) (lf 139100906021021)) (node (lf 16040911047) (lf 8560172037099036901396) (lf 16040911047) (lf 16040911047)) (lf 3359023)) (node (node (lf 10478020865789331144716) (lf 123151745286160) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 99739700883462732043010058) (lf 945860937456959544) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1657395039200706664) (lf 7305757427780161077298) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3375457))) (node (node (node (lf 4764803079) (lf 138549404860432) (lf 4764803079) (lf 4764803079)) (node (lf 15637733513) (lf 917576) (lf 15637733513) (lf 15637733513)) (node (lf 119311441748167) (lf 6936723444023752441864) (lf 119311441748167) (lf 119311441748167)) (node (lf 68727732084845) (lf 127557845287016) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 3154239499) (lf 15033720928) (lf 3154239499) (lf 3154239499)) (node (lf 135802102669491) (lf 860278797419986952) (lf 135802102669491) (lf 135802102669491)) (node (lf 876647) (lf 972886380558991372) (lf 876647) (lf 876647)) (lf 3227913)) (node (node (lf 10330428900450345598984) (lf 113262784806990) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1597507) (lf 882810541331480612) (lf 1597507) (lf 1597507)) (node (lf 16712016101) (lf 6936723459416915230756) (lf 16712016101) (lf 16712016101)) (lf 3350935)) (node (node (lf 270351) (lf 10201464856) (lf 270351) (lf 270351)) (node (lf 59928551661581) (lf 909834889686761540) (lf 59928551661581) (lf 59928551661581)) (node (lf 8389566579) (lf 8560172056890246201400) (lf 8389566579) (lf 8389566579)) (lf 3342697))) (node (node (node (lf 40133852209159) (lf 878301993364799516) (lf 40133852209159) (lf 40133852209159)) (node (lf 1053944578863022218) (lf 136354072559706) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1117015867454570648) (lf 8560117987306438590472) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 1056891)) (node (node (lf 3422740499) (lf 107214598438966) (lf 3422740499) (lf 3422740499)) (node (lf 16711622839) (lf 666609717040283660) (lf 16711622839) (lf 16711622839)) (node (lf 1925315) (lf 7453223277486374420500) (lf 1925315) (lf 1925315)) (lf 3375385)) (node (node (lf 6789122479188201341064) (lf 1117015865977405536) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 125357547602052) (lf 882810541465698342) (lf 125357547602052) (lf 125357547602052)) (node (lf 15772246187) (lf 972892979239469092) (lf 15772246187) (lf 15772246187)) (lf 3293511)) (node (node (lf 1564823) (lf 10469900316) (lf 1564823) (lf 1564823)) (node (lf 1679501) (lf 118760812568650) (lf 1679501) (lf 1679501)) (node (lf 16712130775) (lf 7305793462074738245692) (lf 16712130775) (lf 16712130775)) (lf 3375481))))))
set_option maxRecDepth 524288 in
private def p26650 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13cc27887e10d861e241e1848508963b0a770c583000e152c1198ec70a4d3b4e3f0880b0f99001e6fc850509ea13cc277800704c635ac1118ed31bba14840268df700623c1469380431e0e09646c6852f1dc21c6c36187cd1dce3c261b2856909d53b9e6f683ed1dcd3c1e2e285c71be2045c6dd4ee79dce0f4a782c00709ea13cc6fc82631ad63b4c6ee804d006203e4111850509de042c6dd85c7046e1c6c361874905720c1c782827f1b513c161318d6b044637e400384f509e63b4c6ee804d0062042c6dd85c70a0a14846fb82370e361b0c0868df10f9a0d9c2b584eb0a5e3c0e12c8d8c846f088c11b4f01844600fc11e4eff87ee12d277ec5690b250a6e14d8df89da737e477e804b1da53bf60038df909ea13cc018837b88a2349c14dc44b021a37c2144c56b0b2508e610c8182800f08e40358df7000e375414485251bba010414d8cc8851308e46b5803f199201ac6fb8007052a3752035c5230a4235ac0238ddc800f0a246d4823900da379c296806b1b1a016c01080071ad614946ee804105223322003c56b000608946fc850509ea13c411b871b0d861c9c3998749049a09e400382c9060e0b1c6dd4289847201ac6c682250a0a0a246b580471bba14846fb837b046d0a2611c85251bba01041448cc89df714141ba876f0d861f342918df709d63be42e386691b760c646ea4ef986ea16543b98ef58ffa1f9211ccef51d7e01ac6c682250a0a08e2770c2250a0a14947704ef580da379c02d80211df2377477a8ef78a4a35aa77ac02100b601b46f38ef91bba14846fb871b0d861f34393806b1b1a089429683631bf2141427a84f1049a0b2477b8da90ad63bd42754ef98e361b0c3bc852d06c637e427984f1074e0e5422b844b088a37c277bc06d1bce14b438d86c300b61c8c36887750ef20d8c282837b1bee1484146859d1bba33241d3839306ea102c1ed8eb31bd90dee0368de70a5a01ac6c6871b0d861c9c02d8225049a0b2411987cd06c600542a5850509e6160c2938ef709d615a46f683e506f53bde0108df909ea13c477ac5c71de70b0c6dd4ee5808e3b92778c7750da23bbe3918e6e9ddb0f641ef8ded01523322775c1d5009e034a774c40b082a379c296805f07253b9e227848d1be13b962828e6e9dc735ac01f8df90446141411e83df06c213cc278871b0d861e24228844b1a4e37c40868447090a12346f6809d0ad20f0a770c23d1ad53b7e2978edd84aa363276dc60b029e0b9a18cc4f509e20c641624ebb9d7637e276cc7890d863b0638d8e6e9d7713c4015802717862f14228844b1a4e37c422381a51db2379c1d48ec118fa3aec6644ed9805613c40138447034a1114276801f002e2f0c5e283a108ca039410181cf025d3b061d48ec118f93b5e6f88ecf891a111a766c227012a149428f85231bba37d46fc8df706c215ac7678cc9015237b476b83750ede1b0c3c483c3078212142058ecc9daf02945e18bc5075a31f476acebb1da711446934ed18f12202c3b74ecf8a3e37d42928ddd09da00ac00f8ecf074e379c1d08415003e005c28f8df50a4a377476784ed00560e9c6f383a1083a02dc6fc826f004e114405a8d27033604ba767c5231bee15ac2928ddd06c237e41ba87730d961f942ca8669051e3752766c4ed003e00ac1d08de709e21dbc36187cd004e147c6fa8df90a5a13ac2e28ec29d9710541d04ec984d631f2763c02b002e0fdc1bd4ec3888e37c2760c1a5090a007c00b8093012a2f0c5e2816d02c2080c05680ab1bda36a41b282270ae23b046ee8ec30a0a14842928df71ad60f7401f83c304723b163c4880b0e353b0e015801706fd3b062b8836507b60f0c3c486c30e363af475fc2631ad53af602082270a3208e275dc01f002e028c75b80929d730d842288d27004e005c5e18bc506ea010401d8cc918fa075405181291d6f05b40b082029d1314042788e889d6b145c11e48078c16053c23646fb8e421fac37d41318e0a1f24403412b8262006409546238c46189c3524eb386da15fc05983d0820f042408382029d4b156c733cea50e4d1cc61fc8ea2839b070c0e680cb0406041c11680d30062070c0e68e668dab1b543984eb18e5e1dfe3de877e9d233a443994eaf8d1a16f440d8ead903a1fb2755c80b0f113aa61b483809d331b0c3bc4007800e001474c4ea78ef23a9640587d69d470da41bd4ea190161cca74fc77b0f153a5e2b58e968f47051410146cd8d9a1e8a74ec52d07253a6e36387d89d330c242e382b88e971b343a5477b8d8e1dea74bc7e10b293a561e087910e753a4e2ca87891d23202c3f04e8f8d5216f2394c80d0e513a3628e8e8b86d23a261fd837c9d0f042c09747918da21e42742c36906fd3a0e40587268ea31c9c40587509d031ff439b4e7f821a04ba73ec7c51cf71fd437a4e798292053401841478296051c018413f828204fc01846d981b603d21adc34706b51b5e2d586b50976036c10a84d10f7e1f1436c86d70f6e1bd43f9848b01e60f742dd4e7782160b0a73ac2190286061a6f7ce751bde0f7c6ec4e7587ba0f6c6f04e0187be3802739c22d004a13ec1294e71874e0eb464d4e6f844608e2736c22d09f20af41294e6b88622512734c06f1ccf01cc1014c43809e04ba618ce67186200d401c8cac9863399c621803f1861399e01b803d008630ca732c21706b1) (q (ReplayFast.packedGroup 6 0x200640188009e1712e410584ce9c2f0f641ef8ce6888b175c2224da18336032c0ec4d9d9a1a36842268d9c9a7334e470b844d1c15111608b84449e1312e435c84cf0da20d6a192c34f06493c1e0f781f702fd1cf63af873c8703015c1c04f05821a111a2a0c5450a821a9215bc229056d3bfe10c817e9df70dbc08684449def193c1924ef386de11123eec52d00be156c04487dd0dc31ef43704eed86d614f41d04ead8b7a1cfe756873e9dd3036c15546d58a6a172416b84eb049a1b543ea4327869e0c9a773c34f0c9e0c9a772c4ab095a10b2771c50b0ab509d6113809b04e93b86113809b04f139067208e2f0756388a720c3ad07523902763ca8914fe3b1c5464edf81360f7474a4a319dbe3b8451282f514613b8617782f314a13b7e4f089cd05e2274276bc6970d1e18ca76ac6a90cd93b4e0a2846c9d2b0d942b88e951d993b3e0f781f703013b3611380a104f11dd63de87748e6f07bc0fb81868dfb1ef437e465b89ee13e432d46f5842a1ad425c85ab069a036c18387bf0f8a20743fa870f0e7e206c37a87f31d960aac07980f50b7616f4137852f00ba026c01a856b0a0e09e439d87370f7a1ff436787d10e56004c275824d027217d40f6868d031618dc1934ecb8b560d3406d82a89d8f1aa431e858d0cde16ec761c81110261fba75cc6ad06b1134625c86b509a1073606880cb039a01bc0184d798a1e3c126bbc5130ad6089c04d8f0104ee3a8438d46298c961aec35246258c4a18a4352474990161d220c4c1890a2e144c71c41899aee143c6bc4185830a07c40c442dd86960b726ddc29b0ee12f1601d83748fcb1d843ecc81d0e7d1f1e3e0870990261c223c4c145030d1de675687968c97192c32485028e67079407947278b5616f236ec0a907a51b463b486cb8f921f1a1bec05506f91b1e2eb811705851b0e2758ed30b2908ee286823a8a3f14dc032839488cb39bc043837b8e3a0a6e40686dc800f0a6c0038df50a3a377428d8df708ca001c6fa8df90d8e375438d86c30f1214746ee851f0a3637dc7718cc906c213cc278837b08962f146f88ded088e15a424283c301420a2c6d446c78e3e1b2c3f280071bea14746ee8df90a3637dc28286690d8e16545e285691bd91b1e0038df51bf214746ee851b1bee0f645e28dec88cb0f642328dec8a4701240694465800e37d428e8eb91bb90a6e0038df50a3a377428f8ee51ad501ae1ed8ee0800f001c63e85231ad6088c761806b1bda37e428284f509e20a6c2908df70ad239bc38d871f0d861b2c39987e508ca16541ee8cc9050a0a546d48dd5014209e418483071b761b1c0ea8d27089e0b1408b8df08d8f001c63e8ec300d637b414d85211bee14142918d6b1cde1c7c36587e50ad211942ca83dd199201441eb8ec701a518d60a8808888cb001c63e85231ad63b0c282829b0a4237dc737871f0d961ba438d86c30f1201ac6f68df90cd2375423282951991119632e856906ca02741ee83c3018e12140d58efe8537001c63e85231ad63b0c2828e6f0d8e001c63e8ddd075a152c29185271d8601ac6f683651bf2141439186d10eea0dd41eb83db08a2112c31a8cc91a4e37c402781d5053611940948187043a166c25b46c79bba37e427984f108a2112c6938df10536111231ac00718fa148c6b58ec30a0a3b04361800718fa379c02f8ddd075a3b0c0358ded06ca1de474e858f8816109a291c00718fa14946ee83ad1d8601ac6f683650a0a148c6fb83d906ea1dcc36587e50ad218d4393858e8c6b14146fc800718fa3b0c0358ded0a4637dc2928ddd075a0d941ec83750ede1b0c3e687710d8e1f6476e82250a5e3c242ed855a8c6318d434886308e4f3b342918df7000e31f42928ddd075a3b0c0358ded06ca14141ec83750ede1b0c3e687271bf213d427882551d9636342a6805d049a3c2416485c71e0e3bca766c2251db93b2e282800718fa3b0c0358ded06ca14946ee83ad0a4637dc1ec83750ee21b1c3ec8edf0ab53b0e01d80391dee3772035c06b09e613bc761836106c637746f383e5082a0f42761c06b000e31f428284f309de3ae46ee85251ad60f941e88e6f0e361b0c3bc8ee9082a0eac6f34ebb9dea1c7a75ccdf9178b11442258d271be20434766406b9bf2009c0358ecd1bb901ae0038c7d0152332401a80b31b52089c013801f1bf2141427984ed0a4a14846b58df70ad639bc38d86c30f9a01ac6f883670b8a13ac2968ecb1bcd01ae27984f11d9d001e003806b1d8e3772035cdf9000e009c0358ed686333a643b7406b9bf2001c0358cc9014a2f0c5e28ed480d70dc46fc83190b8e36ec27484e709c613840038095004e152c28284f509e20f6c75d806b1d72149c3b786c30e663b0c6d48279060e0b12761c0411df50c6618c8df71d863b8614c8cc89d873b0c18c8df70a42377400380271bf20f6c76bcded1d9b13cc278844b1dad3b0e18c8df700d714146fc80070a42377475d8eb90eea1b4439185231ad601ac7374319800e37e42828ee11ad614946ee8eed1d763ae43b786c3063237b405980a91b5233240208ecc9d730d841ba80411992029475c43198ad2001c7708d6b0a4a37747768361012a009c00f8df90a0a1e243e683c108163b9c6f3852d09d63b0c18c8dd51e0b19a42ca4ee789e613b41d04319844e08a46d483191b753b0e1b08095004e) (ReplayFast.packedGroup 6 0x3d32539cf8f15120cac52889b50d6e084c5394f95842629427c9c08301e929ce7a788238ece1fcc3b4879d0dee108c53988229f23085c1958f089e6b3cd42dd4f8f950a0cac4da82151e12294279bca891e6e26d27c6c5ab1ed53cde5008207065629447a887690dee1c3479b8a69017e1cca79bc32b140229447a887670fe61da43ce86f70d6e3e34542820714e63cda7c6ca8914021ad4105832b14a23d443b486cb09a53e2e0288ea29ed71adc7b54f898e061bca7c3c1e51ed93e1604180f71f0739f42694f8181e63b2c7bfc7d90ddd3df632383b309153dee07184129ef308247844f778cb212627bac5f9027a11727b9c14305cd3d162d48f4494e7108c5308a730b523dc606e8413075616f27b7c0db1edb0d6c7a580f29ed73d4479d85ba9eb3163435481910c7a0ecc3378f5909151c4638487109ed33c4c0794f6783e607f40c04f6582860ba2399c73303793d8e29083789ec31ab41ad47018e02056a7afc5a908213d762a383a29eb7064431e848a9e9b0d6c3b187670ff61fcc7a64f598ebe205a7abc5131eab3ca47a9cebb0b291f1e10587c6878f0f1c05a45bf823e06ea2dcc5bf0d0616e27a8c2091e9f1adc1ad4f4d8cde1a242dd4f4b8dee1da27a4c6b906b51f1e79587c703793d1e36587449e8b03742084f439cf603d27a0c7f30b793cfe0de87c709a53cf62d4838508253cee3b587f88e031c2438047058e0a1da279cc1910c7a10c42444f3781ea03dc06e80bf14e6108c5344f3589a63cce36587f69e63209407a4f2f8f2e1bba796c5b105553c4e73d870a9df318f42444ee983fa061a75cc7fb0f813ad67958e9d9cfa03d239ec73d0e313a560338069040539963678716978b07b43ea482781e616ec412c6f90ff1208e539882181ba03d240ec1170bae0b12409c015004204ba37ac34f0de9073602781cc90230d8477c41dd8bde077236ac2250da91f761d587dc88cb00e423244cf8d62133a406c4bb1e25202e0508e9490070d3477447fd868e3ae23fac36117891f261b18e9c8f7b010c75a47bb8a2e39ba11dc223047508d6111823486bb0d1c1ae42a9869a0aa213cc22704f109de1138276878b0d941e246d984261b621c7c363071d0e561b18394849b0894126424b844a092a124c22504910aae1a682aa854b0d3415243c186ca0f02156c34d05590a9e1a682a6857308a415c42b584520ad23b6c3471cc90d661a3835886af0d1c1ab4355868e0d521bac36106e90e461b1839087270d8c1c9439786c60e5a21fc367087d122e25d848a882312fc20844878976121a389c76d0e251dae3b6876a8e8f1db43a346f98eda1be20f6c7c903d91c363e4870c8f2b1f243ca479d8f921e723afc7c90f751bde3e486f68e0b1f2438240138ebe004a392c75f0e491bb63af86ec8dc71d7c371474d8ebe1d32367c7bd0d9d1bae3de86ea8f4b1ef43d247f38fea1fca3cdc7f50f351e163fa87848e871fd43a147ab90061eaa3d8c8030f611e0e40187828ff7204c40847b990261ee23d4c8130f511d6640987588fa320743e846d3903a1b4a3dbc81d0f6d1eb640e87ac8f2f20743cb4757903a1d5a3f5c7eb0ff51d763f5875c8eab1fac3aa478d8ffa1e32374c7fd0dd11d4e40687528f9b202c3e646c190161b023d0c80b0f411a36411868c903f209c346481b903e1a323eac8250d191f4e410868c8fa3206c34644eb8fa213aa3e7c7cf09d51f363e684ea8e331f5427547178fa613aa0f6c71703d91c5638a81ec8e271c640f6470f8e2607b2369c70f03d9004e36980128d9f1b3c00946c98d92004a362c6c500251b063608012847b088c287823c862b0d2418a431786920c5a244c4bb0911116e25e845a88b312f422c445d897a1172209c4bf08250efe1b283be87870d941e143bd86ca0ef2265c4b90995133625c84cc9e3b085c78e4f11869e3c421bfc36906fd0e061b483809da713147694ef7869e3bda782c36f1e093cae10a84d09d9b15c476646dd86da1b72794c5131e01147e1b1851e9d130144744437d86d20df2745c0511d153c9e28e8e849cef01547514421898e10821bcc36906f10f561b683d4879f0db41e743cd86da0f32261c2311ced0b961a882e485d30d4417442eb86a20baa220c36f08810ca61a7832886470d3c1914321869e0c82129c22d04a50afe11882be858708c4161444986de1122221c36f08850e8e1b583a288e31314238446f898a11ba236c4c508d90b8e1a882e285cf0d4417342c784620b1a160c23105810b1611882c484ff08bc13f43a586d60e921d0c36b07410e761b5839c873f0dac1cf43d186da0f421e9c36d07a5111e1b7844688d7131423544998986126278fc3011e3d201e26288068d8f08c43634edb86a23b6a746c0511d193c960eb812a9e471f0c381c8030e051c4638881ec8f671f243d9474f90061d3a790c19d03b1367614881d89a1334246ce4f1f86a218040a182e69e3b12e435c84ce9e371ae408f8f0b0f8e3c626ccc32d1e29342e685844f089634f2685cd5108a238aa222c36f088934266848d0b08a23662684c44f0896342278cc209065a3c5e0c781ba9c5b11442278e2c83bb1ac425e8f1308621edc3dc881d10261efc3d784cf03ba116a78ac2171e113c4e0cb864708621222788c64f0645134e25c84d286ff01341bf4f0f86a2050c1714f0d8f86))) (q (ReplayFast.packedGroup 6 0x2dfc023823b0e421fac15883ad170a2b7c0be8b8b08a2112c59b902b17050ac61a78351144e28dc1588b851716114459b81771f8a0c140eb860f16f640642f3503783aa310a81ac1d9036e2e264f889ef065e280a5c0c60f060901fe02d807f04ce2b7a03fc05b06a201fc1828b870a1a409c5bb803904761c6c3908e990fd6183c5c48b83170e1a5434f862b1702408e26a847c97130d3c2e690290a422e2c5c485e70cd2113c32e8b7b20462cda03fcb8700b601fc56f803904761c6c74c8b8b170e0c0c03f8adf170a05dc59b844f17062e0426a847aa067148420183789703115c22f8b8120430eac296805f072901fe0be8b8480b72de403f805b16fe40cc0dc9021170e18545c55033a062408628e81ff03ea4082818c6950d3e18b202dc05b166e11445c54feb874e14b4771405b971608cc03f8b8502ea2b7c7f5815100b60ea45c0853d206211e423b83a3089600540108b831cfe110c251842ca06314f42b084f1200e112c5c1500788be3bea02dd0070896016c02f8b83170240be22f902d8a7a0e8a815c04b159f043409642cd944e274c1778a4280ff0d445bc8a310d2a1a7c316807f0066011c7938b7e80ff2de45c5835114621a5434f862d205a40ac59b902716ee171c28b860f1cde1c6c39087eb0bce01fc80f804b16fe04b4225810d170501fe5bc902716ee088c567835115be01fc5138083134101fe1a78345059a0bbc50688c9146a290c52782af0c7e01fc2d586a90d1a1b043a180df055540b61a88a31204e2ddc2e385170c1e2b3c1a7834513a227344e789cb13be0b342d586b704d62b7c01c8e6f0e421fac2f3863f065e406c34687610e860d6c0ef82aaa0570d44518855f08a22dfc814c3f706f1409e1a783510d8e3f545c18b37089e2e2a812c2931711408e0eb8342a0433a1480f805502fd407e28e837ea03b16ac2dd501b869218fc3e8501994860cbc51b50178d6e3db61098f6ca02b1dac40f49bd842e08544de4fb58baa3ed2337c63f0cdd404e26a8424a023010c11a500f817e081c0de500d8bde18627dbc0e31f6d34f61ef8d3ca01705140c050098106325a7edc21501ba3f6c26950078072145c802c08906f70dec7374fcf8d563f3a801c6bf0c5d40067a5835c9fff063c7fec63f06293fee19e8ee69ff31ae47fbc21509a53fd609b85ef08b539362d485ba8e171fcc3854115829e11c2088c1150222080a676ce4d19da0f6c7184ff3869e06741014ff1833a0c9a3c3c0830f0d129673684a4878f066c07283c685bb04f416e4fef862e0d6c7f6c7590ec5208e19f88229e93085c7a44feb82ee05d41364fe984263b2c35b87d90ec20d727f3c2070d5202fc4744733840e1bdc38687329fcb39f407943e187c203ca7f1c05d04993f86041815e9fbf082c7cf4fc79f8e06ea7eec04b01253f6e208879b8f361f127ecc0d103b13f5e3fb85ba9fab042c15f4fd3829e11ba7e8c14508dd3f3e2698eb90cd90b762fc82dc9f9b00840934f4d9e9a1e627e5c7130f3d3f2603d80f49e5f3cbc07a4fc78e1a1d6a387c7030e1d3f160bb812a9f8701742978e649f5306442444f9d9d361f3a7cac27900ba1b3c39d4ec79d361dc213ec65704fa0c9a546ceb909a52a260268ea2950b1c0c3b2835c94ff150c1d14a738c6e0c9a534c7b10f8529867d4841094a309bc1934a198f721f024f0c35b037a26d6386876891d7037407948e98b1a3eb23f7c18f0fdd06660cc819b00611fbe1988f9c8f0f04d40af41b9936a3e540dc45e58df21e1a0dcca8914e606e450c44a585c20b0a0dcc1b914a10f8673d8714876f090c17441b9951216ac4da834d13c229a425281b911d623a424f84ab14fe2a3476384bb0b1a18f41978fad0b7629843fb87ed0fde0dcc3ca87d90fa21fec1f08ecb100614d433583b71dc217942e1873c94e71adc52849e193c21292411c19d1dcd12964118a8d150a2a244da81b9143229447e184a514d128fe0798e7b0f8a3caa252ca7311d623a42528f2b14fe1bd451f86d7832e191c36b4fc38d6a08540d583d709a616ac3df87c50fb239ec3f98ecb1f4a1b642dd85bd013615ac01a8507018e16547e0c6ed0fd13efe13f829e90472a1454489b51432294410a8a7311d623a47958f090dea208a7dec3b30f2e10427ddc6030d493ee61d98fb78b6210427dac5d10d493ece2d882a89f5f156c7d5ce9b0e393e9e02080c694031f6476549e1895206e2411c32f147d06e67d388231f5e2a3454489b5140229a405f820714e6286406d80f30dde1bc473d87d90e121d9c765826f14a21adc7d5835d147e0bb4773818b03de07dc26a81b90232047c0c189e09f631b047604faf951226d45008a69017e081c354858d14323eb606d85ab104d3eae0c7832d03793d861998f609f533cbc0794fa7936a28044118a69150a2a2405f82071e561f1473d80f301b628627d2c0db01e5208e4118a009f3f1aac2694823936a3e7c5288a89040e1adc4118f4f0666129c5464f9f936a2a145288a7311d623a45448f9f065a3e9451f4f7986663de27d2ca190dea3caa7d1cee71f4309bc7654f9f936a2a141038f089f3b18fc18b47a3898a1e8a7cdc6ad1f330d6c33787fb0ec53e5e092812300613e3e3ce87d49e9b1ec422e4a7394e626d279bc4750f1129ce79b834114e629a4544832b151a1aa42c68a510426) (q (ReplayFast.packedGroup 6 0x2d1e5e5844b177d15e61a783511faa103c5bc8579168e112c5a94bab848601ec1364579881e11442bc477180320084049457996f215e236ec3ff20e515e62268c12881f2de409dcbe1069e0d447ea813a87eb0fd436e425d869e15e4053413b97d6113c5a0405b80b641dc09d909920da1dc482e850d0466097402d8b0b080241f209dd09920f641b43b8905d0a1a097402d90510276103c83583e9213a2ea45d78ba7171e1f2475e440fa0da016c83b8baa827742643b8907b007241b482e850d00b6414409d909d17522ebc83c8ba6827702741b290990ee241ec01c807b20da4174286822300b641441a2858304761c6c391871d1d321b843ba8e9b17e62e9c5ee8ad31fd62a3c5bc852d072a0e4c84386c1010e15642ad8be1027616a4207820d02061abc0f68fd6a13b41dc02d507b80b641dc836907b00b53aee75d8592a0e30eac8434a6194c21fa2836d099214242743b8905d0a1a088c02d9051068a41b403d8e6f0e361c8c38e8e990dc21dd474d8bf315a62f7458a8feb151e0d8c2969087211a0e54043855b041a04dc36080eb0202041438987b51fe941b684e877120ba1434737909d0ee24174286825d07ae016c82887230eea41b4838805aa1430ffc12e506da0da0dd284ec05b04b21dc401c803f008e097457483fb15ad417602d825920ba427461190a120ba1dc4119825d07f24222850d05d213a308c3b88af3007239bc82e825d0e461dd45f983f917c92fce3b8803904ba0f5c5f9509da0ba1dc4579803904ba0f5c289909d0e461dd41fb8be517e72fcc1ba509d8ee2144c84bc0391cdd2fc62b58569173641ac600477180b609645f88771212e2b7401a8b0097e3425c5f8877104ba424c84e509fa13e00ec01a8b14a13f2ba40208ad6a13b0fec5af477180b609543b84b07960e41ac58e509b8a5a15623b8c77116be42661fb825ca12f095402d4feb95d2017c5ee4e9f9d3e0f02547cae907562f7239dc73b0dd62e1a3b8d05d00b61dc412a8b6a8ee3142c12e83d700b6414412c8aeb06ea1dc474d87770dc60d4412a825716c22b745ad805f0a5a3fac843906305ea2a3a5f9d05d00b641441d683a917e542561848b9284bb016c12d825ca127011c01d8adca12313f413f508f83aa034a846c09b013a2e4c8358bde84bb016c12a825ca1171dfc38b473d8ae21cf4766506380761ddc3b886e31d3602241798ee295d70e9c1d68aea84bb418c12e9089a11214342858b5ea1132f9428c8b6a84bb418c12e805aa10713dc2d04bf9875a3b8a5f8c25900b52fbe1a7835102160b1a5e3c04b02ea024a098c13102b92d3680e873f10052cd659a845116e12d0e0d584b684bb09745af8b6b06a22dc484481b90c2a2d9c5ad830502ee11fe2288b3484bb414434a83510d3e11fc5f98bdd17f2011c5a6860f0c5618b412e8aeb075a39bc38e8e9b1dc6112c228852917de2d0c129810d02ee00540964b4da0a20d440dc861517e22eec182817708a22d0a23fd08308fe30a48448bc7008e39bc39186e121160ea45798c1702ea11445a6508b82a211445a68c1702ea421c5794bc786a228c41828bc6a1131a5434f82570c5911fe23f825d2112183c83fc04720fe39ba844c3a7008e0d4418281511cde1c8c370908715f21144578817715b5421e02f808888ff0e9c29680470d2a1a7c31681b917860964843805f1cde1c6c3918e990dc20e54044845702a2135423f508795f2185457250838d2a1a7c5f28beb21062ba412e8bb90c5a18540dc50858086055c80250838a5a0d4401c83ab00be39bc391871d0dc23a6c044855b02a2183c518830517712e060a88b80a1030054010812ca0ff1c7474d8feaa0fb41445d38ba916b22ebc0238e6f0f9241ee12c8ae2a0f31f247375077869e0d4416082bf09f20084129506d874e0eb483640a7814e09fa83ac09b018541ce26a842ca0e30964574506f94c21c62836c25915d53bc677883748f9300ec1d587230eea1fd41ef83d90f9129863928e6e8f9314b41d5805f0e361c8c38e8e990dc23a6c3e48089010e156410680dd0b6a2982835c34f20d315fc059827ea0cf1c9411d5065807208ea831c05b06f20d442768253002a3a8a830c7cd0e3608da7cecf9d0ab5417e2b587cca0bb096c02d505b8ae20f0282cc4f707a13ebe2868faf0475415e3bd86c4a0ab3a643e450538d9e1c8a828c351209f151c03b825297872f0c60f8615182d1b762bb86dca09b0fec73b504b8126412600f80d2a08f26d40dd5045813a410e39190418dd6031a1c7c52d071d40fe24686dca07b01b41d1503b814215c41e15039813a031a815c45f2045409e00c802701a5409626a84b69b3b0d3c2bc8731002e09fa5c5c7210fd6179a5bfc06d01252dee28e837896f30d3c1a88b75822e175c1634b558aee168259bc51d15bf01347544407880e3aa203fc747103d016e5ba8b3700fe2dec02d8b5503fe0d3c0fa81fb04c6098456f817f16f2055c4e889cf065a36744e24b7580b62d548128b7517160d3c34d86950b0601fc5bd867d0cd2294c5bbca03065a29025bac05b16aa40941a8834f1faa2ddc5bf8b7503ae160c5c5869b069e1a545bd867d0cd20c245204b878136031a5c2c309170715ac7704b7f80b60a045aa407f80b60a3c5aa405b80b609a403f42b183020c1203fc05b204e2ddc5c3850d00fe) (ReplayFast.packedGroup 6 0x3f4a889c5390a761a92888c4d30f36104a887c3ff004e00640e880d289f713ec2798560a21b01d41cf510b8ae6146c28151098a7e0e82883c6a30d3a13140a6846f220b01c41015103849e0ba21bdc37b010944067da82c4a1ff083c0ae498f8412084c107898ea1fb27c408f89d0a1f70cb44fe4f718b5203743b487670dee1e743f98f7101e928fe06d8a3ea1f303742d48412a1ef0f9c87ac0b1092a0f4a879c6bb0c5543c62d48f86a1df203450c84cca1db082c0dd4525841606f21c0c525070143ae2e382b6a1d30fdc7514ec18efe1c8a3a6c2230e9a1f340028ec0a0bf00e402e90049dc7089c283905e9d8f3b1c77150e780ba1192872ceab215d438e1d687f4a19306ac86450e187ee2a22831c3ad20c5437e2978558a1a7085c35c835d0da23c72742d0d306e9015e29280571d093e3e7c784129f973f2c2084f838f3a1042263cf8301e9130626084c70855437608582c4a1b73ccc2dd50d98a1a3c023e9c61910021f4a86bc0650a6e0e4a86ad07706b1101e0288521080d3c36786861ea1a71ddc37680c6a1a3015474244038806433e290837ca19b075c25850cb816615fc1ea50c98cba12ca863c10b02593ece0718fb2a187082c85ecf5d09a5399607e85c51cc91b7e37486de9f333d041ae4f878d6a3cac7aecf330b791b2637486c89e833d043b34eef821a110a70fc06d073d19c6355867093c302fc10386a906663e1c4f04db58cb2069c1934da58d5a18f47cc4d4580ee3d7267fc2fd05d133f67638558984f019412545cb8b96173418a49358dd63bba37ec3f70a091b8e2bb83d08c6b15fc1e9450586f20136028804d00ae01540198017002a14841bb851d0c6a113c04c90731951026600a8017006618d4227809920e633ba04cc015002e00cc31a844f013241cc6c14099802a005c01986350132113c8398e608133005400b80330c6a113c04c85050dc600cc737871b1d5642fc8398e4e8dc700cc2828e6f0e363a6422784ef002e0f4420590b7215241cc7224667881642ba04cc4ef0a0a13b47318d8519e2026465542f7813a0f7406140999e521c843ae87230dfa1c6c11180fd00660d9c17b8da500ba0264360809b012e36d46158c270066005c13f83070506387c0db833502420ce4107815302ae199c0f6876906b90bde00a8f290e421d5439186fd0e361e8411180fd00660d9c12982c904ae37ec0ab82f702420be410486b3036e06b41ad87650ed220043af86190d0e17bc2f585ed087e1f342b4848a8c6b18d48398d5481330d9c08180990d8118d631a9073189918d628284ed217a24d427785051a8a33fc1e8840b1a0218d420587d71d3242dc20a8cfc8c6b141485484d519fa0eac02f90b721661e0430786e30c6a120a6a2cd45218543160cf8498a18741cc6a550c18816404a6a2c3d11cde1c6c74c840b216e10548398d44a0af120c2ff847c926b24d48398d56a04b1acc5e24935a182340449a87931d561bb43f083dd0ad202742ca80c70cba06ac812493587ba15a404e8367215e0f0c205843108720e8467e852d0756017c1ca893520ad4306737871b1d5642fe2c790aea17b41cc65b50bb8a5e017412550af813a15a485750b9835612d285bc52d0756017c1c950b58a5e3f8a859c52d0756156a858d07d1cdd1b1639486c4a15f0f741e0448182a2115c3078480a15b0f7c1ba50ab8d2e1a4433e41158c160452854c4ef09da10541d090a7803e0f42749c09d0ad20f7474983c0a14b00fc01c8c38a14709ec0d1832089bb1374737507d8e521c72565c48d1e09029e0538acb20f9428628b85c71cde0adc3a4871aa0fb0a5458a4acb814e0a54565507b87b22cb283bc6d30ec1404610489e0968b1c945a0c519008e39ba053c0a7179a2bf659f845117b5029e0538b1515972b2c57e4b3b87b215a42ca4ad180b608941a78247048a1c643608563012a09fa565c4511661029e5668579014e2d042bc8ba701f6010c569805b044a0d3c1a28351050a2e4c18488c1141628d451182a105aa0914808871b0d82268c04f907684bb0b2c17c41b3801e0ae2053c0a7167611445d840a78366029c2288285173d029e28c8047167241ac12e80a7168a2d3c2b183d91cde1c7c77a8d7916a506ce28c804700b60d3c1a28351061239bc5058a3514461c6c39182a105aa3a8437e81b315960a644d18b4f042615ac13c809f07c106ce184834f06a2288c02d8a0b05ae0b5416582a1048a28d41b08225068a03ec360809f03662b4483b89a2836711441a78a350366273c08f89ef01a228e41b98a36836705441818121037206cc84c48098ed62022566c57916b22b342e38b70959b41f45ae857916b22d7c580907b16b60a145ab830904d242241b0805b069e282c1a88a2305aa091c1508a3516022b34112834505322db44d1856b04260f84080874ca13b016c112869b0d2a0d44334867d14361b0c1238a3296ff01245bf503f87e640fa3a6c2b90e9a1c6284cc6b30c3620243b5835ca0fb0a54580507b96022d6414a8b5d00b60b2c1a7835114460c241428b56a0f30d3c1a88a23144a0cb44f6507784260f82836c415084d11fe5b8847f16bd417614c867ca0a30984587504b89f213c42b04feb8092412a7ebc3d701a5304e28d856097e70d3c1a88fd4814f0d3c0534beb87fe10b25f0c58d104d2f7602d824304d9)))) (q (q (ReplayFast.packedGroup 6 0x1cfc829c6af234901fe25f834d0b6201fc1554d718b521abc2aa85bd0fe21fdc3d88d708df740040794121808639bc37d81209fdf09ac134817e9ae31e746b84f5d8aaa187a72dce5b1c6d33462d48c3e8eb3037480b474199a216f2340c5a90d010f362be83cc8e231abc7ae41e58d6e16ac38882a903be07947f747118e821f643ac8761062e076c7a743599f663edc3ce874482af088c02e90530469054e102835902ae054c86a4359840a0d640dd81550e21430e35a90c2a377397c1d58e4495531ad43558aa8894b043c25251af8b0646ba8bbc6b122ed26661068998954b1abc5524f7b8b623dea89fc60b227d4276287909c9db3144c76c4fcb897e3f2a884c41b221138261088e08a37325ac218897286ff14841bf50db82be1c141aa4e5b9cb611346ad4def8d6a436c6f751b7852619f279dcf3b234130fe79d8f4e987730ec1d38c3ea0b70eb41d48e469e773cec8cc4df38142416a6c2c5151b09326668f8d2d0896349264acc9508a211346f94c959bc6113c6ed4c4b8b8a171c6384c49992a3124625844b189d325664a8451089a328a64acc99089e32528dac05d06f546ce241847b028a11c28d6c32d235942f635a90bc9cab04fc0c345d79c6239842258e54822f175c08b51b18a3224d28d7c51103113d0635b8f411ea146b60c79010a35705fc0c2814508f504c61798130a353083c17a91a0a34f04442214f5d89a215547ae51a58aaa16f28d1c50d1269468635b835c9de31464778519f9bde3cce79985b899c30ea46704f358d6a3cd28cec6930d3a18b27d7c52f1f5d466e79d8f4ea3331adc2dd4fa98c7a3ea28bfc69d22fd465e0fb81fd016a04fa8cac57b082e0f3279fc2151e7d3f3e2f08fcea27333bc1ee8e4e9efb44e47be4f839f061da279fc0bf1e7d464e40e8114a323019412651778d6645da8c7c4750305463626a8e609333083c1028998a317085c26951898b36140a789c7fb0cd503be78980ee822f045c22351878372269417a8990a30b0bc45045183934a06e417889a0a28701948a151818092024a1cdc9b70666265a03cc39b00f145fe20d912ca2fb006c01480d2a0930054824517b99be0eac6755179874e426a8bbc6a7154d45d66f38df5074e37728b9c27b016945c60868128874b14fc1d24d4187b635028b7ca49146a2034525516d8d46293a552c6b10d662a9201bc035006e32da232c05f08c9367e02f805d1b3d45ae70c8e05075a32328b4c53f0739459e17a89d28483090429351658a3614e28b1ca8b066627fa8b0c511224945764f5833314351a8e4ff832d14791a8635186990d421a4c8ae515f814a028c1014d718bde0e146b8845c90131a7423a912d0a7e20228aec54104a544ce1178231125639c4481510785ea456a876d1330dfd39063ce87689c27047c1068083099a384c3e081e321d9202672091068ffb082419987fd1012186a899c1910da50d66102913306b1456e08f820f06661ff4899c7650ed21c0c3869132826304d42f88130a2b311cc7e95157845a08c41725133a266057279cc4bd1e7218f440dc7b9103545567ff8331031e3f1a791c4d51a4d14e629c85608c371a9c2f0861a9c27047c2668e099e46056a66ace1319aa38227a6d12d22423cda6becdf71bba0f7c66440c98aaa03226bac04f0251032617880c89a7b35f41d48d748d0303747a646219aae34f465b461d8c421a0430e5107a2420e741d0900b0042441c0e3812ea2a70cbc31f85e10cd945461058998a29f047c4f550ed8e1243b28a6c0e31e9b04f47a6514b8bc206e27a6c3850bf23d328a4c4d50c551b2636480c6826304c430d4a8d829e0baa338ca8d0ce1116e09e845aa28f047c4ff4c278a3e309a7a6cf4d082545161b983ae9c8300541d04def8d6a132a6b8c1e9082532967208ca499970eb41d58d708e1f1c3c0ae4cc79bde332c66283d9198d450e29b8396a283069c0d08446a27f053c174513d88e618ca89dc3d7084d3bc60238ef0984f14dc61351398f721d8a89bc5df0f9924d601f893520e9031601f8935018907066538e310752390a0dfc1bf03b6070289ac6990d2619f2899c1e3037510162028ea29e1b1ac47864e71834e0ca2733c80906b1156629790bb1cce1562655ca4f0da22a0a652cca51ce2325a64ecc9d19560e9c64c51318be204d45e2512f8422134a3fac3d90fe9147e397877f0a3d448e00b9122a25b11d47e84d7b98b635cc1d48d7aa2570e1422e4127820e049a368cf1d0da21db2894c4d508553c3678684d2819317c430f40c58192000c062512580764492893c3e7215144960438dbb9b761fd2668c8010fe1333e66883d9199d33561ed8cd4a247007c0494cf39c7239441ed8cf2a24301b41d04cfd99fa0dd288fc7ff0c35073611681cc86f700e41bd473d86ca1cf27c2c20d1f09204628888108f9314443e44b4d8b562d3283fc50b20fd129603984a48f0f08343c34f6f84263dba885c539221528fe10a8a3e9677010c7374aeb8a222cea547caeb151d3ee60718fb89efb065c7be511d84263e9288dc2151e11133e25c84cea207146488d414b8296440a67fc14319fd429602390a49fff0cc47ff4f6184123d8279bc21d1e6d1ef611187bc8edb1ae43b6511b808e0dd2871c50b21c509de04d856b04ed446624683d2a22f014c0eb812ea22b041c0974fd38c16) (q (ReplayFast.packedGroup 6 0xfc45e190b88a6b003414b8c1887eb146c2d0429d96ce003460c8b2507ea0a745e943f5801a30641468b9705162eb402387bb06121c6c7508ecd17fa2f0c1fa4531852e2f4a145cb791816112c60f400d801a307a123c157170908f61478bd2801b14441b0805b044a2b541a783450896302c5bc8bad0b8e2f7c5b38047047a2f4c0068b9720d20a2c5fe8b250ad20f6404e8f291eaa1c6c391865f0cc63aac3e686eb215e14dc29a8531018603747c7400d97be2d9c02384511692112c605810d16f22eb42e3851106c2016c1128ad5068a15ac737871b0e461c7c75087490f9a1bac77a8531048e43ac8f981010626287459283df170e00342ca4a1d821a40da123c05b048e09dc5f0423d97be2d9c023844b18162de45d685c70a22160c1b0805b044a1a6c1a78695065619a411e867d0e361c7c3a48ef515d62ff48358b970ad60c2458a87cd048e28725efc44b181611445a4810d17be2f8681b8b2497bf11445a4844b1816043488b8bd30cd22de45d6851107be2f7c5fe906b172e485c7488b8497bf11445a4844b1816043488b8bd307be160c5bc8bad0b8e0d842b4909c979b013c054908e9787112c2468c0a898b13147dd4bb98d522f820efc4f10b4103de02591e681e303c40ef80f68c3f1abc3b2876710021fcc5e1861e8f53134c22a87a90f812e9e356819120212e4e06e8f2f21f128662698a1909152dd67998f2a96bf0ff42d04b158b8e0c2415a46338c0218ca574c5ab1f0d2b4e2478440924b325464c48e5a29629aa460c117022921be4928923006121b6437886d006122ee0dc82f513a9041608291de8e3315742af85028d8b14642868dde8ccb144428585151cc517262858d8489ff43b471144f389fe13cc2d0440f89ee13bc2b043358c020b9a125c19903b103fe362824a801b00fc11a871b1d4209dc150856b0a261c7c77a87491d061c9411289350512081c35480ff049a0034031921f0e3103fe2708535056e1f5407f81ec861710541f3901282770ce406083350cca084c5e24011881e2d7c02d822515a60d3c1a28351027600445058a23146a230416582d705aa09145dc826904ce422457489a3147a08dc01c821301b646842d58fe90d6e1c6c3b4876103da1f442b791e285672e0c0abcea10e363ca2008c13b081e2d7c0ab8b15007e00420abc285052a2dd2008c13b081e2d7c1a7801106122e4c8348287050a2f7c5f38b150ad20f742898f29211a3d543918331208100460088351068a016c569840f16be04ec1858bb9044a2f341418295052e2e4c58a8be7062642347948d770e361c8c15186e102ae0b5c12286c1119209a41338be515d223942db901523c1055e2078b5f052a2c54846805b06a222ec0ab401186a20d1402d8ad3081e2d7c09d830b1772089400882af056628242e48bcd05060a5414b8b93162a2f9c13985131e521c6c3e6852f04d22f922e4c13b06a20abc512869b0d2a0cac184832f172628cc143867c86170b2c11a8a09144a1c6c7418749134228bc10980db0b561adc2e482b70016064c07f824d03da1c4c29a8769103e0c2c8d245c981b6084c27086430b92093434687d1103e018c3b087430e26469418682a882770d3c1a8813b174d055e0ab826715d1103e2078ba700b609845dc82cb069e0d4484a8a22a43f17245e25095851e0a045bad095179904ee5ba813aa43b00f40db80c69d77144c75d8f28a437041c0259115025a071c75b4995841e084c4ca514d8b62453290cd1890cf9485e2b58594a42b14bc165855b0fae3a0c3a4824d00160ada909c22701361b02338c6ab0ce143b6722844b1c793eae0038df91be2112c2278ddd06fa349a1f7c3ef00a2034a3dcc50d20ca3eac85947af8f721eba0aed0ed02b9484629e839ca3e301248f8520f815a0f42906c145241708640c05209902a481e400861a8ffb0bc43fe5205834e1964192520390321dac1ad520197c6112c2468c0ca3ff07e424c51fd8c9a12627bbc1a71eed194632886550a053b4602091e91da20dd28fdc4bf097602842b883c4a3f317fc31551f78e4a3ca28fac56b1ea547a625f84bb23d147ce2e382b4a3e302a401851ef80423bca8f6c4bf097615a41de438f897e12f41c751eb84ca2dca8f4c09d077d479e0868030a3cb09ac61551e39d42027c13c81930d8147868d2835b041e02128efc5cd056d47762b483c2a3b700d404350638f021c948324e698a5e01743b790631d063f8a6d7c5a9218536ae23b808a9a7b0d4430086a48c6b02cc31a454780ee151a665c5ff0c593196734825298bb36ac6d783ab18c9315e62b8ccb1a79151e2a383a098af317462a83a718ad47667da82c09f8f452c53147ef831e3f1c3f745cf8ba6173c35251d78a3a40a2335c63d0cd53cb60718f2ca3ab17f42fd8502a3a71adc36c88250e4d47461ae81e90eca1c0c7f04a8584260bbc5428786a313165c8c45001842640028e7cdf11bf2112c6ee51cd8c020c0480151cb86023d92800d00101e93f861068fe08e0b1c148d043cb879610828e4c26b0c61471e3578ff70f861f1440087f30c322f0e34585bc811b2f0c0dc408b8bfe11ba000c08d0002022a8b4c39d22d247162a186a4a387084c61f51c18d6e1aa455551bf8b56414a8dec2fd1ce94696109835a8e8315542d587412019435610986b71ee20d6a39fc5ab0556) (ReplayFast.packedGroup 6 0x7060e08c9b06d20dac4688ca504ca35ec12d8c0b00720ea46cd8bfd20fa08d20e0c36b06d22344652825b09f631840e08ce9193f0da41b78c95992e32842258ca898c3326c1b4836b11a232941328d7b04b600bc1b6836f0a26329c64b8ca1193e318464a806517fa33d47418c3d0e362cec81b8c4c994f144c1b480390752366c8588bfc99370da41b588d1194a09946bd825b09f60db41b78c9b1c76388c71e803b1b3e329c6748e4319ea337c1ff8285084e3b646d8840b1be533d6111835f013a3ca476c91dd0e3610e43604ce987fa00bc012802b003a23dc145886d01062132653c36906d6388c1b68e3b11a20f641ed81c10532337a64cce6921c5325601d804718b51fd628887f498e333bc1ed8e4e98df16ac4564c1f8b5622d260ccdbb0111305e34b868f0c5d302e1b4836d192e327c1ec83db194e0a6461e4bfd8a6e46425f3c36906de2f966858e331ab2113472b4be1920204544b64bdf86da0dbc8fe4bd381b62f0e10a80f2975b02dc0794b97842a3f942694b85828a0dac1b7847508d524ee1b6836f120e3ddc49d496791f604544b34851822a23da422c845022a21425b3c6b109952d265a4897f0d6a261a5a4c6af0d6225ea592c87f022a223258ac14508d51de606e83db07be3d7c3bc8e4c95e3163479a4ad584323fca568c33317112a361978fce9503006400b81cb0351298633b86730d491b8e20a86e294830cec79049ef834645ca48fcc2307be2ca2337c32f0cdd21f61ef83db18050abe1f282ae8ae715cc2ba86a48b3316742cc85028fd7451c4ef479b945e277c1778a4e8e9b33a42258cee8e7717fc23646638a1614bc67e41b3861206cc13c43f187e22d5232fc81d1db514162828ea28c1705142ff847708d9179e3cd8f2a8b431edc8b74591826a289218cc3192205133e10a84ce8adf171c90a456d8c162a3229ac3ad1d8e438a298c48d022d13d639d8b82885f017c1b38e990d8210f4810440787ae10b2201c57d09260f4a1e8c4150a8d01361eb83df009a41cc6e243378b9e111a158c0ad08320f3a14ec493079901361eb8e7707ae013414e8b7b1a350a761ee83d7053a0f5c026838105620cdc67a9063216e430468c433787ae39da158c04d07ba0f5c15882af1cee3452158ce771a2d0abe85484151d52005400b90590741026620a83a0809b0f5c02680191d45013620182b107ba0abc15883d702320f742c180b716f602641bc84ef07ae0e048548ea3002e01341e88dd108160cda04cc07b0702372c1bc80991d450abe1eb83811de610bc22f8407055e2dec6e7442f855e3732203cef308ae0abc6b18dc720c64082201c3d709e20de219bcd651b92418c85b42b99d3242da158c3d707ba0a72157c48d088d0a761bc8a891d4613bc6378017009a4464638428b8c02472a13acf4b01e1091e2f78f5c847b081c05f8fac82a716ac7568eca82770cb47a8410185de3cea060d1931db500360808bd3001a08f2046ca61242d00360a98b6702760034008803f05162e5c04d829d0e461bac06383d716f604045e981ff069e1a540fa83510d3e03041a181d70c56023413382b08183305c1458b970136054c5b3803f04ea306409d829d0e461bac060810117a6091c289871f1dea016c38d8ea104ee0a841128ad5068a0d4434f865d068243cc2c885b713da21f44f881b9048a0bc436091e306ae084c09c9076853b054c5b382751e523062145c10105062f4a13ac1010a6108f614a8b2482a7040411e413b82022f4c1a781ab0686197433d8c19183e143c09d8b2502a6091c2c887e90e4a3ca41478b66848f0d3c2b58569172e41a45fe4153869e04045e981ab0686307c33d8c190a1e04ec1478b67164a0a0c5cb856b0cba3d5405f8247169200fc737871b1d423b840c7805b1aee0a84006801107ee2b540ff834503ea2a24578818100ba43f41bd86b702a5091e0068011036b0fdc73b413b82020a545e9410182022d241a78351183e09d45b380430a2e0a2c737871b0e4a04ec60c8669089e29044788a331436302c5bc8bad01f6171c18481b482770a2c09d824685170cac00680110d361a5433e85211d161a6c19586950cfa04045a48c1f001a00441a781f503f62c940ec81b713de113c6058b79175a36741848b9684eb0cac34d8695236e0a44123c10116920cac1a781f503f640d45924101801a0044080805716cd040600680110202302c0868c1f0a2e0d3c1a88fd5175a171c195869b0d2a100c81b8c190cfa2c943348a41007e1eec12388f11466286c157871b0e4a06d65688b968203307c1a783511faa2eb4195800d002207fc34d86950d3e10bc2368403183219f43348a4114a629ec19684310202280c5409069218904ee0068407002104065e98b97061208cc006801106d2016c34d834f0d2a100c60c829f1d163a24289856b09da13d428e9219183e305c2e386690a5e247c3a6400d801a30641498b6705162eb40238519001a306456a805b068a307c2e3829d0a6a2f4c3dd871b0e423a843a487eb0eba04ec32e85e70b42171c1848b151dc209d415c8339066e0b5416b856d0ade0a8408081b5204904ee0068c19027616861438b968277011c3dd87230e421d74375871b0e923a841458bad0b8e003460c8ad500b60d1404d8309162a3b8413a8ecd05720b5416b856d0ade0a845fe81010276))) (q (q (ReplayFast.packedGroup 6 0xd243ea87b3032e25b45c2887712862f841798fe110c11f060648977097615c444e876d106e23d41a486b116ce20fc3df476d86da0dbc31b8647218a25da2b8c8cb106e032440b85711306082c35884d30f7e1f2c3b588510c6e0db41b7864712ee12640fb81ef0f821c241b5832d1e361db478c82f110ee0bb408c89010306045423d48518d6212e447a8349107f1f4445b88198b56262a2b8c837019215c440b883f10322116357898a907f191c24d8976903303242b888171032108c4b148198192205c4c580c9102e218425f88370192205c47a83490b521f543ce818f040e03745e28be110ee2e144b68f3d1285205e0648837066217840d5830706d20dbc40b83431a71205e31f88370d4e0cc42f0866d102e1c3408c8f19119515c606485710c7e20644a945718ae220fa40cc845107d15c60648837108a254c35383310bc219b440c876b0ae1211642280c919d121160d58b76907f2d0c064c0c9094220ce24e842c903717bc40d880c9063129c2134645881644ea321c20f234117b62188954886f21444a240c99ac620dc1b5836f085a03244bd897303ba25ac08a88ff11960bc4368832d095a225a064c42d07ae2d2432e8349106e0d7c064883312de217425c88b110aa16ac10a8f2b15d21efc79a854d0aa21f4432186450d8503265a48349106e12ec32380c91131065e218845a81932d24064864709760d2441b81dd108a17c40cb87d10f7e2d9a0cbc5ab107d03260cb86470692085487788371e561efc3db821509760f5c32e8a19091210dc06488310bda17c43e885ab115d17b679587c50fe61efc1af88ab0fa216ec7c385ed0ad2154436140c99e561f2c3df821506d60dbc06488ab0fa217a423881330e26036c45348ab8b56229a064cf2b0f7e17c43e885ab1e561f0c40088ab0192232a44cc9670e9a1a343f99053127d21761b5836f0bde17c447c4837916a217441b8d6312fe085426687c50fe6232c35c901d130d20de42e89871ac625fc60f883712a222d47c3858b0d6a085426687c51cf60da41b5836d147e036c1ef83dd01ea3f6c71090b71d4e42ca41bcd9b1ac625fc25c836b06de261c5a48c1f131a1efc6c2889912ea191c48e898d1ac625fc4c38837116a232c78a832b10ba0d7c37a4d9b869a22d24c6cd6312fe2d242654899931a128c44c498d9ac625fc250898d06de0db47bb891d0c7e0d244c38c1f169212e41b58f0b0f7e36163e885e92366000a6bfc0bf09aa33626bdc025003a35de26a8b249acb135471e4d6389aa000a0e0c4d50381346e3b486f70db134661d5845c89bb037426e4b258126070241ec205041a20f247ac36b06de17bc59248dd91ea155447f47a186da0dbc3e8901b0c7a1e82461c36d06de18fc31e88c31eee23721c5c36b06de17bc2f8838a9a2f259c3d2874d0aaa1f4a4b3c36b06de17bc2f8896699d30da41b684d519d1345626a8c9a99eb0cc478b484586d60dbc4224c9f832a3be25f0c36b06de04dc09a8be0964b17c45f048a786d60dbc4538115115d25961b5836f0bde17c459248f992ca045447c4c0b9e261f02488c21903b207dc0c147a78d5a40023d2c34d11651e864b78f7712291e3e35b85bc8e9b16ac45946cd81b622b22b8cf61119513761d98f5e89b7411c8d2443f805e0094015801d10c612a4436443b8c0218ba21ac9111eee2592219c63d0d5a19b2204c09d0ae209e21c6cfed1ffd0e2e45e811511b10e263a68cd881df180417240038382098c00140a1833a0c82001c00311a20704135836906d60dbc27f83a71ca6112c72f4013837e081c077400383820d7c1b4836b06da0dbc7118e271c5635cc0018439002633640508d0b00ca327a050c36909b9004e1b783691c56000c21b8be71ae6088c1b68e2706be0e2c71885130ad23454830400386d235cc111836f1c560db4713836b1c4623441af80131c62144c2b480a10712000c68a8c0b0e2e1e943c8843f070a0f121c4c3691ae6004c718835f06da389c1b78e2b1a2a302c67e40a18ad2144c0078005087639bc67e871b070e3aac1e2401397ce0da46b9836f1c560db4713836b1c4600bc00e80a107120e2c66c803f0026136c26f84e31cde1c6c3918e990f421bac21f800b072e102c1da80c707fa06ac4a28129170a1092009c3691ae62f9c1c58cd9007e0284111836f1c560db4713836b1c4623441af8013087638cc28b8e6f0e363aac3e6838707890e2e015801d03aa1024069438981420da46b9822306de38ac1b68e2706d6388c468835f07160e141c6843508660e241e287910e2e137628b8e3287130da41b68e2706be136c2b88d0b19e9004e11186cd07120e1400986c10f4e1c6c26e46cd84460f1468b87930f1e0e3439286cd09bb137421f40a186d20db40508e269a2f004c3c983c49a2b0da41b58e23038214dc2968d148143028404e8cf49a2b38bc12f8d9a9a17088c01f809d1f6133d667a8cd899fb088c289856920dd33d61468dac99db07545f34c7186d20db46388e3296ef00ac00e80d295a32b445bb4ce989e6326e6768c9b1c4e0f7466c4ce5881610aa66fc02b003a0ffc8474ca79afe112c6c14c9b87b2326a64fc2591b35326e1ef8ce498c315a41ec859283830da41b5836f09fe0704164836906d62344652825b04d214040178c9f075237746cd82cb05863712605c5c51c65) (ReplayFast.packedGroup 6 0x8dc8dc8f77058908de0e0836906d60dbc6f28ddb075231ea0e0c8e711960d7c10b84d10f8a1fcc35b81c10b7a16ac45241c1838223442a9854b067e00ac307836906d6096412a8e7318ae0b2411b41c18056070414588bd06be2344465821709a21f1473d87c30f6200ac1b781c10c16229446c88430db204f42fc8d18832f17e40cb435f800600ac0e0847911c10706012801d01260d7c0e0842a86bf000c20584d511960cfc41c821310ea21942d586b710522344015860f06be0da41b5836d10e210b4784918b15d23cd41eb832b0f8a153c2a986f51cf621a436c911d065e14d41d58e931c4108de11b840d05f10bce2d582f2895b1a3c316443f8d7618b221bc0dd098d10d636c8f7f100510363a9871c880f0eb46d9433f867e210a1c5c32b1e910cfe1b78151005e00941b4801d025a024c468808318910bce12182aa82bb180417440c980763062015c02b0716101c064883706be05741798909105a252c426833f099e22b437a894e85e712b41c5415d8056101c064836d06de05744848f7709610576015815d08f6000a0aec15d07160dac1b7814508e21a4434b83fd05e60cf433e42f38056032441b8915120e2464424880d115105760158025003a120c592402b8716101c0178025005600742068b8502ba129c436415d86d60dbc20681150716101c41b84a709561f0447b884d107a222425d834b026a0bcc366811f02b91036203883706de103421a894f09f624dc2aa84d51ca51036206838b093a10dc21185ed12b110361c5840d094e10de2038e6b0f811036203840d126e10d6253838a881b0e2c203840d070a129c4a2440d86de0dac6b2438b819220dc1b5836d06de10fc20689211eee25dc1c5896d0862262c27d89430aaa0e1471f438b881a0dbc1b680c912423ddc4bb8435113a06441c58983087e12fc41b836b022a2e144808877069604d41798205023e1c3c06e8860886b0e2c2068983080e12a44a9440d881a1d0427f84f3086910363a0874d106e1784353843f097e101c1b5836f0c7a19ac33784ff102a203c20687d10bde17c421b88370bc21d043a683fd23191d063a688370bc21a9c1c5843f097e101c064836b06da0dbc4a589150f4a259c7bb896f0cd61d0440787a1081a0ff4728474d8e9a1db46bd876d09fe2e1421a863d0f6510d621f80c9086a0e1449d443586da0dbc21a47b38eda20dc2f088150cde10fc27f840d0d4e12fc336880f0f661f4240ac4d518391ece5c28407106e00bc00e85ef128a12a409787b289ff0da41b5836f09aa13fa3b6c8370bc21a9c1c5843f097e03241b6836f122a1e944b38f7712de18f4336880f0f4216c4459474d906e0e2c21f84bf0cc2358c3b6474187fa39221c5c837102a2d9c3df86b1087e12fc46583470716230c45285b10fa10e2e1c588368c7718ec31c87ce887f20dc3a0843f0bc220544c1443f8e82032441b836d06de10fc48a87a512ce260c7bb86a712f624fc4b7874d0aaa12ec31e8eae887f10fc40ac837116e21844c58943101b155457447c1880e03241b6836f12123ddc4a3443f906e2d9c3e188010d621d04001883706d60dbc8d9847b0bd2045430c861b087e23723a0c741106e2034211895f09f6258c2aa85e10f8120363a08407106e254c2f0894f09f615543e0c4d51cbd1d062038937084624e2337c36d0e8110fe17888ca880f101c1b7836d019210fc48c8f7709e646e41b4894106e6135471544f3804a00745c28d76887f0f5c064836906da0dbc279866f1936135421f84b11eee220448a88a9106e1abc78587c51cf6082c0648849017e3e9221fcee5087d19be21f83d70192160c143800309aa19bc2588823122a37bc2d588a88cdf0dac1b6836f1eee2f7c48a81f91bde168c2d48421121913ce21f83d7019202dc015801d050a034c2558823122a212451f88a8887f0f5c41b836906da0dbc279843f0bc216342b88e391cba113466f8d5c887f0f5c064836d06de24847bb84af0f8212d20eec66f1d723c72064c83703ba032421f88cb102e259c353881722a623ec40a82f1240d15c66798e171c520f7466e443f819210fc0ee88370bc215c440c84d510192066353896510fe232c178920922a503266b1836b06de045421f81dd106e17841eb80c9096e11ec406cced18e11ffe26a8e328e831354727443f906e07741b5836f101a1d0424f8819128e178421f8115128a10c426a8e56887f20640ee880d0e8215c441b849f128e23dc2f886ff128a2e1425d86a70c7e0d2421f82f30c361ffc3e88c6f129d20fe1068130903320342548741901a20dc0ee86a70ae22594465832f0e82218c17a820f1cce186a3a0c57110f215c44438b85111a077441b85e10d4e1d0444b480d901a15c441b81dd1032224a406c80d106e077440c894a901b128c41b81dd101a206646588178c7e085c546480d83ba20dc31f896f09761db64bd85e10d4e345c49f46ff832e1ebc40641dd8ae2032441b836b06de227437f811512da1db44a984a91306077425189768edb03241b5836f0dfe04544b68571113a20dc1eb876d12ee07744c187c199d207543d9c4d517cd1bfe37f876d819215c444e8837093e260c35884b90eda23d41a488b709961efc40c87d08dff03244808571113a20dc3e0898312ee211425d876d11ea0d2445b88190fa21bfc25d876d11ea)) (q (ReplayFast.packedGroup 6 0x21ec19688be827704ec0de82451e2a23ca122c1bd046208bc0c58f110e1222841728231045a09146c486cd06260c444508273037a0f8425c834d04e20aac16d87450e8607b416c868c84e306f41f088a101b609c42c18f3510b109c611688a10d9a038c1158d5f03161974014822f053e365c28982710b2a1f843f48eab0e4a37cc5a08d9507de3642138c22b045e0a7c014801b1fad091636688a104e206f41f082a105461d343968f490ed208c41158d61114209141f084b903160d3411081ed026a04e41678db70ea6160c2cf8299198609a4133803f1b8231b4286906506f61c6c292882f0d811d4e118822b1ac2370c289822f053e02dc35c826718da3db41bd474d846208ac117818b1e22220c387884b125e1ad479f89230b3e0a7c05b87c68547228415082a309720d3418882db05ad0f8610b820b11050b6e35c86b5125d06f644881bd114224b442b897901b6405a0dec18b045608bc05b829f0b3e252405f885682770f8442b83e1125a22440de8949046208bc0c58f1112261b34450822d017e45f465f82a312f20b6c09d41bd846208b4104822f03163c44489818f0456167c14f80b710ae06f43b491a506aa1acc17680ef12f906f638681bc87c30f84396c231045e062c7888f150e1f240c0c788828a4b1ae47b680bf0a491c2678a890287c322841f080db0dab3c5442543e183160f842cf8f15110624bc49186b51e7e212a292c21711421b5444a43e1845608bc14f80b707c21494441911b1075149625c8231045a15b4450834d041606f4369870902661d8c1718f4905fa24a409b886a87c31c1c3b0852507c11b562d58c3e87c33d2444142d59142036c1a68231045a32fc66182d507c11b3636686d5125a2244450885712f23b2c3f2813a8dab1b34450822b045e1b544258883125e036c10386b51d961d143ec86f70fda03cc396901c8dab2284115822f042e366441d889501b616ac76587450fb21bdc3f680f30e5a4662366c231045e062c78888a11226211c48b84f39d961d1418bc6cb1e55062e450818b05da13cc499898910be16ac35b8213062d13ce46384f304262102279c8c70d5a062c176835d0d9a13cc42046cd85ca2282279c2db11c510462d582da862f0b6c1ae42e58b56238a16dc7670fe61da437b88a1045608bc8cc872d2239062e0c588c683b718dc31e863f2265062e47781db114208c4116822f0d5a104442088d711c6084c8d284bd0b561da43b087d905b6062c36a832105ca1b3445f42db9142210406d834d046208b418b870f03d9076e4778231045a15b446384f305b6076c356841106b61d8436ac7d9046208bc0c5832111420d3442088b911c622fc76585ab0c7e0c443e8880305a236da279c231045a23bc2088ba516fa2ed416588b885b723bc4638231045a15b420882db04123d843b487610fb20c5e450834d0462210445c88e301b616ac0f682ab05aa0b3c6db42db918e10443568231045a15b445088411172238c43d91a50b5613cc3b082db203622fa16dc7610fb21da41a680db0426200c16d81ec862b0c5436a831688231044279833310f51d2e118822d05fe03ba3a0c041170d1cb62c180b7053d1b5613986d48e1f04cc17146ff828a36aa366c5e920350b5e18982d505ae2f12341c0dd200119be4258847065a20ea00ec2130d6e0072326c6b704263dc47b044c784264682208c8c711de0cbc45f43b3845608bc14f832b098e21644ae892f112a037410980bf01e63db437786830d5a1e5c4c48411093a0ecc4b844c7845608bc14f832b098e1274326884f10be20ec42585a90b1a3daa326c64d1116226c441858d0cd7084c668464d817e081c32685a901ba1d645dc89328c9b25844f08926898f0cac263833d0cde193405f82070cd625844ab8ba7124d19be427885f10a63d6441d44c78cde213c429883b1096211c2638f7d1e9d19be32680bf040e19ac493890b0d6e46b2335c5a901ba1d64079892b1f7a1bba326c88b111e220c2d480dd0766084c7c18f4e8c5b0cbc8d2460b8bf21bfa2d6c231045e0cf478844f3846208bc19d80a0876b069c27942b5870a1e5c3d684130d1644aa0acc5c7075214dc28a803b06c2017411282cb17fa1cbc39687290efe1b843ba874b0f9e435c843808706ea43ac15a85ad076a03740ac815503263f2a2f6c69d0d2618aa194c283065117366258c730b9a328a2a9c03b102114061988a5289ff082c27dc209040e26fa279c231045e196419444c78412081c425436f8932193425b436b800607f407280e7030e03dc0c141c18d6e3e62015cc5f1b260ea46c84025804a32141d58e06804b0ea41d38c8e803b3dc48d04003803a232c35b80250006070401588e111a2210c452847901b6219c1b4c08320010c0663a823798f6112c6414129841e1c1487f4025804a232a017c3ab1bad00760178941003a070447f885b0f0e1c0c3e18d6312f63fe4465402f9196000c015887508f225ec012c1c121a5007601582ff0602009400e885b0126232c0e0802f21a625ea017c30110ea0dac1b78115038200bc1b4801d128208dc04191b918ea127c22681291e450db663b83a718fd0cfe1d483ad1bd10c064a0833f00560a2c180836b03820da41b6825f22e90db60e0836906de05d4492435f88f2473219fc02b1e3e0c041b5836f022a1404017836d1282) (ReplayFast.packedGroup 6 0x15ce2608572866f130419b480989822b523f4c4c114c1188e26086228fc7130490d47c78982469a3e0c4c122011eee260915e8b9f13042e747b3898245a23d2c4c118c91e862608d3c8f1f130488a476389823ada36fc4c122251b562608fb48d4b13047f9411189820442349c4c11d2915062608540839b13040e6462589821892292c4c10a49041e26081068cdb130435242038982080a320c64b0c5d179e260876d0741001600780050185170e35f847323f116b629b87cc8a6729241c28a4689e70f7c778445b8cd2204221bc0151f990eee7508b828773012c09743b385960412194c32906850d0645d8a44862f1a74349862e83b717e422d40239082076c011813b065623bc1a088c710f6238c18b88d308463c5446f41db83b62104471865d0765076e011842310820eec10983b903b50eee47186a907761b2c26988de877704ec19587691e9e231a1dcc215095224b21dac6a90b1a407218bc6b702760cac45080bf1edd08ae3728b86844317fc3174029a0ca00e438d87230e3a3a0c3708e9b216a0b24014404d809a47d479441db842a081c448418b8d6a16f2016c0db0e59008e09d832b11c6008c01685e71e2a238c0c5802d124e008c10a88a10b563d1487c81db1f723cd445084f307720eec1b280db04423cac3968a3f21e21efc01a805f0a0e14b43db85950d861f8432091e3085e12220edc02d11c6062c4938f450046228435a85ab062e1d143fb8ecb203a16f428381db07ba28fa016c02d1095076e81d8eab1d2d062e011813b06561b544718023114216ac10a802d1e6a249c45080db03161cb42d58fdf0f7e1f64155805d0eae085435a86cb0356162425c813b06560d34888836303b61f542e1818f0629062e49388a101b616ac10a8af103161d141558ecb0b0a162435a84b9076a1e7c37c80f501e60174415822a876b228406d85ab042a2bc40c5874505563b2c2c285890d6a12e47a290f906ca01941da822b147d0ed610a86b5086d08ae3ad813b065622841a68221006a13d45c3863f0dca1f548f18314831708543658f9e805b14cc011c8a111c616ac09d832b069a0884011884101b6062c016895b106a24b44c084bf0d6e470c80b8213234a43542c685850ed21d8437b879d0fb21b647a290f91d960aac36f803500ba027428f80c7045607b2016c84111c6008c09d832b076a00b444543b58316238c42084a9076722842d5813b065623bc46388d30b1a470a115d1e30dc9062e011813b03160d04445418b9082238c011813b06560ed4016c88321aa2212011c8411142036c47185ab02760cac115822d031619740118f410d6e470c80b91a50a96141c05f80bb0ed21d8437b87d90db23b2c155807b00ba485c297826d0fc21f9c3f18e830dc23a6c12682c90052435446a40298ab62e04044402382760a5414b818b035600b40118029003624b425383b310dd062e0c581ab068604ea28fc135026e147a0c5c1ab0cda1d8c2d6818a8ec704ec19e885e8cdb210432e81ab0317062c46a45c3924e240c2d6818a8a673e4409d43b5868204ea0c5c8a10b6212fc43d820711de04ec195834d0686231c18383b50d5a3d8446d87690ec21d8c31e8da50ebe1e743ec87d10ff619b42878f5b1ef63ecc29985c303151e1e25484268eff04fc0c0476d80ea44123a9c0bf0e651d3610c8f0703b11d2e07380308e7b07a40af472d842a3ad238cc1f300ce1e221c9d08b07251c3e5068a43148e28948a68a488dbf03d4079805f006a027404486df018d1c2610680830b333cc4829451f8a3e2ff229fc53f2389000e00185988d9b000c8c440f7800603da346c0030e311a1600191f08cdf000c90c465180061942125c0030495066600181988c97000c8ea462d80063952314c003232d1726001910a8b7f000c7cb41cd80060732292c0030c51140e001864a828f000c0a3413f800604fa208c0031cf100c6001803087df000c28143e18aaa40321bdc20f21b5077635681dc86971aa4474431384260d72175c6ad0c590b962d5878e85b70f6c7684245843a091216cc5d315a50b5601f87ba854714642e442a1842e2652139c6b9155109c61a59130848f08142df4245a2fe20220c5c2270e7904ee09d88df1082238c10a8244827704ec255818a848b22842d580db045608bc7958f350f8a160c73d8bad053d06f62ff90f2827721ec4208245037a062c09d824704e60b52123c231045a09c42b688a1048a06f410380db031608bc788834d0976064415085ab0d6e3d3c3b287690ec220040f6813305c60bac17685e90c021f44323891b121e091c48242a19142036c118822d054246941aa86b305da03bc4c242a1846208b42b68969097622841a6876903da04cc09b82e305fa21ca138c245037a062c09d82710b060a8415182d5893a25c2151cf8d11410a861388583114209140de8f8d11fa064425d81bd040e04ec0c584a722fa253405f82d484e304ec0c5822b045e129c1384273840e3d3c20888a0848b06f40c5813b046208bc788870f125e0914253917c848b081c0c588a1045608bc14f85830b3e248c11e80bf0d0a1abc16a89310e9623ca0dec231045e062c78888bf065a231a09dc1bd027608c4117818b1e2224b41f0892f114208ac122829f016e28fc3374271a2fa0a7a122c8a10b56160c79a41bd846208bc0c58f110276))))) (q (q (q (ReplayFast.packedGroup 6 0x106c20a841d1d0602d409581c7095622a443140b586a20b2402c80b50406240c24888da8547243449382670526160c12b82ff05463f1c2cf84ab11a62952151ce5f1b4632a47198d830a5e0174151802891a7297c50789a71486234c4f941cf839e071c10149039892240c85a8d08924f1354486456d8ada245c403412d802e04b2487cdad1b8a0c24487448f8a761fa2231cf05091e118c4934933952e2ae455e860b152524c628b8b8b1cdd24be1098920925b3f5426185d51fe124ae5268a2d142a27740808a8291a3077c213841d11a124a615185170a1a38da493c5cf1df524760a2846d0d222472491c9cf13c60cbc4e845d391622932191cdb5022e0c8c19085d3228124862d58f3a923b1a5c34e84c4922f245c08b4869898621a40c0491b9952360c7198e5f12330eb477849179b6a207248ac0bf01e1244e4f989a714c6297c7f38a0e84eb02fc13a490f9c4e36b42048cd8921b0ff4216490b9d622ff2484c57721ed241e7a38f2c920b297478a8a4291f723ec3a6419794d2065a481ce5b1c5a354c2258d3e9203327482d8e25075638da100c1f9040221da47fc1b9149a0bc451648fd815615ba281c5030cf9179e26082030bce039401846098c123d9247dc0cf019604fc77f40af815602ba47cc1b911ef289c1788a4291eb042c3e0436d8bfe44f20d4c3a310c6007c0d4433f873a0e7c27b90a6805f00bc19f836c81cf31f40738ddc917317f445c48f38832080a477c083042a3a748974079829a01e2474cae715f219a457a48e79486459c0dc48e3989a114465440e78752379a03cc0e700f10e6e1cd89a4910b221461a402f9bbe00bc63a43cd9fe236d41e648e18372293417a89dc91bf409c6ba48dd8f76034a46dc5cf0881236670e8e050896385240cc8191c09235e6ee8ef11ad523566e98ef11acd234e35b823c881b0bec2068e6e88cf119c42b48bb8a8e22ea468c8550585232e03a8420918f07d40ff8186918715ac75d48bf83e63ba245ec53d10c522ee89f839d221a150c17448b98bfe0e8a45bc5ab1e6922d642a82c491672a9456348b194760cbc543465b8cb60e8a32cc65905064812457d01914c5224e52289f5066629aa3fdc7fb1da9196e32d853e83a707dc44941cb83a6072c10148878062215608788868c671afc319485390a621541ee83df1a7522b61e9884f8af6213a2ecc5d9000522ae17a81b8915313b484148a7961e0f7c5e44043808e010a452c6891f35228620a90592241227635f914891373bcc5f242c7a1220b1a201c403084101160208044808700fc0218cb28d1f1a5c347862a913318d49029068912f07d40ec48958d2e1a642a441df89fa077a449c1f103b10dae0f9836a8203083c080424b8276092a434c1ff10d11016289921687c31abc1f0405180a210121e4c5b307910fce1f98bcc87db12341f684ef07a6009c27884469123008c01845418486150226dc20709b503fe11280fe89d30d94685442f89d210ba080c5ab0201223e11391e28fdf0cc43f742e7950e293419989fc828f0b9c8ab8146911b44e4730488b945211c45224889949a27741778a2c910f044c101488598ea0f7c6404883949a43ec51d45018a0228d2440c9f314860ccc531487f82220cda43dc6ab1816134a262c4c50cd90f3e05883ce90f311442278e028a83016c2a048778a7e218a43ac36519f902d60fb80b5028d20be2228be483430c9c0d0882f064501fe071807e86f704d41bd4045808a32b2303c6070a9114862908ade820f04fc0188107030521ce66783dd1c01118e231866c90e3285c5178a71229a29e2437d14f1395195e28a8519235e361a329c6530cae1a32436c64b0c5521ae0b4912290d3043c41746598cb239c2433c5cf1de5197e32f880690cb33ac30a8cee90c713041d147fd804e03a22f8c5f10ff919e633a867890c3218461d83ad19c1218666b8cdb075630e22bac5750ca60fba262c4c50c0e0fba42fc9a513220bbc4d0485d8906332c23e485ba2f630f242cca9d0106279a108c2111325183627b860c90af044477946798cf219b242acd411a99214e6598cb907b232d2428c53f07411826304860507dd213e2be866c909b3824897460d89fa1832425cc5b1b020eb46b944698daa130a03ac07508d1212605580e8908f375470c86151c39211610c81d89087004457383ad17ad101e62e8843080e319a421c3a7075231a22b7c16502e2080a012c025108637fa258c6150a1215ba21fc4ad0d2e10fa1b7c36f096112b635d867c83a31a5c25641c983a2072410148439c1e0eb464347a384321e8a420c64b0a4905e60bc8167040505ee329832482d305a40bd8202907b0664101483b821600c241cc991023e265a11cc13f047111c617881b888231044238483789ee09fa11ad043046920d6208846a863f02c4056876286370c6c18f829e905f1b5416141a3834620b60d08030905718bc2fd82c288d311a453f4819991a0ea470641c3809e05840b687bb1032034c0e186929053146c1f8482386a2050c101465581ca10aa1e4c3c90caa47fc210481980461eec02785bf01a5205633684c12211203e10e8145231d01ce039806f040511262428448825b009c096414988da3b4c0a4812c824f012c09340af815e080a3b6c30303091306260876c8a7f130429f480d89824762093c4c1024d) (q (ReplayFast.packedGroup 6 0x10546a783db1be508c61fb8230907f09ac4ac423196f608c40288cba846308c4627883f1a9e0f94544483f8462313c1318d0306fe3574794871b1d5620fa3dcc267101d12068338792846308c48198d5c8463356c0288cbb00f6015c68190650e363a647558d591592352411887b909024082569c3e507010726054802300920f34554813f03912b261578d4f107f0fdc85f40398a5e017401c823b0e363a0c126871d1d361c8c370850d075a2fe404390df20be1abc41f4ac784b634321f8c577091a44648ca8027088e0cdc278867707e12af671e8ca10756394a55cc3dd1a95123e28d91650ac2123c4544aa9a3023fac033806903912a761f28b7a8eff1dfc1904a97a296221a51dc29503aa41340088a97089628745e881d514752a5e34d834f0d2a2f6c14c867d059128ee34d869520ba0c1251ccc290cd2308a4b3cea52169221e0dc8a3305e2294a3bfc34f03de07e40ce8936854309443044231989e28ec6a44073843201cc44383030306052610c8023067629046d080cf027d02ae90581410432008c3bf8a4080e70c0c0928123110e06741a782190046075c039892d182e0c9436382c3029218c418b80ab016a1a9445e814104621082055c1d7125a049410c802301560a8435240ab917e02ac4b3492d833a24b41904073824a048c443819d069e0864011828b1cea208c03980b51092097c76b8ff0910f25fc0ce834f004628e44438219033a0cec7ec4a3988f210aa443c123024a261a118c23120d602cc443481b83463b9a323c55501b6474c5d5873e86930d2432384bb103510fe281843e865b29144fa832d14712a4e79487230dd61c6c755803f0ad202741e18f57018e12148644a8d82e2059446e4a7f87be4582534c517212d0fee1fd8a8894c3012c0ba9170947714341d5805f033121ae3b9833181363a043748ef51706031c1989216816302c44354a27995238cc1d68e5e94331ce43ae8338939f22b40138336825b04b46d049c7852235f2281c13b0d7615742af8502932b099414f498f8a2225ba44bc1fb112d2636148826c93170b2c5d449898c6a108c8654987816a15ba4c2c8bb0229260e01f90451e0126065c38fc1242d232e0fe88ca88cf119c101497f88f210b24bec61f098d25ee3e281e91e8525e610785ef05ea4262384c0db0b561c224bbc6a90b1a39324bac8bb22b125ce10680830d660bd48e89000856b037441082b50ddd01d61bf807492e315ac13c496f80823a12022c04300890e361c68f6092db466c172487d90fa41ec58e494f80222c3c5ad91b1172110462ff8410901b0bbc514466da05a253a078ce7d01e1026629e809885bf19b416f880c92d7023c39b48fd80b62f2c12e8bb0833300e48024031824a048c1178031033223f24b4cce5215d259e03380e88c0f117c30349658d163c324b1c4d517c92586297824c92bf16fc0c1495d94c6297c2c68a5492b7329c6b9495984d206124abc64f0d7a19f229fc53f0745255609d85270a0518a60b18628906f04ec77b88370a0523066de8c6d075236fa30ec5550c39195e4608eda8313195c0c44575827615d22c0c3e70b01254e89f828b08f518a602c862892a3293c78a8a828a1319942848e370a1e38d2284c5070a1238e2238c471145d0f3e24a83ce90e721cc66a494f9a8a09b230fc5550c3d0a8613d813e84230a84108494d8542253410689be929b0a8410889e692971c9475e4949945a3dd453b4211842a08424a3c9a521a626c24a2c0bf1389250e4c789c68a831504129493b92762932416c321214620b22a4c66d0a921942342c9290371073609181cc8053143401443cda0921a121e3ceb30799033606683c690771324084436d8d7e0db2371c3e90dc51a1e118883a862b1a1c18a42d786920b5a1c9c36307250136289804c8cdf04ec337437b85de0dea4a0c6031e090b0604d8235807e08d2089c2c30582044c77341cd8486016c0e6492f925e06e249fca6b148a0cbc51c493b842a269249cc21522a115d62ba8326926f014c3c7492f941a0bd44e5492993e20bd44e2491b949e0bd44ef490f80ea0fe47b18074904f081c05f8826920734cc70a844f1c39215610e88548c1728d45258a250c162922479d1bb195105263018148906b043441a431d85be0c7433648d380da442244ec89d13fd234610d81d88d0b008c8138684913b27ac4f889c5020227b243bce0b1c220ea4649486d8d5e054a2ddc6af0b751ff6409878f0ffa04ba231c5cf08c5212e35f886c8ae7135c2b98b5e8197032c06780308eff032c06782190b7e1dfa3a5ca3714860cb44f945019a8a201c82744c583f207cc0ec4305869e0b265688501171106a62d587d4821345dc35586b5159102d6072874a80eb0b24493826707fa02d41348303001a243421386bf09b222742ff8ca5083a01d41008be5039e04aa05ac0b5060a0b244938267050e0a4c14b829904d2243426b821d07fa109c8b5800d1096329485289291cde105420d871b1d420424468890f06e6239448d4109843a04ec2cd85970ce612ac24e84c510ee14fc0d08ecf021206a2164c58305da0b222b6d0f511e50b265078a5f134e24bc521420185b2080443b84910f8d0a8e0e78180816b249c1a88267052e04ec14382930532243413482a304ae0bf42b68ca5109642944948e6f07fa109c26b84d90e36) (ReplayFast.packedGroup 6 0x3bbc2cf84a315a22e8a124cbc9168e2f2c5dd851b08a214f48178561167a42041fe897e846b08cc02d80110a3202141a7835106e6417c8738151017e22747728235115e2eca11ac351059908ce0088085121608cc34a869b0b06016c27983df1e521c7c77a867d0e421d5439186eb00ba14640238361044a0d141828119046a020c07682491f4e1b3c07c818d058d0c160fa81fb03b20c1457e43458dd60d8402d8225002e02540138fa70d9e06ac08e8305025e2cfa163c26f1e521c7c77a87210eaa0d3c1a8827f058e158c2078ebb0b2a183c35488fd0fde35e426d8a3484930d3c8348095013a09fc5e7856309fa103c6bc8bef0c1e23f211ac05b236a03140a881ab025508ce2c18233010a242c14f4159886e0262042c011010a1464023840504d209941358e6f0e3e3bd439186eb0e361d2475083c517e60464195890b0a960a0c23f815907be092411a8ae10e8241d415bc207090908d60088519008e39bc39184f307be1c7c77a86eb0e361d247418ea10b0608d45c8893901da1212124c3df0a32011c73787230dd62e3c3738741040e41d211ac05b00ba0d441658fe30492137c27085af1d760adc0078005046a020c7a089e482b32fcc008805b068a2cc456b8b0b161e0ecc0ac800d16422c6481781d7086d11fe5f9832b08fd12161ef828904ee2e0c3a092170d5233d4385872688ff231c0a880110a32152c02d847f07be12148da893515c112161ef8519008e39bc39186eb0a96230c5708ae515c61d041038484918713cc28c80471cde1c8c1ef86eb0232152c1d480ed0dce12145a38b91177640bc3a081ab10251b9e28c80471cde1c8c1ef86eb0e363a845c7804d170645543a044859186016a23fc0110a32016c1a88ad716162c3c8da82cb144a084c37343c58022242c202808508fe14640238e6f0e363aac3a48e8317e60a5c082c05b175e2bd45e483a9059600345fa8fe3020a137c2708c0f056e043422f8443001e4844242840b082a0f14601447f9de20a5c13582690a322fcc02d8351165a2ebc57a88a721ce075c16580bf14090216135840504ca2fcc5ac801112162c0423f832b0a96016c56e808501da09a45ad88c385961b9e1a88a09144a25b4517447f87be0a5c5b640858506016c1328add00ba01045ab8b7120ea1454373912505360ea4042800d16c2054422584d508fa117c5b24405880a099423f4405852e004413280a7121609ac84f81f503fe3fbc134832b0a962a44202828312d1101628c8f010e3e3bd439186eb0e363a841b08741139e230c13b8b83080a16ac35489930b7a11443fb870d040a33d24e7c9cf00b52a4628c805b114e0f7c57a8b4f00ba0dcc84249938a323c0438f8ef50e461bac38d8ea106c2016c3a08993139f2bd45a7805d023a484a4c9c8c304ee2e0c20285ab0c7e1aa42de8ec31da925a6008894f967211445cf494d985a11445a749398022229c4a7490b816e28ec13280a69197123431a487990f234e216cc2d917c920ee41d84d2917712341f39195139d06ce334850f0ad6485c3f08ea10e92171c0d945ad86c616b2155c5ab0555002e850800b0499206e1eb881b1196242c73b88ba9217206c22782af1c7e0fb61f6902891970abc72348bb855e351a40dc81b07ba22ec1eb907319d522ee40d83d911761b7471748bb87ae3e2a40dc3d720e6392a3d7c263030911a65f984688ef304ec40d47778a2231820e1ca3b03851c762cf8a548daf075c7e245f58d3a232a022c37100890f2e07283ca89932534108c4c90421161e0378848890f3cac3df87d91d9628fc3e287f30d6a407436b8b831d02161c2d585bd0a0e200c112852f0e6a1ca406d872d216a0d3425c86cb0faa17d43cb8fb91dbe1edc243836709d50c4610b893885af0c4416b456d87ce15b20d0c34f0341185e48590d6876f12243d78ff482671efc3ec87cb069a1c4c1558133076d181e45d8fd28a870c0c3184205840a081c104899288d739b41f7825105850e86236846b0a860e820c5c0f5104a062a2dbc5b70d6e1ab456045b795421aa455144b3890242ba118caa1157e0bc45484111a07e123427e82b1088e443c08840759ab208c46a180751aba12cc1ef8778896712cc68186170462350c03a8d5d0e3a313c0988d5b09660994681413180ba00ec28890e3075a14bc3b78663224a032429a8e830b6e083409890b48967181c6a7877900ea35742b482311a86144404e8f011eae260c38d865d0356135475584b3090a4772303c71d189e08c46a186070752352420a83e7084d181e1188d4300ea357428891030eee1c9430383eb1e0232ea303c2311a86440c3b78e990e3a313c3038d5b084e102c20a8d4921ae2b1a38ec71d0ef31b7465d471d89aa1c746a783e708591c7603a8d5d04c6340c1188d43008e09ac6ad848112d1185e12a8d0c80eb0a4c03a8299197501d603a8c4f1a060ff41188d430a32011c30b82871a2639bc38d8e991d5608c46a1842704b6102c5648d0d1a920ea486b461780ea313c68183fd0462350c5a98d5b075a3bc421683db12c60fc46a74607846224646a1407584d6356c1188d431a06146403a8299050e34b465d8d131e021c6c38e8e991d563a6c12c8d0d1ab2181c6a483a720fe45e486b8ef1134e185c3bc460784d608c44698ac92242387c215860712c52b261188d430816))) (q (q (ReplayFast.packedGroup 6 0x1a6e002884e8d2b001443f4107800a041a33cc0050cf11a4e00288628adf00142b74169800a05a2312c00510a1188e00287a28bb3001442045cf800a2052093c005024d130600284c0866f001419b45c9800a1fa22e2c0050c4516be00287e28af300143e34557800a1f02294c0050f75149600285ce8a1700143d944e1800a1e9226fc0050f1d136e00287628963001436f4485800a1b5223fc0050d251196002862488b700142924203800a080a046c513011910de1068f928227044c788440580963a1a1e2c25905150ece0028123024a071c4c3438d8e2215544b24351840e08244dd434f901a29121a2c005015e041a19fc005043220f215dc11f13a9051e00c82bb028d0c1617f897485f7105419f42c7a2ba283212ec58f216d092612e824900ae34ba124c249188e098c12ec2c719f1092617d82491a6e0c1465883df058e097467c4305858e0a4467c42fb9a6a0b1c1328cf8858f34cc1248d3709aa1b74215842d1962102c1f38f291a620ade872871a85130ea4232425d84c2095468e8c991a0d09264938d32846b023c0bf423393c60ccc4e2420593da28941998a3283ff08343828fe083f717248ce41d9867a255a0d4ce051c3613cc6b7411d869a06a2082c00510aa1dc2063c52f12cd029e04780910345003630a8074800b0034002808589aa016e1fb842c809b08144cc8942805305d408e40118a320104737872307be1c7c77a86eb0e363a8449a82b70e81002e0d58740800b0014014800b15e6098c00880a714762ca2008c005010a00a40058af304c642245b58011016e010402d8b410e361c8c38f8ea10dd63bd4026891f18460a0c5cd8935056e2e1a02dc011001600142288c288017002c133805b0052004456d845115f1016e00580850dae0032005c0c7001607ec063800b16b600a45728011009a2f242798f29074e1c6c0068bbb1d5601b45e38b3d089a2efc22f830b1c3e199c5de404d852e0212005c085052e031c00580c703b20414008800d02ea2cd40ec80c7020a0044020800500b614bc04281ff001a05d4141823302a2142c1b0869f04763bc438d87230e421c7c2aa8ea11d561bac3aa8ef5129a01345bc9031129e258c89492171dc646cc20584150bbe37cc603404d80b609745c7804d013625c45c3838d05f508ce020805b0a5e142c1a88663001a0e9c0ba82330aae183c30a823116e208ec38f8ef5046a2e743bb83e7172908d61448b4f17ea113460784d508be11ea119c7df0fb61c9477a8b4116da0a245ab400b80b614bc0088579159a029c023823b14761c6c5988b0b1d060b2c005411da1022f1a063c28f010900a6042828f002200ec002805b06a242240148579159a029c51d8b2916622c2c1d684b120be3ebc5c08b0e805300440029089010a031c03d810500b60eb4297805d06a20a5c0148b6d07be14d45c080c88053016c1d6852f00ba00a2063c0b700b6017401d836116d608cc0768283052e3c045cd891f18461c6c391871f01363a8490986eb1dea031c08e8484846702dc14182971736247c49a4085810a249c00641fb814e28ec58741d9800a0d448188a30820b00145ee4085800a004402d80850af207641318acd014e011c08241d9810a15e4002801100b607641488b2916162cc456b83ad096241420ecc5790022016c56680a72126041651d8b2916162cb4598829f0a5e171c1378875160d02160028011069e02dc0429069050221f408281d918462db448c8af483b3004405b887d0082076400880b710fa2d0477887230e3e210c3758ef503f630041d68aec83f7016c04e856915d648746bc8a39007223a20eccb6b16c62d745b88add075a15a422d4105802202141408005020a099c00880b7069e41a443e800503b22fc45b58c2917ae07d63348f5683b3001481880b70d2a1a6c33e81f503b206e45d9861517b507d60088041069e41a4006805b0a5e012c0ba823504662d745ed8bcf0bbe21d20ecc34f03ea07ec0ec82c8846b0d440029031046619a45188bca8467004405b834f20d221f402082331de220442b48b628467004405b834f20d221f41d3834f0126448c036827f16c2158c7ab41058d2a2534006826702ea135442e4085816e0a7c13180b7053e004402080050cca1a5434d867d06c2016c112808507be04145798ae115f223a4297856b08a220443618adb001a2a3c2e085c5200e2bba082c3df00820d3c0828b9b18522f5c334898103560b22082c3df0082016c8718c990ee609845d983311721021605b829f0cca1a5434d867d00b60d3c6118c2d15ea2f645ce83ad01360b240d5889712de2fcc5d784b104c2229a002c265001a13540428005020a2d74008842d121a10ac1f38b6d08162d8c2888e930cd22dc2082c00504ca2b32002c0851216016c1a78351000a2c442bc8b0b04d22c3c1659079144a288c1978ee5146500161358269020a152c008800503ff0f5c839800c800b0d445a087230dd61c6c3a48ae515f2016c2258aef16f22b8c1658a0921d6289451791d300090416134801106a208d40068ef1075208cc2a58249020a1e6c26a919f1255041600883a9010a0d441a78b410e421d5438d8eab0e923a0c03d813b03fe1a6c0fa869f02fe3f540828305182625fc16385d8860b016c294853d13163f8a163c34f06a23f540a8805b0c1e11dc4bf825d05f6) (ReplayFast.packedGroup 6 0xfdc81491d71d462a2428284f1184a006457b8c111de6419422f871b05722fda0b8c28d183600e4146829d17ee0b54608845f08a22d4477d8eef09f2408c24881710d250b562258038853b0a3416a8c25053a0ea418c429d851a00e428a82db0896301414e8c10863309ac57b429d897612e414e42d58072145414684bb09720e9c16d844b180a304414ec4d5091a2aca146c29305320a344938b26851b00e41fe8f63051a0b5438d8287053a3aac2258927173230348fd83f117fd0a764938be2851b249c5b440a988e61afc1104039815230bc01c83ea84bf109414e84d70c4900e601c831916e500e601c8ba101520a1c617403986fe302412f8afb071e2fb41468c15089a00e45fd83fb12961e0201cc25f15f602a461783d10dc610545c6801f1dda00e4615428d815230bc14683f0871f0a340548f63185d0dfe14680a9185e0dfc7b18bec86ff097c57d80a9185e0f6c8f487931d561c943b790e3185609941438b731d7a2e82146c0a907fa30ba12fc28d04be2cca146c0a9053230ba12fc0a9185e097c1468c0906fe2fb41318b730a3201b425f84bb013a0f6c1df879318421c945e38b3b00e90a36259825f872e2fec0548c2f06fe2fb425f84bd051a0f5c20083e9166630248f483910f160e9c3bd8c2b04be450c5c6428da3ca2fec0548c2f06fe2fb41d3838f0efa1e341e58c09072247ec599828d17410fae14c8b32879702a4617837f17da308425d84bd0972242480984d507e2105c20c8ab1156624f460a8169079611342418075009610421c8c51905b50c660548293185d02a618c839118120abc5f680a916e60a4459983df082a0fac25f83e715590e461f580a916e61bec5f6851105b60e4237dc0a900ae2dca1f5c0a916e6099461580a916e60fac57d83ad0df50c660548b7317f60c6438c8c2b074e1bea38cc0a923d51bee02b8bec86330c6457d83eb81520e5e1318b72863302a45b9831907230a445994319897e12f402f83911d321dbc3be878d01522dcc01a90af181202c45698bec8163144485640a981620e5c5f680a916660f7c1f58bfb07520c641fd43eb81522ccc25f84b307d63022259c30b184102a61cb80a917d90fee25f84bd00be0ea41c843bd87b247b21cbc39700a22cca1cbc39718560fec54e8c08872f02c425f90650e363a6475590b7215e2fec1578c0881632bec1de8b33097e02c41cb8c2b203e2fb41f38c090df642ba1cbc3bd166600fc25f83e709663022058cafb23ca2bec1de8b33072e2fb41ef8f290e361c8c755877523d2440c60483a717f6308445080ad01610e5e1de8b33007e144c59b8c2b0e3230241578bfb072e09645c643978a5a12fc25e80651cde3b041cb4719877a2ccc1fdc4bf07d742bc8fb8792877b02a41fd8bec81530ef460480a907d63bac0888075089a30521dec4bf097615a41ec83bd0df72d143c944898f2e1edc209868909111b7e04184371f12056a32dc6a50dbd180e63a8ef118a111be2bc8705083f107c213406789aa019a1e3c261053d07f6149826c83f7131c72090f880e3084c37d406780e2099c03884a903f6019c21341fb80e207f4072821903f6127c301857917c907f60118015003e05040e7823881cb008c0928161067d019e10c802303fa019c072895e8547008c048808f067d07ee03884a9151102ae011841d00da0cfa038c49f01560514038846e815707ec0c2830303f602ac10c849f0f0e12ac2548fc71cae14145f241fb815612ac25482190046048c09281d503ae39dc38c81fb02c60a8c05a83031f8e29547198cef1c3a0f6c45783c71c9d07ee25584a9043206ac01188bf1cea18b404a865b00e622bc2138e0519a607ec70d83df131d1c660e380ab0956086401187c10d261b5c73a84ed09ee212c32dcfc711f237e2055c4ab0952086401180ab03aa071c73b865b0d261b5c27684f71152212c51382fb1936239232dc4a9015639dc2558023194a1c6445f84270cb622a40fd8c128cb712a40558e77194a075c40c871900460864092862d1cea075424f865b193626244ca465b895612a449f827b125902ae10c849f0f0e12a40558ecf0f8e256465240aba416050426b849f095602ac32d47c786f22dec28284ed0d262af238cc123024a008c10c81630e320a8a3e0c2190046058c0918125038e073c05a84c189820e7a3c3ceef1ece15e2237c46f162a25049064071828a008c10c920b0546048c09281c700e202d42f383a109f23c120fdc1df03f618c441484208e3302d43c34603893e008c10c81450f12203c09181250b5e1c6405a83a11e0a13e43018f4c82bf020c10687c30f8a1c0c73d815f03d210da3ddc5131ea639ba3d9c5130f651d664d38a4314be1d6452b47b38a1e35b23d2c25919fe024a002c00511750446002811082f300140bc43f1800a0fc20e4c00503911e8e0028aa8891f0014247431f800a0c7a3c7c0051519119e00284668163001405840af800a02ba16fc00505bd14fe002853e806300140184763800a24da151c00505450c76002831c8a9300142a44755800a2372100c005040115ce002857288c7001423141cf800a073a3a4c00512391c8600287fc8adb00142b6470b800a23d2382c00511b5179e00285e68cb7001432d46e7800a219a36fc00511691b5e00288bc8dab001445641cb800a072a34fc00510ad)) (q (ReplayFast.packedGroup 6 0x3a0c15790bb1bce42dc1ac8fb701361e643d883b681c703e41b285070a5e01741128bc104e213ac38b87cf0dd21e3477a87750e52164c87189610b6a37742488cc9006a027407190af20721b3c17b91dd01ba104c103819102720dfc3cf427181f2141c21e85b50b261f9c3ba90e304e103e61ee80f9199110f65e080ff04e33774121854b00f6015c13640ff8a5e0eb429a843d0aa503e61ec84911bb9038e283822507562f0401a809d07ba03fc25980e30b6209c407c87d70fc242cc21e859481f3170402f83631d323aac360842f2042477407c8df108ae112221ec5eb0c72176c3538309223d09c61ee809d006a141c112852d00be0eac1b185ad09d63f0c3e78f9d0d861b6c372878d0e521a9c83891db207247744b0820d031a18f413843b780be3a64741842f2042076c4b040ff813a0f7401a82250a5a017c1b185072176309c07f872f0e563a0c39486e10dd61e4477a87d70f9e41c481c91dd0b2a42cc21e818d0c7a0eda248c0071d1512361fb83ed1f5511ce83283811ad506660cc85170f6637f2222c2151516297c50b89df1f3e036c73e8436879b10441e6839b058e0b9c5749162879b3c541e684fb13f910464d28a4f141a2ba452643cd9e2a28544b68a82874f27c44f589ff0693084c4b6430b94ce29144b68a10856f107415b41f58d5e0d220c5c9df0b1a278a08ec21503150446289898280eb01d468f8111206634aa088c0751a3e044402b8cf68223044403a8d1f088a34a403a8d1f07ee2a2462290650e363aac85f8d2307da1414692411180ea475c68f407580ea34ac4938d2680eb01d465786dd1a4d01d6288804107be04746948111188a098c12c8cf703ea3414111852f079a01d2088c11d1a5204441d684f3051e33da0fac11d1a52311469181711a420e9c1ef8490823b09ac622837103ea0ea4690811d1a4d07d62798410822304440fa848c822307d4622811119ee0f7c0208d2908e60e9c6908d2702e2348c04e856909020f04205912883eb07d46918473075234841858d2688e70f7c088849083eb0f7c0888d1d0ad233dc0fa8074822301041328d2902220eb423944b39d3e42da248cef119ed12361358c4488e7098c622441184ca33da150c02309da13dc150411d8a7a249422f84d5023a1042088c293051e0a441408d2b1a3a32bc687851102220f7c43541118a220dd41eb81110a0a34941f68d2307ba11160288cae82230f5c68f892507be0f6465781111a4510961b98d7e87d3010401d804718650f3e1e783e913911046817845f00421b9c313847a8803346c1ad42b5826e083404182b487f7194c76b43f19efe20821f5c445227e1b1a1f4c11f13a50f3e08f89f2879b15a41b28e6f0f7644dc38d43cb8d3e2f92078c0f1099d0bee3598070843f1a5c2ff853e829b0bec04c8415002a00840a68425079e13642f3412789b6087c09340d3809e034c46f40cf819e01621dfc21d10450ef62b7816900b1047620d839c807300e408e4133807204ca16bc03905ad0e8e01c8bc4874300e43e94271807209c21cbc03920350e4601c871483db00e40f6438f80721b4a1bfc0390e250da601c881e863300e43ea430980721f42034c0691fb90b6e092833e85ab050c19f42b9816a019c21542b787420e7a14ec8af01422202055c02316fe012409f852300ce02ac212428d87fe0a3212fc2ef06d107ae31181250169079e4098067210105c61f3841500da097a01cc4bf007205c40f381eb053a2bfc1fb805723ae2a245818b2b15b2419438d8e99216e2c6c7518379002a13b41d1844f1646117c593429d83ce0fdc73b81e683d701440f340d381a6058c0b7852883cf07ac0f38be2851b013c0ea878f11bd079e36e81e683d7079c36e81e703d600e42258a1d181907ae01c8451169507263d183cd0392019c20c842483cf07ac0b88039162e079c2288afe83cf05c41468b2f03ce2c0c16a8b23164e135415b8b1f0ad20f641de87931d561c943f0829c856f123486682b683cf05c401c81e708962c8a0f3c171051a2cbc0f082b7163e0ef476281e6856f05c458984bb097212344658531159646545848323161a149418484d71531079e0b8828d165e15a41ec83bd0f163aac3bd87e103cd07ae0b8828d00720f5c1ff83e7165e2c5c58f8569077a1e4c3c58eab0e4a1dec3f0845115fe079e0b8828d165e00e42258b23164e043426a829d1606445c589866903d6117c58d825503ce2c1214ec171051a2cbc01c8d791626075c5308a6915b10786086911682e307840b88039053a0ae425f8be300ae0fdc73b83ed16d22d2c5ff82b70f790ae628784bf08a22d2c08682b907ce2ffc8578e930f2619a43928bd51682445c5b442b988a22d2c08683df00820dc428784bf0572135c16d8e9317fe12348ca833685b712fc32e866917aa075c88b84b516d2480479482b717fd0ae628784bf097612e455d920117fe42bc3c986ed1d2640e432e8b42853b0a745f1844b18190a761fb8505181907ae25d84bd09722adc56284a11585079e25f84bd228507860f084d5085a12e40f384a1150d079e25d84b914f9078626a803902e241cc14e84bb097207842518a7c83c3135433481e703c207ac25c8a5d13ba26c44fe82470106047c380429d853a11dc8a5429d89aa12f425c8a7682e30a340b88be918360a3402b8b6f097e) (ReplayFast.packedGroup 6 0x71c192860a81db0064176842d0d7e20ac2a580f901fe03b45088a67024a16ac4fa88931e8103fe1a3842d0abe157407c82ed0096015407f8125093e1e6c166885f0d6e0dcc804818b13c6272c4ed89cd169a407431e85ab05a20c243f640ff8096015411f801b002a04ac39b8f370cda12d4328865906520b2440c891281f3183c176804b00aa013c11f8033003603e427b84ef09fa165c318854b1dca109c216812b0b6608740a88737117e116c23390ab03120cac07f81390616044409041398412084c4cb412193fe26cc05f838882233d3c4b68769133a1d4c1d340ff881a256a07cc6bb0c5e192c2af863081db0d3c4ea40eb824a0d0a062cd45194901a678a89b115060d2450a403d80d200f40da80c481c7058c0b78202818b0fa48528c55006a32f2034c267239200a401e404582c201a201ecc31008a438401e40438db2284a01ec043197a00f467d40ab842602aa058c15f1fed02ae35692030865024e759857f0ad9022642386310371021e04781068093061409d8911009208e2036c06b001e19ec09d86770b2e166c4938641146101ae035806d001e3b941fe85830682239c8c3808700f606e448d89290aaa16e44128914810f01ac007806d11ce0ff48c3848f052624bc13680db048606e439f891a80db19dc33987a1124e0c5a035c59b028619ec09d85970c1209644868927043a061a023c483000d00ee18884ff140d003e493800680171a4434b869d1fe2155a003c00707fe002a003c00b010e001c1418dd5050e33241eb8df500d635ac6fb8513045e00fc01d8c7d04761c8c375804700da02240498151001e01d40b68161015e0d1407b82b681130f5c0358d6b007631f40258075036e04441f38dec808f0f5c03583f70189003e0db921d001e0482003c03b18fa001c1358df4800f36a40448047199200ec63e80071bee02ac1eb8adf1af902ae2b5806b1d7635aa044ccc91b52002c0238df70ad60f5c0358d6b0a1a00fc01d823b23461c6c391871f1d421bac5c3820707ee0cc43dd8b8304ee377446b863f01b60d842a780f51dc61bc42ef87fa80d700ec1318c7c808f0ff4005c03b18fa001c0448adf1bba109c00580e31bee021c8ba841500d637b2005c089007631f4213826b000e00ec63e8adf1bba011c2058df522ea10546f680ab1bee0a641438297199236a46ea8df310161e4c18386ed00160cb2055c03b18fa098c6b5856909020f04857809501563322044c0891bba03ac01d8c7d084e02c428c8ebe8163102c02383750ede3a6475580b11bda37cc6d48287050a37dc85f8cc8816300ec63e840b082a379c86b8f02808f010402380b081d700ec63e800701d62b7c6ee40eb885a001c1b880e31bee0a6466483db1bda109c26c84d716aa105c20c849d0d2a473a071c371007631f42c183d91afa07246f640c5a2ea235a058ccc9052235aa044c03b18fa001c56f40879d9200ee043803b1bea3a3401d8df5010e09946b58ddd0a320a646fb8023212e022438d83a91d56379c29e83ff084e05342058ded07b237cc1428da8811300ec6fa808704ca0a646fb8ddd11ae021c1ec8ded07e601d42288df8810f00ec6fa80b104b636340438d6b206637745a0871b0e463a8474c86eb0eea02246f383a921ae19148814089a066377414b8dd502760a1c6d48cc9000e02243a080e3035637b41fe8409060e0cb2058c03b1bea475c6fb8d7d1bba0d840438d6b0446332401a803b1bea001c79488d70e361c8c38f83a91d563bd412d8de71b1a017405880eb01c637b42b4809d0eee2bac85783c30d9e16a474781950189038e29e8561082a10ac0549210818b10e424487ec8163021c6b58cc91bee3ca439186eb0a2600d401d8df5236a0bdc0a88ded153a37746be8289018a047c6f381ab02b201d2044c53d1bba33241eb83db029a37b2043c03b04ca37d201dc0891bee021c6c6800700760eac1d681391bce37746f685471d16102c66490af006a1204058403b81c603b401d80571bb900ee0448df70a0e00ec871877305220a041478cc91b520cc46ea40ed81c6022407c89c681c702246fb80871b1a35ac83287230eea03b407c8ddd0f921fd407140f9811237dc0038e8b19920f742468dec81db01ec043800711ae3a2c1fb8cc906fa270c0c280eb1536288455789e905561f9432140e39bce0f446f640b184aa35aa044c089010e3b72044d0331bba0eb46b580871b1a419446b871b07ae3a640358ded07a209746f340878a9601ec121826d010e02c41498df6810f090c2a5807b010e07f46fb40878486152c03d8087131a3322043c08701d603b40444087806a37b409c805d01f2021c09e86da816315a40714089806a141c02e8bc11bda04e407f813d0db61c6c3b787d7011241940588d6b1bba0abc6f3851f0502426c6d485b506c600d4283852f00ba089404d856b1f8613ac1c98e811f96064c5c1413d9bda04e42978e991d0642ec09e8ddd055e379c1b190b71dc60d6209ec36109e63b8c6b582811b5103fe01a80b70b062f04271813d1bba35f433185b501fd04f66f6850700ba0abc6f3813d0b6a437c2ac87d70b62415209ecded055e379c1f28bc1027a1c6c239413d89ce138c01a805d1d323a0c85b902112c242ec1ac813d111e3f2a09cc3ab075a379c1578ddc81f300d46f6805d010e29fc36d8ddd1d32)))) (q (q (ReplayFast.packedGroup 6 0x5143c484611f8e01dc174826d03fa23e402b82911bfa320c6fd8d8f1bc633341ef8130818b0304072806708f646f447c80068183039477280cd00ce030403b826d00ae04fc23d91bd018a289a09fc0e504321e2408ac06700460ecc21540779a8a051403b40c181ca3b940668067018211ec8de88f3018b2a5c00340c18182434427784ed1cee049439880e5019a04fc1368219039a031427081c5033606747df40c58946195a060c0e5019a04fc1368ee500ce0864062802f120211ec54b824f0182045401881d7064504fe0668123024a019c011805704aa3294215816508f602d403c833e80ef048c092802300ee151c05a82da818b1e2406240e580ce008c04785bf0caa0392066c1d704ca019c0e38219085a034448680230246049421580b5040604fc06680b313de07ac36b856f09b63b9479381bf103206a466941bf8a96174c139841109961f143f981bf065e2a2c3938a1a837f28f43938a0a836b020c21b85e5075d024e1f38092834f050411a4147804e051a0cac2fd0541064e116846a83130f74549416782ce18a20bcc48510d105a609d882c82a70ed41a587ed016e1f647d0829e827b1634099c8a5187d048604187a703d207fa089cf61066626d412340ed8bd60c22074c9f502560aec03a40a5830a407c31840a3843e18aa02ac8ab13c5013e29180a3014a3fac0bc8169000d006e77280e9143626740158125047e0154025801b009e03b408980e913961ad489787cb0ed604cc19582ed02a60bbc1758a091416067413e813d04da0944090859d0481054e0748a0c827b096c34682bd01dd04ce7a48a0c81d308fc025802b024a03b40898ee505da04f407481331e2a269209ec9b705da04ce06d816e81d300ac092804f01da044c108860f07ae046407481e901b616ac1a686b5132244bc3e186cb217a37bc38186610cd2056c18c87a90a5614d2074c23f009600ac092804f01da16ac08986b50422183c0d583d705da046401980e902a6062409e899110be44bc3008133116e42f40f186690a9e213429a87a883130bb40b789a482a708fc02582ed00560494076811302a626e40b7cae91e56152c0b787be82a708fc02582ed0056049407681130d6a03a410881ab07ae00cc4d3813d865e2f4c79588b70f7e13d45004113805612a4089823f00960bb4015812501da04f40a986b701b603a40c4843714b9062625489dc82f7036c10986b7234a25b43b0854b02df1f64179826c82a712a450a413d805612a44d841138056044c25489be822700ac08984a9143d044e0158125022612a44f3411381b608fc025802b024a03b477282ed022603a435484a9154d044e10680db01ea12a442c40e98b561bbc37b87d90fee03a415540ed9dca26cc25484451505013e092804f01d503a6121826d0a9616f2027c125125e461c06d802b05da012c11f804f0a9609b412182ab0e8a1b2c2548f2b11c1013e0929187125e00ac2548ae911c100ae176804f047e03b4074854b04b600ac0928ee5230e28c4497913f01d6044c19d819d04fa0fd414f826f02a621b48e041138b560d3408981b90d5e294c51a8a490bc218fc2f783a08227084c4b688ab124503ae52788ab13bd02662d580db069603cc37b87f705ca16f43578aaa80570264074825b05da04ac0158f651e1e181486e402b81d2152c076811923060534015832b01d603fe2388a4e81d7036c1a489f1148a081c05f8f69037d00ae07688f901da05348c180db0132006415f80e904b6152c0258055009e08fc00b840f04fe3efc09e8583037214f4015832d22da16ac357882713da0bc44f8402b805621dc460861305960e9c514823d145d0266074825b01da012c04c833d025603ac82584c30cb212d2075c14301d61354176895281d70bb40c3821d096d0266074825b01da0bb40258055009e08fc00a80eb025603fc089828710e618d47598899013210640d383eb077a20640d4838882270a7c09e88a920960a8408940ff81d603a412d854b01da0bb402a804f047e03fc7b282a10d221a5c302866f073606e409e826f11020dcc1e687ff22960b1c4368a8a827b304c14f40ff8a96460c0a680ff04de0a7c60988a92096044a07fc0ff027a056610389f0829b28348c281b8827b036c07f89f1017e3e0452740ff86a6054c23840eb94aa27d407680e904b604ac1a88a110a960bb402580550036005420780eb01fe44fc3048f65205a146c43b90ab11c903fe522896d046103ae12d80eb0d2233fc44540eba096224c32784b10cdd03a621680eb01fe03a4772812a81d303a4076804b047e0bb4136824301d604f48c3892f01b61324470883b0f7e1f641558444827b0bb40258055047e005447384d50cbe04463368ca481d303b40258055047e005c176826d01d604440958251002a067413e81210a4e0a1c1908db511ce0b8425781cf01d2135420e8ca48243006c00c801507de11ac0bd4111885a03ac79280ff85da012c0a1821d09aa061a07cc35b1e9e22ca075c42d05da012c11f826d002a094c2a284f7209e1a840768055009e005c07f80eb1f7e172407c40eb8cf203ac51840ffa09e03e435e864f0a8103e60dc88872296240447b40ed885a1354176863105da10b435f843b085a1afc213855f01f20bb400d8019002a20ac0768317182e18bc11086410dce087c1e484b503ae) (q (ReplayFast.packedGroup 6 0x59a0f4c0230a91078e011874883bb008c2ec41d780460daa001c0230005075601186cc839f008c34641cd8046192a0e4c0230c59071e34d83d508461b5209dd0ab05d1014e0298c85010a3232029c053038e09846294053827607340e38c5300a639fc645844b192503d602980f48277071c62981c90492014c09d807f1926112c5678c8a804b40ac01241cd849207262288c92838f32345a0871b1d56249c64884d50dba10ac2168c3708160f9c8578c88833f04ac0cf40d383aa034a043c091043a021a07cc1b919560e3430f80f9149902d635e80b4838b02fc47541bf81b60da41d18747059e200a0d7c583047a1c72052c0bf0d09028649f80a11125016e181805b0c62016c28e90d10149016e23c805a835321e412441a791c6325a0cfc3cf049105b6095815b00e905968368ca482c30a7444088af094a1a9208fc9d5023e27d20a6c9dd0da22742084c6012005039604180e480bf15a429683630a0e1f3402f83631d561b042178c9f23b9041e04d816509e903de1eb9073000d02be0578fdc8097105c213402782ea05cc135863104b205840b6804b000201ec01384a71d0e137c17180d5000e03fc8c1872d11fd02be0b6804b02e605d4011831f0832041a013c42d1cee02bc14a833d033e05d40b9826b0c620964131816102da012c000807b0046009c24e8e8709be1c84777841905c6326c52a91cf029a042449940af833e09ac131808f015e39dc29380f6815f0ffc025808f033e42ac3d2817502e609ac318826302c205b4000807b00460a7c05783450d0e07e40dc8ef7108e001c3a58109029903de0b0816d009605cc000817500461d5414f80af068a1a1c07b81f911320dbc35e8836833f05d40b9826b0c62023c025800100f6160c14b859f050e1de40dc884722da1d2c1968555033716e43f88783228902561b98e2f0c2a02520c5c18b13a906664f889c505de27b20bdc1ed0e8a0aaa0adc9dd023e27f20acc5ab0d5e16f2097c42309690496103827506a9009e23a8145012204940978026820711f400340e5842a44bc4bd884c819f0c7423440c780020cfc151823f019d02f622f80e4813f000410c81a70e9a024412540718d6e01c417780bd0ece469409b8213068e036c1c8830d013d02f606d86b71cf61d0c3f984370db20aac80e82e50b16031a04fc07102b202f43d686f3013d02f603886b70e061ec404f8e7b0dee1d9c3fb815b2349027e1a3821301b604dc0ac838f013e1f641558797044e0bbc21b911d0db202f403e817b1fc61cbc3958e8104f23b342728f450d9e185c081845882f717dc29b845c82cb163450c897082b70d1c10980db026e01c40ac838f013e1f6415582ef0d6e40741da82e512e21ce439a875d0e520ce485a81af02b5056635b86ef0ec21fb488e91a5203a0ed405f8a19170501c606d86b70b56084c2638f3b1fd201c480081c10eca1d842c580830e9e1f64155852f018e156c16e87d705ae0eea09fc21d08ea402a097c81309be04bc08682b6826340f439b86928093000410c8da10091049600083b8824707b43ad41138322044a08ec191017e403c80887070cfe1edc245411581b6081c7b083330ed205ec37b8fc88133081c05f8098821303fc8c185ab0aaa036c323811d0b3201dc0ac40f59d0e000486340f1864e22542ba40e5873a0e7c27c91ee819b14ec60940c995121092062c0b700f603c2060c24508c502d6007867c815b1cdc45f83be812f200c7ca82a8812b38cc0288a891ec62dec1bc888d224e23ca03fc00111f501de0338a4c804f009c41a40018046048c092800102c60ae40e74001819a000408a854280df293c1978a3c806313844b582528003019c0608131000201dc0dc803114ba090c033806f134a24ec506914b1f3e036c338887b0f7e0cac31b86890c7a18fc3ec8a4b146a0ab40cf8a5080df434c10b82430246049401182f100fe07e405a806f109202548a588170ce221ec4d1832b14e5025610b914b102e3e7c338887b0f7e0cac31b86890fb23fc44018a0a80ff0594092821900460cfc352824f03ba288a018c0671dca06e48bb807702ca04c41218123024a008c5438a53006202d4869833f049e221a03bc0e504321e240624001826201fc0008077018203942c18151229637ac641805f04aa06646b6407f81823b9454f80c11dca019c55a90d3000304c41218ee5024604940338023012e093c16a80b500022a1c084803194ea26dc09f8a1a8003008c0988097049e16fc09282d5015a048c05a80e51cea00c40e6824300ee03047728067000201fc084914b0046093c2df812505aa02b40e68583012a0f5c73b8570812b008c12785bf012a033408c81ab019203d209fc9071fed03d622a87ab0f86132a064c5830cca25ba03fc0c100ce2972000c06714ba033408c806702a2042407a914b0192338c6788c411982085c4de83630a5a141c00082271382267c14d86110c7601fa07ac119042a03268a58ce319e2310467387a900be141c1ec80c8812f160c0608ee5019a0464033918311fe0854084888722963e7c3d487c50cca39ec0a680db1786460c03388ff07be08540d5815112de002404b80c901e904c60668ee501ca030403b826d03fa0a440628151227e3f1c02b88f91bd637f466685091bc6320c02f83df019101de06080e51dca033408c8219018a) (ReplayFast.packedGroup 6 0x2694042c72d01b62832024c049149a02140008219127605fc0a284d3015a1efc03984a30b41021e50689f1149a26945298fdf0f8a1fcc73d87bf0eae1f6435a893b118a23242d580db005a3b2c8df82ab086e01ec0dc824313a20a2c1818a2502de0a3c37a8a350592063c16b8ffc810b269435886ab037200c4529403d8bae1eec4ad4031807a3b94042812b010e00c425083f704d21aec0de85ed0e0a2f9201ec42d010a021c018803d1dca009406384a715122dec75189d5052a43cc00a88b9128a216a063cee50256243c24e86bb12c6129c0fe84d908de27542ff8005193502161818031802613540348013802600c435d862f0bf618c418b82211dca04ac0788ee502562dec35d8be510661c12018c07b0d7618bc18b8ee500b6061445f88131172033c21080e707ce10b410e803080271aec042805b0c5e18c4772801304d6061445f8813117210b426c80e7006300ac26f40138d76021405a805b0c5e17ec300863104420f5c25384a108823b940188003004a0cac32e8be5192a175c08c8263024e256c0e780d50ac63d5c00980c6810b1aec31785fb0c620884772812b010a03c6250844107ee2f92042c12b01f100f67728083010e021401e863104d605440958b7b034d00f60128ee5010600f4042808705da0544195812b020a43f409282ba810b021c042808302a23b94067842301e205440ad812b020b099c62640f18d76305c18b87a1111205b201ec03d010a3b9425389fc807b021c0418025052a3b940a8812b004a0cf4001842d093a3b944fa86bb0cba03c407c86310d1e17b416f870504ce183c2e6810500ae141401e8c591262328a082c1651a2903e65bd826b034d03c621680250b8617fc5bd8d15009619e2058c151149243f409b8078810f13540344085804a0cac709802506563c5477289f080d300941958905004a01a433c85fd0cea1714010828320ae016c12081dd0b0210b2034cee500620094195895100d2152c8ce82ed05fe0c0c0a6894702be020c2688a4d06f628b2034c06908210096078890f2156140c879808501e2243c07c84a7060612b43278ee5010e42ac28190f31f8a099c176802522da220c35a894721a602c44e84025804a06a207cc42d01e2243c0f640f1804210fa075c4a706f102366ab8d01011a3442067c8310855033604084f4818f27b44fc89fb13fa065c26640b583de07dc0fc81830b5e1cda056c21900ce46aa053c20703890286067870a812b00040a440898006326a03cc20d0dbd01b6085882a80d703d43bf40498092019c5f5404984ce0124176806700023b3c422832b060606e465580f9154a187c1ab893a8093012413486dd00ce10b41eb83f7085605f40b581ab03960a0c130841d080e315c160886080931b741818067085a10ac1fb847b000213140be816b04ae01e4063403b869a0b44169817a806313fc188819f00750086010890c80170064015800a80431354001400b9de6258a001c90d0062152c4878297050e01ac60b83170212400c35f81a10bf617f40ea800314be290c50789a7115e0d22001c03100d6243c80185fb206602a4001902d0042079c44d40038062243c819826b01ce00c428d806b121e400c0e685770bfa09ac2fd81d500060a1c35f829702120c5c60b81a10016152c40c80a10592109c024842110be248c06a8373036901ae018848f0062146c066859f0ae500c614b890d050e0a4c005890f011240cc31881b900da00c403580ad04da413c652406d94be283c4d3829d0d5e06bc25589f280d70a1c005890f011240cc31881b900620244033808f02d20b242cf832d012a003a018c293121e18c400381b9121e24bc8c380eb0c8e1c244e8400b8526243c00586c700d60b0c15f85d1014e2434801825b0062077c143806d07ae0a5c0fb83f908da35140fc81ef04b21cdc652816114622352018c90d014e002c03582c309f2243c05a821d006101b627884f900d9029e48680a7001601ac16185d1121e400c10f40b5801601ac16185d5121e17448018a31094e243c0ef82970169029e005806b0586174427884fd09f20afc363890f03c62434801821d182604c413680a709e20a1c14b80f080db0a1c14b857480d70064398810b00161b1c5f2400b921a0ff4005821d04360a1c14b8f63122e0892005c90f00d601b4487890d00160b8412183fd044e18cc0ef8105121e0a5c14c81b901120844440889307360b1c05f80db0e7e27fa082c65b052e0a64262406d921e243408280ad00160ff41138633021e01b40ef410f852e0a1c867810b058a36d40878ca51e0a1402087c90f11ce001a082c2590017002c1fe822f03be243c486822703de07c40f982e90d2e09b408282c5050e0a5c193400b921e2434113826d121e0ff411781df227e1484005810f008a226a005c3fd0a42243448782e9121e0fac11682250ee20a1c14b800a845b019c116422f921e01aa116c4050305089e487810907fa123a112c12b17c9087e518800684232194664400d801a01d2104c34d01b60dfa0ffc4b511a212ba08eca5513e6296c521811d134d07f625382950956409c24e86bd226a0cdc26a8f8b204e310c5f241ed89aa42ac28190f2833f084c4cd40878e96067a011c023010d031e01180c683d7008c1fd40cb8046032a03fc02300fd029e01180a68347008c0d141678046))) (q (q (ReplayFast.packedGroup 6 0x2a2c519868114e9018623c91c8803f005400f808f0391014e107835d0eca1c0c39e9000809f0bd409b89791fea3994094404b843200040c1403f87ce105c8ca849d085100f6543858d1505002e0058184806732dc55c8d56805f08740194029814a461a007c00f04d60042007c02f002200f40078de11ad21b1411180530356013c662803f005201d40db81b11ba60a0c6d3809b00c236e407d8f290e361c8c38f8eab0dd63bd40258dd9198e0bdc8578efd00c613a40328b92809705c46eb83630d9e01940254061805e00f46b48011001e378402981ab009e33140308ddb005201d40db8dd30506369c2b581571dc20c1c40e4061805e004401e8d690d8a003c6f080530356013c662802900ea06dc0d681b11bbe03f4030406381361c6c3918ea11d561bac13b90af018616c41f8880280c30d9c6e982831b4e15ac6b4803f04462edc12c8f011b160acc38d852f0f9a484c2e5806100c6048a014c0290021013e1ff804e80a700bc0298cc50dba001a029c02f007a014a014c029000d014e6b4803f1bbe001c86c87230dd641cc1eb83e720723762025c2591b1500f61318010805f4384008c01118ea00bc8198c80805f004463a802f00ae3142017c01118ea00bc0288c34805f004463a90e9002231d4794871b1d5600f437e802f18f500f600883f718e900be1f690bf18f10046008800f1901004611b802f0a22160c1b88361021a012c61a8885190600440038c790ad201dc07a911718d6014c11485c7007a19a474986c308160e1c05e8c7680ef012c0088c7900ee001a025c04b005d00461b88011016615fc1f39119060101de61a8c5109aa062201ec3710b062214301825506e200f2017c371005d00f6132803c805f00bc03a404b851a001a01ec26d052209b41408010805f31d42288c828023320c6318583110a012c03a803d18a200bc008404b88a231d2008cc3518c631d4008826d08a2318c2c1888500ea00f618080f503c231ac0d980528023152c1328c5108a20042017cc3518ea13cc794871b1d56096c01783d10a8e199c63c4033828605fc011c00b0066008c0698e7702ee01e2011c00b02ee058c01e80231cee021c10e807702ca012c232407782ca103c03b403d8016243c10e8067007a0214045849d0562038c26f81d91501022e26b803d00ce002c1a18163010a0ec4195821d00ee15ec05086590239021e10e857d00ed021600581771cee00cc0698079921e326a01ece77001600cc0698163121e0874033803d121e21cc04983c680ef43d42b6920f040500f63a58957110100ce52a803300160bb44d48a67037225f402040338606002a015c6bf0116030439d400b89aa002c033802b0046109c79b8e7700ee04ba005c02b043a008c0c38141117e3cdc033849d1cee137c3b18eef0016044452a400b8d7a197401980170006109c8e7803d0ac60f4c2fa862f2096002a015c21d004622fc03384df005603da013c1c70c1a0f4a011c1750046136c0e18e77084e009c20c8088804f008c26d826300ce05d40b9826b084e10741dc810d1cee000c06a81c300f627d403c84b50cba18c42eb838912b63d5c4d48a6714aa06e42b282070b31008e0b9817503f2008c0d28067004e12d203cc4d709b6107c10e847f04c609ac21380af03ae126434b80210a4e09640f4407780ee01e426b821d117e061c39b84210bea1a6424c8efb09e218bc29c8ca514a901e610e849d0b6e135c08c806713ea0d4402084950926105c20c882309b605e4449835b0ed21c3478c80790652206203cc659152901de26b821d00ee142c24b84c080ef019c10e849d082a08047bb832d0686236473b890280db01b44174049911e08ac06d818f031a025a020c08500ee294c52189a5009227c41038a4f008216a406e840b00f23a3c3f887f710021bdc3ce8437104243e44e8807b070614cc89686ff1e6e17a40dc82ed0c3501e65278a430aaa06e40428041134a012406e840b010e274487e80b100f20c142c84087949e290c2aa81b90a960214020840b06be0c0c1b6870e810b01244f8807714a6293c3548a43134a081c02085a901ba2934888872d075643c203bca43009227c40208a4f134a00c40dc855500ee36bc5264077894e163c02040498092274404280410816127c25480a68083291c05f8a4f134a290c01880410092021c4d2804913e2290c0188a53149e108c0568a4480832694521803113a201042a580c700ee43f450680db00f202c409a836d05fe289203bc423093e01da063c9d1010b26945218a4d010602145274041934a290c4e88083149e00c452986a9118a232407387850fe6031c52680e51f0a1cb42dc83af21fa010406c80d70b1a06ac08d86c8818f269404180c681cf26945218083149e00c452986a90f8a3fdc52680c78846291452789a50062294c2c6819a817f291c52181b9149e269450680db0b5646fc38487f713a21bdc02489f1040e1c440798a4d017e108c522404980ce012203bca45134a293c529807713e202b67f38a0c80ef29145278a4b14a618f44d28077090e283203bca45149e294c4d2807713a2283406d83b50fee1bdc21b8a42814f29144d28a4f1496291c26e87970fda029c4bb8a52814f26945258a4f148a291c26e87970f7e3cac526879f0df212ac05389f08093290c056807b009210b2056ca4f149a) (ReplayFast.packedGroup 6 0xe401d81550c220be43a890b4801300240dc8011000e082c00084d10356010478a8f79065600941cd88f111da1bd45684011801206e4003820b000213443e5876b002200941c580408023001c50d8f790081002601380070002082c26886cb0f7e1f643e287f3002210b41eb803300823de46cc8009133a227c4518031238e155450740318066178c01840098d6a16ac17288b70aa2184401c85670b2a1f847508e83006e09e400480df12c20aaa01bc2a9054e038412640338a9a169c86140318bba18545ba90c30b4a1b0a013c027008100a638889a6804f434c0034011800e010417890d28003010400889df000e1ae44d9802715163de44ff8f150432000403780951482202405b80d5172d009e013801113be001c35c89b3042a008478a832b1e3a1efc3e287cb0fb239ec3b5835d05da03fc0a18a17223a1b6405b807b013e1a8c0148f0703f207bc8558f730ec60c6a014c9b3142e036c7fd826f054a090c09d40278022277c0038f1500470cac0128a8b066601bc03989fe8023001c35c89b3142e036c4778a5e800f001c17680110051005e0ae80ef04da03d40e940118022005c0dc800711fe26c450a80db1506001c1768a5d0e7e090c4a9401793622a0c00382ed002223fc50a80db0b56050c0dc80410426012c52e91bf0aaa16643f6896d00f61f64195888305ce1cdc7d14011936201041098a830022008c00b85428047297450a8477008226c41098a830d6e00441ad87670fe61d843ec87690dee1d943d885ab0e4e200c36c83ab04860a2c4a440178a9625b450a40118656009417380730ba5003e401805d013600d40244007800e2a0c4d880410d6e005c800400794ba001c54189b10106277418180270371001e54189b1001e00440038a150b56010410984c703821d842a587d91006090c136828f00ae2974011897d075a27740dc8dd300fe01a417340278082131c0198766801f009c0078006804f001c018802714ed003e03d800f14ba2a0c0dc804702ea01d4228861d100a00ce3f991bf142900c623b802980462772013c07b001e115c081847b02ea01d4226802703b60f145164027950626c43da876b098e0102011c9b114ba010454186b7004628b400b825e804728544d88a5d150601044b981b90062020c10681510b561b6421a86ef1cf6090c3ec8767227e3b2c7a7826f06560b9c4588ff108fa305a00cc1d11fe1005e06d8a148027010435b8013085a019c011800b08f2005c2c689f506061db41318114802f008410985ab23860c0c3d7832b02a6224a009c0db0b56004c00a801712ba23bc01e8a64802f010410680172386297452a832b15e2009453140158026083406d85ab0006008402086b7002a005c5318a551fce2ee48e18f3b169a27cc05b832b115e0bb4166824304363c840a980f501dd005e21b88252331005602086b70006004c30780db12ba020c21b825f20021bbc17687d901523b2c00a8a292046042200ac58d00e229ea009c9d313aa036c2d580410062084c01089e303162ee45788fe7238602dc4ee89c50656248c10d81531e420a04035400d885a000c01085ab03721abc00685bb0fee1fb43fc86f70fb21dac0208ecb062646a48d28005223a09bc1a08055065608cc49180b702a6086c0358f20801b062c384895c800b04e410980671321000e00184a700c5000e00c8013002a01d4253800d23ae005c26a80030d7a258c3178005004e214c1a0402789aa000c24e84a70956409c0ec84430cbe28c200cc0150026129c00691d7002e1354001849d09b21af4255869d12c61c1434a833701520ac4813885300ed004e00682690956005c3f584d9093a1af400c886f0b56045c253846f079e00342a584d51db620e43f5804d21fa004c51881c0803300348eb8962802b09a4006c01709aa127425386bd0956009c03083cf001a438407585051d4613c400a8019088e2af41e787eb00060e0c05181b90aaa206c72c400d802e12ac01383cf00c21354001800d03fa022426a84a704ce0592013c4d5000607f425380270c4200cc28283ed1aa1009e26a8003001a07f4067840b093a19746aa8d57020a32dc283803704c2023474989891a95003626a86310372005c01384d50019009e26a8631095601843f581b9079e1554003802906e638bc0288cea802f005c3dc801721c200fc24e86bd0e0a258a00bc49d010a00fc33c84d909aa060406785f520161af4253818502863d9c2bc8303004e005c03c8962807f135401f826304c2061201fc03f010a135426c8087011606140c082950506059a045c0870d3a13544698fd1094e127426c86bd08de258a043c4d509b2438480581810282021c20d83a4810f438426a805b010a129c26c833d201612747b3857923ae168c2828abd010d021626a80030d7a19f43248085094e0e0426c82631ece402c1e5408794be06e452c8a5b03ea28da042c4d909aa0214870900b1ece3b3c00186bd0cfa44d426c84a7019e03ac75184ed002e1a4c201408589aa20fc26a80030d7a255426a8003215602148968399019d021626a80030d7a0b6433e4079894e3a8a031c4ab00c501de255834101d10196294852280c7008c095403b8b56036c1a6803b037d00360068d5480c3129c08f400b8606002a015c479028a00ac09f400b88f20d7c53180611e6e002c21189b714f6)) (q (ReplayFast.packedGroup 6 0x43548d289f714de1da40c880ab0e1a1d7c0dd844f1f510056009800f000e0014000800313ae08cc86a4013803e0042005c0110002000c005842314e9002e0028007001a06e400780110002000c00589e30032020c35b821301ba435415a8b9304be29ec1c1915904090046000800d0372001c00180110016005450d4011801a06e40038001000600140088013000a28444f089ea8023001c00681b90002019c0088015800a00540004011800200340dc821b00ce003c00386b7000a084c4e58a11027a0484542832b065e0bb4504812d141618040a58010801f00340dc8005000e00040018021001e007c52b400f801e0004001800d0372001c35b80050b52006c2de87f90ed6283c8d280150952220200dc00f13a6233446780010006298c00681b9000e1adc002801b234a220425480218026283a00dc0dd0b521adc10983470ed21d843b386f70f3a1fcc41084131c9a01f429685890b0a3e742ad86390fae0c2474c85f30729003e000800314c6003400280070426054403389f311023d844f081330ed229542c486f70f3a1ccc21180bb14ae16a406e882108261f747a0400d800a001c109800100060034007801b119a295c2d480dd0042054403389f311023d844f08f410cd61d643b480bb01721bdc3af879d10423d7c209908700be1b6a010c005001a006c52b80dd000e16a446688cf001e183c35b8213068e239c4e984c70d0607040fd8f3b05f61d943b48761010201f42a8854d0b0a1ec43ce8f5f013a013c810877b0c7603b43e7401b801a183c00280070002000c4b9801b13ae007486a8d7105da28c41958233124627644c2814f043644fc19185870d49006e007800d000e0004033801b000a00040018021003a43541788204804328ac2f889f6803700040338007001e00142aa800d0426006c00b8d7113ee0ccc4b68a12802f0014536864d13f1003e006860f000a001c000800314c629d44b9801d1ae2278c443801b14f500363078005000e0004001800d14c625cc2aa89e300ce280c00782c70132108c535400f8002000c0068007000a298c2aa821312da286a006c0070d6e001400691a50eca1d9c40087f3001e1554829868b0c1e452c30c400f800e0014000800f00ce27cc4f0842314a9003e4e9910713a6233446780070d6e001400691a50ece1fcc3b087570fb21da437b8017146e18fc50785ab02b240741da86d91ede079440183970aa2161403e800f0629005e4e98007000a00341838a0f0d6e46943b387f30ec21f643b486f7203a0ed436c8f6f019a3b2a006c60f000a001c109800100060ccc00689f300ce12a4473895d1242283a006c3330c1e001400382130002000c4b98555001a019c16385ab02b2474c0e087f100f60bb44008f3713f217841f0400d866600140038001138a12a400689ca800f297c00381b9002e277c4b98004802f001c52f800100062a2c00b82fd032a006c53c8021003e29c41ce83852296135472240218286000403389ff043a297c0028a67005e0194064401f8846000200dc2fd043a11d44038f370c0e197c00f81d70122068c41140178002000c545806713fe06e42f88a2e800f00040018a8b14be0014003806706be008c4ff8f61142e1da437b87530db2299c03d8423005621c2003c00100062a2c00389ff0666001452f89df01061ab41098401142d001e0028a5f13be020c000800315161ab410d800705da1e6c3008a1702961b6473d8767234a0cac037812d0023051c065889100362902003ca5f0002277c002808300062a2c3568052800b00040208005041e26cc00189b7002e26a42c68007073604ca003c9b30002000c4db801713521634008800700820014107813d06560cbc054899d134626b42d5819d093e46644d389af0fe21fdc1b984310f561e541f18453016e04640ff4017802e00662548000802f00040208005000626dc4cb8113093626ba008c2ed000201040028003136e456c4cb8011095226a2008c00705fe26840008041000a26cc00189b70b1a04044ce4005800e264418180070002264400289ad005609ac1b640058002000c4c880670736010400289b3136e004424d813d13510046003800113220d7c4d085f900ce265c02083471366000c4db86a9135e04bc79c85a91355002610e86bf0dfe17fc2e74007800e06e402081390002000c1cd89b3134e15544b6899c800f00040339187132201040dc89b30c86187c4d34001802200040038041042e13443e5876b0012005c0dc899d2236131c19582ed125e01fc062809e802f005c008899c802f002477280070002010410b84d10f961dac00880212236131c19582ed14360cbc505807313960bbc5048601028e052c06580171fe226540e840178656180417681470296032c0ce827d050209ec448801b03a60ba419a8259032601641bb842c801300244f58011800216ac00480070082085c8698f15217a1344176832b0a961efc3ec8011132e005c153826f004e00944db832f0032268a013c0070082085c0148000802f152c19580070082085c00085ab0486005c0138029805206e2013c32b05da001c0208217000216ac01289b715e20cbc4d489a301a201cc42f815d008a074a00bc2ed00fe09b48c3885f0522005a008c4d10f7e1f6436587cb0b563cd485e86b5147e00b47658803006a041c186830f0412) (ReplayFast.packedGroup 2 0x1040088019001e001c35b80050026000c041800121aa46943b486f70085000600181510026002c007800d037200140038001066627dc00e82b503320c1400b4003800200340dc86bf0006005423c835f00b6006c19582c9060607ac05a800900da0c9200dc0110002126c009800b001e001c35b80050426))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26650 : (runProg 6 (evenMask 217) (s26650,get4 s26650 0) p26650).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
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
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6251 := (m.poolC false [18, 29] [46] 0 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6705 := (m.poolC false [51, 57] [30] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h42 h44 h84 h86 h88 h90 h100 h104 h106 h110 h122
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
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
  have u40 := (R u104 Z2030 104)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s26650 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3860,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z754 79),(R (R Z5113 u26 26) u90 90),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u104 Z1966 104),Z6618,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u127 Z3051 127),Z7689,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z152,Z4144,Z152,Z152⟩,⟨(R u88 (R u86 Z1103 86) 88),(R (R Z5580 u26 26) u90 90),(R u88 (R u86 Z1103 86) 88),(R u88 (R u86 Z1103 86) 88)⟩,⟨(R (R Z2292 u100 100) u106 106),Z6827,(R (R Z2292 u100 100) u106 106),(R (R Z2292 u100 100) u106 106)⟩,(R u63 Z3233 63)⟩,⟨⟨(R u1 Z423 1),Z4468,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1430,Z6034,Z1430,Z1430⟩,⟨(R u113 Z2537 113),(R Z7048 u44 44),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3433⟩,⟨⟨Z613,Z4718,Z613,Z613⟩,⟨(R Z1763 u106 106),Z6258,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2750,(R Z7284 u44 44),Z2750,Z2750⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3883,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z811,(R (R Z5464 u87 87) u100 100),Z811,Z811⟩,⟨Z2029,(R (R Z6687 u44 44) u122 122),Z2029,Z2029⟩,⟨(R Z3097 u44 44),Z7733,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u1 Z213 1),(R (R (R Z4314 u26 26) u87 87) u90 90),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1141,(R (R Z5722 u96 96) u120 120),Z1141,Z1141⟩,⟨(R u110 Z2382 110),(R Z6869 u44 44),(R u110 Z2382 110),(R u110 Z2382 110)⟩,(R u127 Z3260 127)⟩,⟨⟨(R Z480 u26 26),Z4512,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1494,Z6078,Z1494,Z1494⟩,⟨(R u113 Z2573 113),Z7109,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3493⟩,⟨⟨(R u79 Z656 79),(R (R (R Z4813 u26 26) u72 72) u90 90),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1814 u100 100),(R Z6347 u122 122),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2800 u120 120),(R Z7387 u122 122),(R Z2800 u120 120),(R Z2800 u120 120)⟩,Z3697⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z3994 u26 26) u72 72) u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u86 (R u84 Z903 84) 86),(R (R Z5531 u26 26) u90 90),(R u86 (R u84 Z903 84) 86),(R u86 (R u84 Z903 84) 86)⟩,⟨(R Z2130 u106 106),(R Z6730 u122 122),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u63 Z3136 63),(R Z7788 u44 44),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R Z268 u22 22),(R (R Z4375 u26 26) u90 90),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R Z1283 u90 90),(R Z5815 u120 120),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6945 u122 122),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3317⟩,⟨⟨(R u79 Z543 79),(R (R Z4580 u100 100) u120 120),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u86 Z1546 86),Z6130,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2633 113),Z7135,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3538⟩,⟨⟨(R Z697 u46 46),(R (R Z4857 u72 72) u96 96),(R Z697 u46 46),(R Z697 u46 46)⟩,⟨Z1894,(R Z6473 u44 44),Z1894,Z1894⟩,⟨Z2912,Z7585,Z2912,Z2912⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4048 u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u88 (R u84 Z1007 84) 88),(R (R (R Z5549 u26 26) u90 90) u100 100),(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,⟨Z2223,(R Z6774 u44 44),Z2223,Z2223⟩,⟨Z3186,(R (R Z7848 u44 44) u122 122),Z3186,Z3186⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z4408 u26 26) u90 90),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1381,Z5970,Z1381,Z1381⟩,⟨(R u49 Z2515 49),Z7006,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3357⟩,⟨⟨Z593,Z4646,Z593,Z593⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6198,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2694 u100 100) u120 120),Z7216,(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩,Z3614⟩,⟨⟨(R u15 Z730 15),(R (R Z4977 u26 26) u90 90),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R Z1945 u40 40) u46 46),Z6546,(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨(R u42 Z2977 42),Z7650,(R u42 Z2977 42),(R u42 Z2977 42)⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3864,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u15 Z761 15),(R (R (R Z5418 u26 26) u87 87) u90 90),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u110 Z1970 110),(R Z6627 u122 122),(R u110 Z1970 110),(R u110 Z1970 110)⟩,⟨(R u127 Z3062 127),Z7695,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z165 u20 20),Z4156,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u86 Z1108 86),(R (R (R Z5584 u26 26) u90 90) u120 120),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R Z2318 u46 46),Z6831,(R Z2318 u46 46),(R Z2318 u46 46)⟩,(R u63 Z3238 63)⟩,⟨⟨(R u65 Z437 65),Z4480,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1452,Z6043,Z1452,Z1452⟩,⟨(R u49 Z2543 49),Z7058,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3452⟩,⟨⟨Z617,(R Z4726 u120 120),Z617,Z617⟩,⟨Z1772,Z6286,Z1772,Z1772⟩,⟨Z2764,Z7321,Z2764,Z2764⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3898,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z5512 u26 26) u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R u104 (R Z2080 u72 72) 104) u120 120),(R Z6706 u122 122),(R (R u104 (R Z2080 u72 72) 104) u120 120),(R (R u104 (R Z2080 u72 72) 104) u120 120)⟩,⟨Z3115,(R Z7747 u122 122),Z3115,Z3115⟩⟩,⟨⟨(R u65 Z227 65),(R Z4324 u87 87),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1153 u24 24),(R (R Z5751 u96 96) u120 120),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u110 Z2389 110),(R (R Z6877 u44 44) u122 122),(R u110 Z2389 110),(R u110 Z2389 110)⟩,(R u63 Z3266 63)⟩,⟨⟨(R Z507 u106 106),(R Z4530 u96 96),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1499,Z6090,Z1499,Z1499⟩,⟨Z2594,Z7115,Z2594,Z2594⟩,Z3500⟩,⟨⟨Z669,(R (R (R Z4817 u26 26) u72 72) u90 90),Z669,Z669⟩,⟨Z1822,Z6414,Z1822,Z1822⟩,⟨(R u63 Z2814 63),(R Z7429 u44 44),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4004 u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z938 u20 20),(R (R (R Z5536 u26 26) u90 90) u96 96),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2135,Z6738,Z2135,Z2135⟩,⟨(R u127 Z3151 127),(R Z7796 u122 122),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z273 u22 22),(R (R (R Z4379 u26 26) u90 90) u96 96),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1341,(R Z5872 u120 120),Z1341,Z1341⟩,⟨Z2454,(R Z6977 u44 44),Z2454,Z2454⟩,Z3321⟩,⟨⟨(R u79 Z551 79),Z4606,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6150 u44 44),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2645,(R Z7144 u122 122),Z2645,Z2645⟩,Z3553⟩,⟨⟨(R u110 Z706 110),(R Z4911 u100 100),(R u110 Z706 110),(R u110 Z706 110)⟩,⟨Z1911,Z6486,Z1911,Z1911⟩,⟨(R u49 Z2927 49),Z7599,(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4076,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 (R u84 Z1014 84) 88),(R (R Z5557 u26 26) u90 90),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨Z2235,Z6790,Z2235,Z2235⟩,Z3195⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R (R Z4413 u26 26) u90 90),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1392,Z5990,Z1392,Z1392⟩,⟨(R u49 Z2522 49),(R Z7022 u44 44),(R u49 Z2522 49),(R u49 Z2522 49)⟩,Z3375⟩,⟨⟨Z600,(R Z4682 u120 120),Z600,Z600⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6215 u44 44),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2706 49),Z7228,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3618⟩,⟨⟨(R u15 Z735 15),(R Z5012 u100 100),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u104 Z1953 104),Z6563,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨Z3018,Z7657,Z3018,Z3018⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3874,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u15 Z765 15),(R (R (R Z5422 u26 26) u87 87) u90 90),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z2001 u40 40),Z6667,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z3080,(R Z7704 u122 122),Z3080,Z3080⟩⟩,⟨⟨(R u84 Z181 84),Z4174,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u88 (R u86 Z1114 86) 88),(R Z5622 u120 120),(R u88 (R u86 Z1114 86) 88),(R u88 (R u86 Z1114 86) 88)⟩,⟨(R u110 Z2328 110),Z6837,(R u110 Z2328 110),(R u110 Z2328 110)⟩,(R u127 Z3249 127)⟩,⟨⟨(R u65 Z447 65),Z4492,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1464,Z6058,Z1464,Z1464⟩,⟨(R u49 Z2547 49),(R Z7077 u44 44),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3462⟩,⟨⟨(R u15 Z622 15),(R (R (R Z4737 u26 26) u72 72) u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1787,Z6302,Z1787,Z1787⟩,⟨(R Z2775 u22 22),Z7343,(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3950,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z5519 u26 26) u90 90),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u42 Z2084 42),Z6713,(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R Z3121 u122 122),(R Z7761 u44 44),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4352 u87 87),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1248,(R Z5775 u100 100),Z1248,Z1248⟩,⟨(R u110 (R Z2396 u106 106) 110),Z6890,(R u110 (R Z2396 u106 106) 110),(R u110 (R Z2396 u106 106) 110)⟩,(R u63 Z3270 63)⟩,⟨⟨(R (R Z511 u90 90) u106 106),(R Z4546 u96 96),(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨Z1510,(R Z6098 u122 122),Z1510,Z1510⟩,⟨(R u49 Z2607 49),Z7120,(R u49 Z2607 49),(R u49 Z2607 49)⟩,Z3506⟩,⟨⟨Z682,(R (R (R Z4822 u26 26) u72 72) u90 90),Z682,Z682⟩,⟨Z1871,(R Z6446 u122 122),Z1871,Z1871⟩,⟨(R u63 Z2826 63),(R Z7456 u44 44),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4028 u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z952 84),(R (R (R Z5540 u26 26) u90 90) u96 96),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u42 Z2156 42),Z6752,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R u127 Z3162 127),(R Z7817 u122 122),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u86 Z293 86),(R (R (R Z4384 u26 26) u90 90) u100 100),(R u86 Z293 86),(R u86 Z293 86)⟩,⟨Z1350,Z5907,Z1350,Z1350⟩,⟨(R (R Z2478 u40 40) u46 46),Z6984,(R (R Z2478 u40 40) u46 46),(R (R Z2478 u40 40) u46 46)⟩,Z3326⟩,⟨⟨Z565,Z4616,Z565,Z565⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6163,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2658,(R Z7158 u44 44),Z2658,Z2658⟩,Z3581⟩,⟨⟨(R u110 Z712 110),(R (R (R Z4968 u26 26) u90 90) u96 96),(R u110 Z712 110),(R u110 Z712 110)⟩,⟨Z1920,Z6510,Z1920,Z1920⟩,⟨(R u113 Z2953 113),Z7620,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3769⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4108,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1037,(R (R (R Z5563 u26 26) u90 90) u120 120),Z1037,Z1037⟩,⟨Z2241,Z6812,Z2241,Z2241⟩,(R Z3203 u46 46)⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z4419 u26 26) u90 90),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1401,(R Z6010 u44 44),Z1401,Z1401⟩,⟨(R u113 Z2527 113),(R Z7035 u122 122),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3393⟩,⟨⟨Z604,(R Z4698 u120 120),Z604,Z604⟩,⟨Z1712,(R Z6230 u122 122),Z1712,Z1712⟩,⟨(R u49 Z2719 49),Z7248,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3633⟩,⟨⟨(R u79 Z743 79),(R (R (R Z5104 u26 26) u90 90) u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u110 Z1958 110),(R Z6582 u44 44),(R u110 Z1958 110),(R u110 Z1958 110)⟩,⟨(R u63 Z3025 63),(R Z7673 u44 44),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3879,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u79 Z785 79),(R (R (R Z5429 u26 26) u87 87) u90 90),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u104 Z2007 104),(R Z6682 u44 44),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R Z3092 u44 44),(R Z7724 u44 44),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u1 Z199 1),Z4184,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u88 (R u86 Z1118 86) 88),Z5698,(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2347,(R Z6847 u122 122),Z2347,Z2347⟩,(R u127 Z3254 127)⟩,⟨⟨Z459,(R Z4504 u120 120),Z459,Z459⟩,⟨Z1478,Z6066,Z1478,Z1478⟩,⟨(R u49 Z2551 49),(R Z7102 u44 44),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3467⟩,⟨⟨(R u79 Z645 79),(R (R Z4757 u72 72) u96 96),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1808,(R Z6331 u44 44),Z1808,Z1808⟩,⟨(R u86 Z2789 86),Z7356,(R u86 Z2789 86),(R u86 Z2789 86)⟩,Z3683⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3976 u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z887 u20 20) u22 22),(R (R Z5523 u26 26) u90 90),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R u42 Z2090 42),Z6721,(R u42 Z2090 42),(R u42 Z2090 42)⟩,⟨(R u63 Z3125 63),(R Z7768 u122 122),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z249,(R (R Z4370 u26 26) u90 90),Z249,Z249⟩,⟨(R Z1260 u26 26),Z5805,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6899,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u63 Z3274 63)⟩,⟨⟨(R u15 Z524 15),(R Z4560 u100 100),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R (R Z1525 u22 22) u26 26),Z6110,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u113 Z2621 113),(R Z7127 u122 122),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3522⟩,⟨⟨(R Z693 u46 46),(R (R (R Z4849 u72 72) u96 96) u100 100),(R Z693 u46 46),(R Z693 u46 46)⟩,⟨Z1885,Z6454,Z1885,Z1885⟩,⟨(R (R Z2882 u24 24) u40 40),Z7568,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3735⟩⟩,⟨⟨⟨Z87,(R (R Z4038 u72 72) u120 120),Z87,Z87⟩,⟨(R u88 (R u84 Z1002 84) 88),(R (R (R Z5545 u26 26) u90 90) u100 100),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R Z2211 u44 44),Z6758,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u127 Z3166 127),Z7840,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4400 u26 26) u90 90),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1357,Z5955,Z1357,Z1357⟩,⟨(R u110 (R u104 Z2495 104) 110),(R Z6996 u44 44),(R u110 (R u104 Z2495 104) 110),(R u110 (R u104 Z2495 104) 110)⟩,Z3341⟩,⟨⟨Z582,Z4632,Z582,Z582⟩,⟨Z1629,Z6182,Z1629,Z1629⟩,⟨(R Z2670 u20 20),(R (R Z7166 u44 44) u122 122),(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3591⟩,⟨⟨Z718,(R (R Z4973 u26 26) u90 90),Z718,Z718⟩,⟨Z1930,Z6526,Z1930,Z1930⟩,⟨(R Z2961 u122 122),Z7644,(R Z2961 u122 122),(R Z2961 u122 122)⟩,Z3794⟩⟩,⟨⟨⟨Z139,(R Z4132 u87 87),Z139,Z139⟩,⟨(R Z1048 u22 22),(R (R (R Z5574 u26 26) u90 90) u120 120),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2287,Z6821,Z2287,Z2287⟩,(R u110 Z3219 110)⟩,⟨⟨Z406,Z4452,Z406,Z406⟩,⟨(R (R Z1418 u20 20) u26 26),(R Z6026 u122 122),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R u113 Z2531 113),Z7042,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3399⟩,⟨⟨Z608,(R Z4710 u120 120),Z608,Z608⟩,⟨(R (R Z1759 u100 100) u106 106),Z6246,(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R u113 Z2733 113),(R Z7256 u122 122),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3642⟩,⟨⟨(R u79 Z748 79),(R (R Z5109 u26 26) u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u104 Z1962 104),(R Z6598 u122 122),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u63 Z3037 63),(R (R Z7681 u44 44) u122 122),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3861,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z757 79),(R (R Z5114 u26 26) u90 90),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u110 Z1967 110),Z6622,(R u110 Z1967 110),(R u110 Z1967 110)⟩,⟨(R u127 Z3056 127),Z7691,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z159,(R Z4146 u96 96),Z159,Z159⟩,⟨(R u88 (R u86 Z1104 86) 88),(R (R (R Z5581 u26 26) u90 90) u120 120),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨(R (R Z2294 u100 100) u106 106),(R Z6828 u122 122),(R (R Z2294 u100 100) u106 106),(R (R Z2294 u100 100) u106 106)⟩,(R u63 Z3234 63)⟩,⟨⟨(R u1 Z424 1),(R Z4470 u96 96),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u84 Z1440 84),Z6035,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u113 Z2540 113),(R Z7052 u122 122),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3434⟩,⟨⟨Z614,Z4720,Z614,Z614⟩,⟨Z1765,Z6270,Z1765,Z1765⟩,⟨Z2753,(R (R Z7286 u44 44) u122 122),Z2753,Z2753⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3884,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z5509 u26 26) u90 90),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 Z2058 104),Z6702,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨Z3105,(R Z7736 u44 44),Z3105,Z3105⟩⟩,⟨⟨(R u65 Z221 65),(R (R (R Z4315 u26 26) u87 87) u90 90),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1142,(R Z5724 u96 96),Z1142,Z1142⟩,⟨(R u110 Z2383 110),(R Z6873 u122 122),(R u110 Z2383 110),(R u110 Z2383 110)⟩,(R u127 Z3261 127)⟩,⟨⟨Z486,(R Z4518 u96 96),Z486,Z486⟩,⟨Z1495,Z6079,Z1495,Z1495⟩,⟨(R u113 Z2574 113),Z7110,(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3495⟩,⟨⟨(R u79 Z658 79),(R (R (R Z4814 u26 26) u72 72) u90 90),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1815 u100 100),Z6406,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2806,(R (R Z7391 u44 44) u122 122),Z2806,Z2806⟩,Z3703⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z3996 u26 26) u72 72) u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z917,(R (R (R (R Z5532 u26 26) u90 90) u96 96) u100 100),Z917,Z917⟩,⟨(R Z2131 u106 106),Z6731,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3137 63),(R Z7789 u44 44),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R Z270 u22 22),(R (R Z4376 u26 26) u90 90),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R Z1285 u90 90),Z5853,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6960,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3318⟩,⟨⟨(R u79 Z544 79),(R Z4588 u100 100),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R (R Z1549 u90 90) u96 96),Z6134,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u113 Z2634 113),(R Z7136 u122 122),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3540⟩,⟨⟨Z702,(R (R Z4859 u72 72) u100 100),Z702,Z702⟩,⟨Z1896,(R Z6474 u44 44),Z1896,Z1896⟩,⟨(R u49 Z2914 49),Z7586,(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4052,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u88 (R u84 Z1008 84) 88),(R (R (R Z5550 u26 26) u90 90) u100 100),(R u88 (R u84 Z1008 84) 88),(R u88 (R u84 Z1008 84) 88)⟩,⟨Z2229,Z6781,Z2229,Z2229⟩,⟨Z3188,(R Z7852 u122 122),Z3188,Z3188⟩⟩,⟨⟨(R u15 Z320 15),(R (R (R Z4410 u26 26) u90 90) u120 120),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1388,Z5978,Z1388,Z1388⟩,⟨(R u49 Z2518 49),(R Z7008 u122 122),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3359⟩,⟨⟨Z594,Z4648,Z594,Z594⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6202,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2700,Z7219,Z2700,Z2700⟩,Z3615⟩,⟨⟨(R u15 Z731 15),(R (R Z4978 u26 26) u90 90),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1950 u40 40) u46 46),(R Z6551 u44 44),(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨(R u42 Z2979 42),(R Z7651 u122 122),(R u42 Z2979 42),(R u42 Z2979 42)⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3866,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u15 Z762 15),(R (R (R Z5419 u26 26) u87 87) u90 90),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1977,(R Z6654 u44 44),Z1977,Z1977⟩,⟨(R u127 Z3063 127),(R Z7696 u122 122),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z166 u20 20),Z4158,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u86 Z1110 86),(R (R (R Z5585 u26 26) u90 90) u120 120),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R Z2319 u46 46),Z6833,(R Z2319 u46 46),(R Z2319 u46 46)⟩,(R u63 Z3241 63)⟩,⟨⟨(R u65 Z440 65),Z4482,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1454,Z6050,Z1454,Z1454⟩,⟨(R u49 Z2544 49),Z7062,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3455⟩,⟨⟨Z618,(R Z4728 u120 120),Z618,Z618⟩,⟨Z1773,(R Z6290 u122 122),Z1773,Z1773⟩,⟨Z2765,Z7333,Z2765,Z2765⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3931 u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z5513 u26 26) u90 90),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R (R u104 (R (R Z2081 u72 72) u100 100) 104) u120 120),(R Z6707 u122 122),(R (R u104 (R (R Z2081 u72 72) u100 100) 104) u120 120),(R (R u104 (R (R Z2081 u72 72) u100 100) 104) u120 120)⟩,⟨(R Z3118 u122 122),(R Z7754 u44 44),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4332 u87 87) u100 100),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1154 u24 24),(R Z5752 u96 96),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u110 Z2390 110),(R Z6882 u122 122),(R u110 Z2390 110),(R u110 Z2390 110)⟩,(R u63 Z3267 63)⟩,⟨⟨(R (R Z508 u90 90) u106 106),(R Z4534 u96 96),(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨Z1500,Z6091,Z1500,Z1500⟩,⟨(R u49 Z2596 49),Z7116,(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3501⟩,⟨⟨Z671,(R (R (R Z4818 u26 26) u72 72) u90 90),Z671,Z671⟩,⟨Z1828,Z6418,Z1828,Z1828⟩,⟨(R u63 Z2815 63),Z7444,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4006 u72 72) u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z940 u20 20),(R (R (R Z5537 u26 26) u90 90) u96 96),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u42 Z2144 42),Z6742,(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R u127 Z3152 127),(R Z7809 u44 44),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u86 Z281 86),(R (R (R Z4380 u26 26) u90 90) u96 96),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1343,Z5883,Z1343,Z1343⟩,⟨(R (R (R Z2475 u40 40) u44 44) u46 46),Z6980,(R (R (R Z2475 u40 40) u44 44) u46 46),(R (R (R Z2475 u40 40) u44 44) u46 46)⟩,Z3322⟩,⟨⟨(R u79 Z555 79),Z4608,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6151 u44 44),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2647,(R Z7147 u44 44),Z2647,Z2647⟩,Z3559⟩,⟨⟨(R u110 Z707 110),(R (R (R Z4952 u26 26) u87 87) u90 90),(R u110 Z707 110),(R u110 Z707 110)⟩,⟨Z1912,(R Z6490 u122 122),Z1912,Z1912⟩,⟨(R u49 Z2929 49),Z7606,(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4078 u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 (R u84 Z1015 84) 88),(R (R Z5558 u26 26) u90 90),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨Z2237,Z6806,Z2237,Z2237⟩,(R Z3198 u46 46)⟩,⟨⟨Z354,(R (R Z4415 u26 26) u90 90),Z354,Z354⟩,⟨Z1393,Z5994,Z1393,Z1393⟩,⟨(R u49 Z2524 49),(R Z7028 u44 44),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3378⟩,⟨⟨Z601,(R Z4684 u120 120),Z601,Z601⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6222,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2707 49),(R Z7233 u44 44),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3619⟩,⟨⟨(R u15 Z737 15),(R (R (R Z5088 u26 26) u87 87) u90 90),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u104 Z1954 104),(R Z6566 u122 122),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u63 Z3019 63),(R Z7659 u122 122),(R u63 Z3019 63),(R u63 Z3019 63)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3875,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u15 Z766 15),(R (R (R Z5423 u26 26) u87 87) u90 90),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z2002 u40 40),(R Z6670 u122 122),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z3084,Z7710,Z3084,Z3084⟩⟩,⟨⟨(R (R Z189 u72 72) u100 100),Z4176,(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,⟨(R u88 (R u86 Z1115 86) 88),Z5623,(R u88 (R u86 Z1115 86) 88),(R u88 (R u86 Z1115 86) 88)⟩,⟨(R u110 Z2329 110),(R Z6838 u122 122),(R u110 Z2329 110),(R u110 Z2329 110)⟩,(R u127 Z3250 127)⟩,⟨⟨(R u65 Z449 65),Z4498,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1465,Z6059,Z1465,Z1465⟩,⟨(R u49 Z2548 49),(R Z7081 u122 122),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3463⟩,⟨⟨(R u15 Z630 15),(R (R Z4740 u72 72) u96 96),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1788,Z6310,Z1788,Z1788⟩,⟨(R Z2776 u22 22),Z7344,(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3670⟩⟩,⟨⟨⟨Z35,Z3954,Z35,Z35⟩,⟨Z864,(R (R Z5520 u26 26) u90 90),Z864,Z864⟩,⟨(R u42 Z2086 42),Z6714,(R u42 Z2086 42),(R u42 Z2086 42)⟩,⟨Z3122,(R (R Z7762 u44 44) u122 122),Z3122,Z3122⟩⟩,⟨⟨(R u65 Z239 65),(R Z4356 u87 87),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1254,(R Z5779 u100 100),Z1254,Z1254⟩,⟨(R u110 (R Z2397 u106 106) 110),Z6891,(R u110 (R Z2397 u106 106) 110),(R u110 (R Z2397 u106 106) 110)⟩,(R u63 Z3271 63)⟩,⟨⟨Z512,(R Z4550 u96 96),Z512,Z512⟩,⟨Z1516,(R Z6099 u122 122),Z1516,Z1516⟩,⟨(R u49 Z2608 49),(R Z7123 u44 44),(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3517⟩,⟨⟨Z683,(R (R (R (R Z4823 u26 26) u72 72) u90 90) u120 120),Z683,Z683⟩,⟨Z1873,Z6450,Z1873,Z1873⟩,⟨(R u127 Z2846 127),Z7458,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4030 u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z969 u87 87),(R (R (R Z5541 u26 26) u90 90) u96 96),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R (R (R u42 Z2158 42) u44 44) u46 46),Z6753,(R (R (R u42 Z2158 42) u44 44) u46 46),(R (R (R u42 Z2158 42) u44 44) u46 46)⟩,⟨(R u127 Z3163 127),(R Z7834 u44 44),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z295 u72 72),(R (R Z4386 u26 26) u90 90),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1351,Z5915,Z1351,Z1351⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z6987 u44 44),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,Z3327⟩,⟨⟨Z567,Z4620,Z567,Z567⟩,⟨Z1619,(R Z6166 u122 122),Z1619,Z1619⟩,⟨Z2659,Z7160,Z2659,Z2659⟩,Z3582⟩,⟨⟨(R u110 Z713 110),(R (R (R Z4969 u26 26) u90 90) u100 100),(R u110 Z713 110),(R u110 Z713 110)⟩,⟨Z1922,(R Z6514 u44 44),Z1922,Z1922⟩,⟨(R u113 Z2955 113),Z7633,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4110 u120 120),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1038,(R (R Z5564 u26 26) u90 90),Z1038,Z1038⟩,⟨Z2274,(R Z6817 u122 122),Z2274,Z2274⟩,(R u110 Z3211 110)⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4426 u96 96),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1404,Z6018,Z1404,Z1404⟩,⟨(R u113 Z2528 113),(R Z7036 u122 122),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3394⟩,⟨⟨Z605,(R Z4700 u120 120),Z605,Z605⟩,⟨(R u42 Z1723 42),(R Z6231 u122 122),(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u113 Z2727 113),(R Z7252 u44 44),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3635⟩,⟨⟨(R u79 Z744 79),(R (R (R Z5105 u26 26) u90 90) u100 100),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u110 Z1959 110),Z6590,(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨(R u63 Z3030 63),(R Z7677 u122 122),(R u63 Z3030 63),(R u63 Z3030 63)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3880,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u79 Z788 79),(R (R (R Z5430 u26 26) u87 87) u90 90),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u104 Z2009 104),(R Z6683 u44 44),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R Z3094 u44 44),(R Z7725 u44 44),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u1 Z200 1),Z4186,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u86 Z1119 86),(R (R Z5708 u96 96) u100 100),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R u110 Z2376 110),(R Z6851 u44 44),(R u110 Z2376 110),(R u110 Z2376 110)⟩,(R u127 Z3256 127)⟩,⟨⟨(R u42 Z463 42),Z4506,(R u42 Z463 42),(R u42 Z463 42)⟩,⟨Z1479,Z6067,Z1479,Z1479⟩,⟨(R u113 Z2568 113),Z7104,(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3488⟩,⟨⟨(R u79 Z646 79),(R Z4764 u72 72),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1809,Z6338,Z1809,Z1809⟩,⟨(R u86 Z2797 86),(R Z7357 u44 44),(R u86 Z2797 86),(R u86 Z2797 86)⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3978 u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z888 u20 20) u26 26),(R (R Z5528 u26 26) u90 90),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R u42 Z2093 42),Z6722,(R u42 Z2093 42),(R u42 Z2093 42)⟩,⟨(R u63 Z3126 63),(R Z7771 u44 44),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z258,(R (R Z4371 u26 26) u90 90),Z258,Z258⟩,⟨Z1273,Z5807,Z1273,Z1273⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6900 u122 122),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u15 Z525 15),(R Z4572 u100 100),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u86 Z1534 86),Z6118,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2622 113),Z7129,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3524⟩,⟨⟨(R Z694 u46 46),(R (R Z4850 u72 72) u96 96),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨Z1886,Z6458,Z1886,Z1886⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z7573 u44 44),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3739⟩⟩,⟨⟨⟨Z88,(R (R Z4040 u72 72) u120 120),Z88,Z88⟩,⟨(R u88 (R u84 Z1003 84) 88),(R (R (R Z5546 u26 26) u90 90) u100 100),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R Z2212 u44 44),(R Z6759 u44 44),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3175,(R Z7841 u122 122),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4402 u26 26) u90 90),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1361,Z5958,Z1361,Z1361⟩,⟨(R u49 Z2510 49),Z6998,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3351⟩,⟨⟨(R Z587 u44 44),Z4634,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R Z1630 u24 24),Z6186,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R Z2671 u20 20),(R Z7171 u122 122),(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3595⟩,⟨⟨(R u15 Z726 15),(R (R Z4974 u26 26) u90 90),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1931,(R Z6530 u122 122),Z1931,Z1931⟩,⟨Z2966,Z7646,Z2966,Z2966⟩,Z3795⟩⟩,⟨⟨⟨Z141,(R (R Z4134 u26 26) u90 90),Z141,Z141⟩,⟨(R u86 Z1057 86),(R (R Z5576 u26 26) u90 90),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R (R Z2289 u100 100) u106 106),Z6823,(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,(R u110 Z3223 110)⟩,⟨⟨(R u1 Z414 1),Z4456,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1420 u20 20) u26 26),(R Z6027 u122 122),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨(R u113 Z2532 113),Z7043,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3417⟩,⟨⟨Z609,(R Z4712 u120 120),Z609,Z609⟩,⟨(R (R Z1760 u100 100) u106 106),Z6250,(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R u113 Z2738 113),(R Z7260 u44 44),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3644⟩,⟨⟨(R u79 Z749 79),(R (R Z5110 u26 26) u90 90),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u104 Z1963 104),(R Z6599 u122 122),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u127 Z3045 127),(R Z7686 u122 122),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3862,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u15 Z759 15),(R Z5117 u100 100),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u110 Z1968 110),Z6623,(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R u127 Z3057 127),(R Z7692 u44 44),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z162 u20 20),(R Z4150 u100 100),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R (R Z5582 u26 26) u90 90),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2295,Z6829,Z2295,Z2295⟩,(R u63 Z3235 63)⟩,⟨⟨(R u1 Z426 1),(R Z4474 u100 100),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R Z1443 u90 90) u96 96),Z6039,(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨Z2541,Z7056,Z2541,Z2541⟩,Z3437⟩,⟨⟨Z615,(R Z4722 u120 120),Z615,Z615⟩,⟨Z1770,(R Z6274 u44 44),Z1770,Z1770⟩,⟨Z2755,(R Z7291 u122 122),Z2755,Z2755⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3885,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z5510 u26 26) u90 90) u96 96),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 (R (R Z2078 u72 72) u100 100) 104),Z6703,(R u104 (R (R Z2078 u72 72) u100 100) 104),(R u104 (R (R Z2078 u72 72) u100 100) 104)⟩,⟨Z3106,(R Z7740 u122 122),Z3106,Z3106⟩⟩,⟨⟨(R u65 Z225 65),(R (R (R Z4316 u26 26) u87 87) u90 90),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1150 u24 24),(R (R Z5747 u96 96) u120 120),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u110 Z2384 110),(R Z6875 u44 44),(R u110 Z2384 110),(R u110 Z2384 110)⟩,(R u127 Z3263 127)⟩,⟨⟨Z496,(R Z4520 u96 96),Z496,Z496⟩,⟨Z1496,(R Z6082 u44 44),Z1496,Z1496⟩,⟨(R u113 Z2577 113),Z7112,(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3496⟩,⟨⟨(R u79 Z659 79),(R (R (R (R Z4815 u26 26) u72 72) u90 90) u96 96),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1817,Z6407,Z1817,Z1817⟩,⟨(R u63 Z2808 63),(R Z7396 u122 122),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3704⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4000 u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z934,(R (R (R Z5533 u26 26) u90 90) u96 96),Z934,Z934⟩,⟨(R Z2133 u106 106),Z6736,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3139 63),(R (R Z7790 u44 44) u122 122),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R Z271 u22 22),(R (R (R Z4377 u26 26) u90 90) u96 96),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨(R Z1286 u90 90),Z5859,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6972,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3319⟩,⟨⟨(R u79 Z545 79),Z4600,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1553,Z6138,Z1553,Z1553⟩,⟨(R u113 Z2635 113),(R Z7140 u44 44),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3542⟩,⟨⟨Z703,(R (R Z4907 u26 26) u90 90),Z703,Z703⟩,⟨Z1897,(R Z6476 u44 44),Z1897,Z1897⟩,⟨(R u49 Z2920 49),(R Z7592 u44 44),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4064 u87 87),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 (R u84 Z1009 84) 88),(R (R Z5555 u26 26) u90 90),(R u88 (R u84 Z1009 84) 88),(R u88 (R u84 Z1009 84) 88)⟩,⟨Z2230,Z6783,Z2230,Z2230⟩,Z3190⟩,⟨⟨(R u79 Z341 79),(R (R (R Z4411 u26 26) u90 90) u120 120),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1389,Z5982,Z1389,Z1389⟩,⟨(R u49 Z2519 49),(R Z7011 u44 44),(R u49 Z2519 49),(R u49 Z2519 49)⟩,Z3372⟩,⟨⟨Z595,Z4676,Z595,Z595⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6210,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2701 49),Z7221,(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3616⟩,⟨⟨(R u15 Z732 15),(R Z4980 u96 96),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u104 Z1951 104),Z6558,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u42 Z2982 42),Z7654,(R u42 Z2982 42),(R u42 Z2982 42)⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3868,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u15 Z763 15),(R (R (R (R Z5420 u26 26) u87 87) u90 90) u96 96),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1989,(R Z6655 u44 44),Z1989,Z1989⟩,⟨Z3068,(R Z7700 u44 44),Z3068,Z3068⟩⟩,⟨⟨(R Z167 u20 20),Z4168,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u86 Z1112 86),(R (R Z5586 u26 26) u90 90),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R u110 Z2326 110),(R Z6834 u44 44),(R u110 Z2326 110),(R u110 Z2326 110)⟩,(R u63 Z3247 63)⟩,⟨⟨(R u65 Z441 65),Z4484,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1455,Z6051,Z1455,Z1455⟩,⟨(R u49 Z2545 49),(R Z7067 u122 122),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3456⟩,⟨⟨(R u15 Z619 15),Z4732,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1774,(R Z6291 u122 122),Z1774,Z1774⟩,⟨Z2767,(R Z7338 u44 44),Z2767,Z2767⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3938,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z5517 u26 26) u90 90),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R u104 (R (R Z2082 u72 72) u100 100) 104) u120 120),(R Z6710 u122 122),(R (R u104 (R (R Z2082 u72 72) u100 100) 104) u120 120),(R (R u104 (R (R Z2082 u72 72) u100 100) 104) u120 120)⟩,⟨(R Z3119 u122 122),Z7756,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4336 u87 87),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1155,(R Z5753 u100 100),Z1155,Z1155⟩,⟨(R u110 Z2394 110),Z6884,(R u110 Z2394 110),(R u110 Z2394 110)⟩,(R u63 Z3268 63)⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R Z4538 u96 96),(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨Z1503,Z6094,Z1503,Z1503⟩,⟨(R u49 Z2597 49),(R Z7117 u122 122),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3503⟩,⟨⟨Z676,(R (R (R Z4820 u26 26) u72 72) u90 90),Z676,Z676⟩,⟨Z1834,(R Z6430 u44 44),Z1834,Z1834⟩,⟨(R u63 Z2820 63),(R Z7448 u44 44),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4016 u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z941 u20 20),(R (R (R Z5538 u26 26) u90 90) u96 96),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u42 Z2145 42),(R Z6743 u44 44),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u127 Z3153 127),(R Z7810 u44 44),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z282,(R (R (R Z4381 u26 26) u90 90) u100 100),Z282,Z282⟩,⟨Z1345,Z5887,Z1345,Z1345⟩,⟨(R (R (R Z2476 u40 40) u44 44) u46 46),(R Z6981 u122 122),(R (R (R Z2476 u40 40) u44 44) u46 46),(R (R (R Z2476 u40 40) u44 44) u46 46)⟩,Z3324⟩,⟨⟨(R u79 Z556 79),(R Z4610 u120 120),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6158,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2652,Z7150,Z2652,Z2652⟩,Z3561⟩,⟨⟨Z708,(R (R Z4966 u26 26) u90 90),Z708,Z708⟩,⟨Z1918,Z6494,Z1918,Z1918⟩,⟨(R u49 Z2932 49),(R Z7607 u44 44),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4086,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u84 Z1020 84),(R (R Z5560 u26 26) u90 90),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z2238,Z6807,Z2238,Z2238⟩,(R Z3200 u46 46)⟩,⟨⟨Z364,(R (R Z4417 u26 26) u90 90),Z364,Z364⟩,⟨Z1394,Z5998,Z1394,Z1394⟩,⟨(R u113 Z2525 113),(R Z7029 u44 44),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3380⟩,⟨⟨Z602,Z4692,Z602,Z602⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6226,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2713 49),(R Z7237 u122 122),(R u49 Z2713 49),(R u49 Z2713 49)⟩,Z3620⟩,⟨⟨(R u15 Z741 15),(R (R Z5102 u26 26) u90 90),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u110 Z1955 110),(R Z6567 u122 122),(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨(R u63 Z3023 63),(R Z7662 u44 44),(R u63 Z3023 63),(R u63 Z3023 63)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3876,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u15 Z767 15),(R (R (R Z5427 u26 26) u87 87) u90 90),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 Z2004 104),(R Z6671 u122 122),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z3086,(R Z7718 u44 44),Z3086,Z3086⟩⟩,⟨⟨Z194,(R Z4178 u120 120),Z194,Z194⟩,⟨(R u88 (R u86 Z1116 86) 88),(R Z5663 u100 100),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨(R u110 Z2330 110),Z6842,(R u110 Z2330 110),(R u110 Z2330 110)⟩,(R u127 Z3252 127)⟩,⟨⟨(R u65 Z450 65),Z4500,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1470,Z6062,Z1470,Z1470⟩,⟨(R u49 Z2549 49),Z7098,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3464⟩,⟨⟨(R u15 Z631 15),(R Z4747 u72 72),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1789,Z6318,Z1789,Z1789⟩,⟨(R Z2778 u22 22),Z7345,(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3959,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z5521 u26 26) u90 90) u96 96),(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨(R u42 Z2087 42),Z6719,(R u42 Z2087 42),(R u42 Z2087 42)⟩,⟨(R Z3123 u122 122),Z7766,(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨Z244,(R Z4364 u87 87),Z244,Z244⟩,⟨(R Z1257 u26 26),(R Z5785 u100 100),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R u110 (R Z2399 u106 106) 110),Z6893,(R u110 (R Z2399 u106 106) 110),(R u110 (R Z2399 u106 106) 110)⟩,(R u63 Z3272 63)⟩,⟨⟨(R u15 Z518 15),(R Z4553 u100 100),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R Z1521 u22 22) u26 26),Z6102,(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u49 Z2609 49),Z7125,(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3519⟩,⟨⟨Z685,(R (R (R Z4824 u26 26) u72 72) u90 90),Z685,Z685⟩,⟨Z1874,Z6451,Z1874,Z1874⟩,⟨Z2860,(R Z7487 u122 122),Z2860,Z2860⟩,Z3724⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4032 u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 (R u84 Z997 84) 88),(R (R (R Z5542 u26 26) u90 90) u100 100),(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨(R (R (R u42 Z2162 42) u44 44) u46 46),Z6754,(R (R (R u42 Z2162 42) u44 44) u46 46),(R (R (R u42 Z2162 42) u44 44) u46 46)⟩,⟨(R u127 Z3164 127),(R Z7835 u44 44),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z300,(R (R Z4390 u26 26) u90 90),Z300,Z300⟩,⟨Z1355,(R Z5935 u44 44),Z1355,Z1355⟩,⟨(R u110 (R u104 Z2491 104) 110),Z6990,(R u110 (R u104 Z2491 104) 110),(R u110 (R u104 Z2491 104) 110)⟩,Z3328⟩,⟨⟨Z573,Z4628,Z573,Z573⟩,⟨(R Z1627 u24 24),Z6170,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2664,(R Z7164 u44 44),Z2664,Z2664⟩,Z3585⟩,⟨⟨(R u110 Z715 110),(R (R Z4970 u26 26) u90 90),(R u110 Z715 110),(R u110 Z715 110)⟩,⟨Z1923,(R Z6515 u44 44),Z1923,Z1923⟩,⟨(R u113 Z2956 113),(R Z7638 u44 44),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4112 u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1044 u22 22),(R (R Z5565 u26 26) u90 90),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2275,Z6819,Z2275,Z2275⟩,(R u110 Z3213 110)⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4432 u100 100),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1413,Z6022,Z1413,Z1413⟩,⟨(R u113 Z2529 113),Z7040,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3395⟩,⟨⟨Z606,Z4704,Z606,Z606⟩,⟨Z1735,Z6234,Z1735,Z1735⟩,⟨(R u113 Z2731 113),Z7254,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3639⟩,⟨⟨(R u79 Z745 79),(R (R Z5106 u26 26) u90 90),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1960,Z6594,Z1960,Z1960⟩,⟨(R u63 Z3031 63),(R Z7679 u44 44),(R u63 Z3031 63),(R u63 Z3031 63)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3881,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u79 Z791 79),(R Z5453 u87 87),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u104 Z2010 104),(R (R Z6685 u44 44) u122 122),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R Z3095 u44 44),(R (R Z7726 u44 44) u122 122),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u1 Z201 1),Z4188,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u86 Z1122 86),(R (R Z5713 u96 96) u100 100),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R u110 Z2377 110),(R Z6855 u122 122),(R u110 Z2377 110),(R u110 Z2377 110)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u42 Z466 42),Z4508,(R u42 Z466 42),(R u42 Z466 42)⟩,⟨Z1480,Z6070,Z1480,Z1480⟩,⟨(R u113 Z2570 113),Z7107,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3489⟩,⟨⟨(R u79 Z647 79),(R (R (R (R Z4799 u26 26) u72 72) u87 87) u90 90),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1812 u100 100),Z6342,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u86 Z2798 86),(R Z7361 u122 122),(R u86 Z2798 86),(R u86 Z2798 86)⟩,Z3686⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3980 u72 72),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z889 u22 22) u26 26),(R (R (R Z5529 u26 26) u90 90) u120 120),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2099,(R Z6726 u44 44),Z2099,Z2099⟩,⟨(R u63 Z3127 63),(R Z7782 u44 44),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z260,(R (R Z4372 u26 26) u90 90),Z260,Z260⟩,⟨Z1274,Z5809,Z1274,Z1274⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6907,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u127 Z3293 127)⟩,⟨⟨(R u15 Z531 15),(R Z4574 u100 100),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u86 Z1535 86),Z6122,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2623 113),(R Z7132 u44 44),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3525⟩,⟨⟨(R Z695 u46 46),(R (R Z4851 u72 72) u96 96),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨Z1892,Z6462,Z1892,Z1892⟩,⟨(R (R Z2884 u24 24) u40 40),Z7578,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4044 u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u84 Z1004 84),(R (R (R Z5547 u26 26) u90 90) u100 100),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z2214 u44 44),Z6761,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3177,(R Z7842 u122 122),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4404 u26 26) u90 90),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1364,Z5962,Z1364,Z1364⟩,⟨(R u49 Z2511 49),(R Z7000 u122 122),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3352⟩,⟨⟨(R Z588 u44 44),(R Z4638 u120 120),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1631 u24 24),Z6190,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u84 Z2682 84),(R Z7172 u122 122),(R u84 Z2682 84),(R u84 Z2682 84)⟩,Z3602⟩,⟨⟨(R u15 Z727 15),(R (R Z4975 u26 26) u90 90),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1934,Z6534,Z1934,Z1934⟩,⟨(R u42 Z2968 42),(R Z7647 u44 44),(R u42 Z2968 42),(R u42 Z2968 42)⟩,Z3799⟩⟩,⟨⟨⟨Z146,(R (R Z4135 u26 26) u90 90),Z146,Z146⟩,⟨(R u86 Z1058 86),(R (R Z5577 u26 26) u90 90),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R (R Z2290 u100 100) u106 106),(R Z6824 u44 44),(R (R Z2290 u100 100) u106 106),(R (R Z2290 u100 100) u106 106)⟩,(R Z3225 u122 122)⟩,⟨⟨(R u1 Z415 1),(R Z4458 u120 120),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u84 Z1428 84),Z6030,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u113 Z2534 113),Z7044,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3418⟩,⟨⟨Z611,Z4714,Z611,Z611⟩,⟨(R Z1761 u100 100),Z6251,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2743 113),Z7262,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3645⟩,⟨⟨(R u79 Z751 79),(R (R Z5111 u26 26) u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u110 (R u104 Z1964 104) 110),(R Z6610 u44 44),(R u110 (R u104 Z1964 104) 110),(R u110 (R u104 Z1964 104) 110)⟩,⟨(R u127 Z3049 127),(R Z7687 u122 122),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3863,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u15 Z760 15),(R Z5144 u96 96),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1969,(R Z6626 u122 122),Z1969,Z1969⟩,⟨(R u127 Z3061 127),Z7694,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z164 u20 20),(R Z4152 u100 100),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R (R Z5583 u26 26) u90 90),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R Z2316 u46 46),Z6830,(R Z2316 u46 46),(R Z2316 u46 46)⟩,(R u63 Z3237 63)⟩,⟨⟨(R u65 Z434 65),(R Z4476 u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1447,Z6042,Z1447,Z1447⟩,⟨(R u49 Z2542 49),Z7057,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3451⟩,⟨⟨Z616,(R Z4724 u120 120),Z616,Z616⟩,⟨Z1771,Z6282,Z1771,Z1771⟩,⟨Z2756,(R Z7292 u122 122),Z2756,Z2756⟩,Z3660⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3886,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z5511 u26 26) u90 90) u100 100),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R u104 (R (R Z2079 u72 72) u100 100) 104) u120 120),(R Z6705 u122 122),(R (R u104 (R (R Z2079 u72 72) u100 100) 104) u120 120),(R (R u104 (R (R Z2079 u72 72) u100 100) 104) u120 120)⟩,⟨Z3114,(R Z7743 u44 44),Z3114,Z3114⟩⟩,⟨⟨(R u65 Z226 65),(R Z4320 u87 87),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1151 u24 24),(R Z5749 u96 96),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u110 Z2388 110),(R Z6876 u44 44),(R u110 Z2388 110),(R u110 Z2388 110)⟩,(R u63 Z3265 63)⟩,⟨⟨(R Z506 u90 90),(R Z4522 u96 96),(R Z506 u90 90),(R Z506 u90 90)⟩,⟨Z1497,(R Z6083 u44 44),Z1497,Z1497⟩,⟨(R Z2593 u122 122),(R Z7113 u44 44),(R Z2593 u122 122),(R Z2593 u122 122)⟩,Z3498⟩,⟨⟨(R u79 Z660 79),(R (R (R (R Z4816 u26 26) u72 72) u90 90) u100 100),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1821,Z6410,Z1821,Z1821⟩,⟨(R u63 Z2811 63),Z7424,(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3706⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4002 u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z935,(R (R (R Z5534 u26 26) u90 90) u96 96),Z935,Z935⟩,⟨(R Z2134 u106 106),Z6737,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3140 63),(R Z7795 u122 122),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z272 u22 22),(R (R (R Z4378 u26 26) u90 90) u96 96),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1287,(R Z5869 u120 120),Z1287,Z1287⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6974,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3320⟩,⟨⟨(R u79 Z550 79),Z4604,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6146,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2636 113),Z7142,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3543⟩,⟨⟨(R u110 Z704 110),(R Z4910 u96 96),(R u110 Z704 110),(R u110 Z704 110)⟩,⟨Z1901,Z6482,Z1901,Z1901⟩,⟨(R u49 Z2921 49),Z7597,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4068 u26 26) u90 90),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 (R u84 Z1013 84) 88),(R (R (R Z5556 u26 26) u90 90) u120 120),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨Z2231,Z6784,Z2231,Z2231⟩,Z3192⟩,⟨⟨(R u79 Z344 79),(R (R (R Z4412 u26 26) u90 90) u120 120),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1390,Z5986,Z1390,Z1390⟩,⟨(R u49 Z2521 49),(R Z7015 u122 122),(R u49 Z2521 49),(R u49 Z2521 49)⟩,Z3373⟩,⟨⟨Z599,Z4680,Z599,Z599⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6214 u44 44),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2705 49),Z7227,(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3617⟩,⟨⟨(R u15 Z734 15),(R Z5008 u96 96),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u110 (R u104 Z1952 104) 110),Z6562,(R u110 (R u104 Z1952 104) 110),(R u110 (R u104 Z1952 104) 110)⟩,⟨(R Z2987 u26 26),(R Z7655 u44 44),(R Z2987 u26 26),(R Z2987 u26 26)⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3873,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u15 Z764 15),(R (R (R (R Z5421 u26 26) u87 87) u90 90) u100 100),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1990,Z6666,Z1990,Z1990⟩,⟨Z3071,Z7702,Z3071,Z3071⟩⟩,⟨⟨(R u84 Z175 84),Z4170,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u88 (R u86 Z1113 86) 88),(R (R Z5598 u96 96) u100 100),(R u88 (R u86 Z1113 86) 88),(R u88 (R u86 Z1113 86) 88)⟩,⟨(R u110 Z2327 110),Z6836,(R u110 Z2327 110),(R u110 Z2327 110)⟩,(R u127 Z3248 127)⟩,⟨⟨(R u65 Z446 65),Z4490,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1456,Z6054,Z1456,Z1456⟩,⟨(R u49 Z2546 49),Z7070,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3460⟩,⟨⟨(R u15 Z621 15),(R Z4733 u72 72),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1786,Z6298,Z1786,Z1786⟩,⟨Z2774,(R Z7342 u122 122),Z2774,Z2774⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3939,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z5518 u26 26) u90 90) u120 120),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2083,(R Z6711 u122 122),Z2083,Z2083⟩,⟨(R Z3120 u122 122),(R Z7760 u44 44),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4348 u87 87),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1247,(R (R Z5758 u100 100) u120 120),Z1247,Z1247⟩,⟨(R u110 (R Z2395 u106 106) 110),Z6889,(R u110 (R Z2395 u106 106) 110),(R u110 (R Z2395 u106 106) 110)⟩,(R u63 Z3269 63)⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R (R Z4542 u96 96) u120 120),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1504,Z6095,Z1504,Z1504⟩,⟨(R u49 Z2598 49),Z7118,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3505⟩,⟨⟨Z677,(R (R (R Z4821 u26 26) u72 72) u90 90),Z677,Z677⟩,⟨(R (R Z1844 u40 40) u44 44),Z6442,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u63 Z2824 63),Z7450,(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4018 u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z951 84),(R (R (R (R Z5539 u26 26) u90 90) u96 96) u120 120),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u42 Z2146 42),(R Z6747 u122 122),(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R u127 Z3154 127),(R (R Z7811 u44 44) u122 122),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u86 Z290 86),(R (R (R Z4383 u26 26) u90 90) u100 100),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1349,Z5891,Z1349,Z1349⟩,⟨(R (R Z2477 u44 44) u46 46),Z6982,(R (R Z2477 u44 44) u46 46),(R (R Z2477 u44 44) u46 46)⟩,Z3325⟩,⟨⟨(R u79 Z557 79),(R Z4612 u120 120),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6162,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2653,(R Z7151 u122 122),Z2653,Z2653⟩,Z3575⟩,⟨⟨(R u110 Z710 110),(R (R Z4967 u26 26) u90 90),(R u110 Z710 110),(R u110 Z710 110)⟩,⟨Z1919,Z6502,Z1919,Z1919⟩,⟨(R u113 Z2952 113),Z7609,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4088,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1023,(R (R Z5561 u26 26) u90 90),Z1023,Z1023⟩,⟨Z2240,Z6810,Z2240,Z2240⟩,(R Z3201 u46 46)⟩,⟨⟨(R Z375 u40 40),(R (R Z4418 u26 26) u90 90),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1400,Z6006,Z1400,Z1400⟩,⟨(R u113 Z2526 113),(R (R Z7030 u44 44) u122 122),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3392⟩,⟨⟨Z603,Z4696,Z603,Z603⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6227,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2718 49),(R Z7243 u44 44),(R u49 Z2718 49),(R u49 Z2718 49)⟩,Z3632⟩,⟨⟨(R u79 Z742 79),(R (R Z5103 u26 26) u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1957,Z6578,Z1957,Z1957⟩,⟨(R u63 Z3024 63),Z7665,(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3878,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u15 Z768 15),(R (R (R (R Z5428 u26 26) u87 87) u90 90) u120 120),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u104 Z2006 104),(R Z6678 u44 44),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z3089,(R Z7722 u122 122),Z3089,Z3089⟩⟩,⟨⟨(R u1 Z195 1),(R Z4180 u120 120),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u88 (R u86 Z1117 86) 88),Z5678,(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨(R u110 Z2331 110),(R Z6843 u44 44),(R u110 Z2331 110),(R u110 Z2331 110)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u65 Z452 65),(R Z4502 u120 120),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1471,Z6063,Z1471,Z1471⟩,⟨(R u49 Z2550 49),Z7099,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3465⟩,⟨⟨(R u15 Z634 15),(R (R (R Z4754 u26 26) u72 72) u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1791,(R Z6330 u44 44),Z1791,Z1791⟩,⟨(R u86 Z2788 86),Z7351,(R u86 Z2788 86),(R u86 Z2788 86)⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3966,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z5522 u26 26) u90 90) u100 100),(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨(R u42 Z2089 42),Z6720,(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨Z3124,(R Z7767 u122 122),Z3124,Z3124⟩⟩,⟨⟨Z247,(R Z4368 u87 87),Z247,Z247⟩,⟨(R Z1259 u26 26),Z5803,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u110 (R Z2400 u106 106) 110),(R Z6896 u44 44),(R u110 (R Z2400 u106 106) 110),(R u110 (R Z2400 u106 106) 110)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u15 Z519 15),(R Z4556 u100 100),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R Z1522 u22 22) u26 26),Z6106,(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u49 Z2610 49),Z7126,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3521⟩,⟨⟨Z688,(R (R (R Z4825 u26 26) u72 72) u90 90),Z688,Z688⟩,⟨Z1879,Z6453,Z1879,Z1879⟩,⟨Z2870,Z7567,Z2870,Z2870⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4034 u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R (R (R Z5543 u26 26) u90 90) u100 100),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z2189,Z6755,Z2189,Z2189⟩,⟨(R u127 Z3165 127),(R (R Z7836 u44 44) u122 122),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z4398 u26 26) u90 90),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1356,Z5954,Z1356,Z1356⟩,⟨(R u110 (R u104 Z2494 104) 110),Z6992,(R u110 (R u104 Z2494 104) 110),(R u110 (R u104 Z2494 104) 110)⟩,Z3335⟩,⟨⟨Z579,Z4630,Z579,Z579⟩,⟨(R Z1628 u24 24),Z6174,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R Z2669 u20 20),(R Z7165 u44 44),(R Z2669 u20 20),(R Z2669 u20 20)⟩,Z3589⟩,⟨⟨(R u110 Z716 110),(R (R Z4971 u26 26) u90 90),(R u110 Z716 110),(R u110 Z716 110)⟩,⟨Z1924,Z6522,Z1924,Z1924⟩,⟨(R u113 Z2958 113),Z7643,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4120,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1046 u22 22),(R (R Z5573 u26 26) u90 90),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2278,Z6820,Z2278,Z2278⟩,(R u110 Z3217 110)⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4436,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R (R Z1415 u20 20) u26 26),Z6023,(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨(R u113 Z2530 113),Z7041,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3397⟩,⟨⟨Z607,Z4708,Z607,Z607⟩,⟨Z1757,Z6242,Z1757,Z1757⟩,⟨(R u113 Z2732 113),Z7255,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3641⟩,⟨⟨(R u79 Z747 79),(R (R Z5107 u26 26) u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u110 (R u104 Z1961 104) 110),Z6595,(R u110 (R u104 Z1961 104) 110),(R u110 (R u104 Z1961 104) 110)⟩,⟨(R u63 Z3035 63),(R Z7680 u44 44),(R u63 Z3035 63),(R u63 Z3035 63)⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3882,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z810 u72 72) u96 96),(R (R Z5460 u87 87) u96 96),(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨(R u104 Z2013 104),(R (R Z6686 u44 44) u122 122),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R Z3096 u44 44),(R Z7731 u122 122),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u1 Z211 1),(R (R (R Z4313 u26 26) u87 87) u90 90),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u86 Z1127 86),(R (R Z5716 u96 96) u100 100),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R u110 Z2378 110),(R Z6858 u44 44),(R u110 Z2378 110),(R u110 Z2378 110)⟩,(R u127 Z3259 127)⟩,⟨⟨(R u42 Z472 42),Z4511,(R u42 Z472 42),(R u42 Z472 42)⟩,⟨Z1490,Z6071,Z1490,Z1490⟩,⟨(R u113 Z2571 113),Z7108,(R u113 Z2571 113),(R u113 Z2571 113)⟩,Z3491⟩,⟨⟨(R u79 Z648 79),(R (R (R Z4802 u72 72) u87 87) u96 96),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1813 u100 100),(R Z6346 u122 122),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u86 Z2799 86),(R Z7365 u44 44),(R u86 Z2799 86),(R u86 Z2799 86)⟩,Z3688⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z3992 u72 72) u87 87),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u86 (R u84 Z902 84) 86),(R (R Z5530 u26 26) u90 90),(R u86 (R u84 Z902 84) 86),(R u86 (R u84 Z902 84) 86)⟩,⟨Z2109,Z6728,Z2109,Z2109⟩,⟨(R u63 Z3128 63),Z7784,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z262,(R (R Z4374 u26 26) u90 90),Z262,Z262⟩,⟨(R Z1282 u90 90),(R Z5814 u120 120),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6921,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u127 Z3296 127)⟩,⟨⟨(R u79 Z539 79),(R Z4576 u100 100),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1536,Z6126,Z1536,Z1536⟩,⟨(R u113 Z2632 113),Z7134,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3536⟩,⟨⟨(R Z696 u46 46),(R (R Z4855 u72 72) u96 96),(R Z696 u46 46),(R Z696 u46 46)⟩,⟨Z1893,Z6470,Z1893,Z1893⟩,⟨(R (R Z2885 u24 24) u40 40),Z7579,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4046 u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u84 Z1006 84),(R (R (R (R Z5548 u26 26) u90 90) u100 100) u120 120),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z2217,Z6768,Z2217,Z2217⟩,⟨Z3182,(R (R Z7847 u44 44) u122 122),Z3182,Z3182⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z4406 u26 26) u90 90),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1371,Z5966,Z1371,Z1371⟩,⟨(R u49 Z2514 49),(R Z7004 u44 44),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3353⟩,⟨⟨(R Z590 u44 44),(R Z4640 u120 120),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1659,Z6194,Z1659,Z1659⟩,⟨(R u84 Z2688 84),Z7177,(R u84 Z2688 84),(R u84 Z2688 84)⟩,Z3613⟩,⟨⟨(R u15 Z728 15),(R (R (R Z4976 u26 26) u90 90) u120 120),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1943,Z6538,Z1943,Z1943⟩,⟨(R u42 Z2971 42),Z7649,(R u42 Z2971 42),(R u42 Z2971 42)⟩,Z3800⟩⟩,⟨⟨⟨Z150,Z4140,Z150,Z150⟩,⟨(R Z1075 u87 87),(R (R Z5579 u26 26) u90 90),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R Z2291 u106 106),Z6826,(R Z2291 u106 106),(R Z2291 u106 106)⟩,(R u63 Z3232 63)⟩,⟨⟨(R u1 Z420 1),(R Z4460 u120 120),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u84 Z1429 84),Z6031,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u113 Z2535 113),Z7045,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3432⟩,⟨⟨Z612,Z4716,Z612,Z612⟩,⟨(R (R Z1762 u100 100) u106 106),Z6254,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u113 Z2745 113),(R Z7278 u44 44),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3649⟩,⟨⟨(R u79 Z752 79),(R (R (R Z5112 u26 26) u90 90) u120 120),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u110 (R u104 Z1965 104) 110),(R Z6611 u44 44),(R u110 (R u104 Z1965 104) 110),(R u110 (R u104 Z1965 104) 110)⟩,⟨(R u127 Z3050 127),Z7688,(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z3858⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26650 ok26650)
