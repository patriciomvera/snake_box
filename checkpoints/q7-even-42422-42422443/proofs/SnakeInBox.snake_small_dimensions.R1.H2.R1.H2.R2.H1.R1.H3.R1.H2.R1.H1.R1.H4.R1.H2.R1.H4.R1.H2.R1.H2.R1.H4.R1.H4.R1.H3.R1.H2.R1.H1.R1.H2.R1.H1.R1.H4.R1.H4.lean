import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s33466 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3522847) (lf 882786895388868628) (lf 90117)) (node (lf 10805813401) (lf 981891932828155950) (lf 10805813401) (lf 10805813401)) (node (lf 1153027620231151776) (lf 92364211847208) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16577798375) (lf 14966489108) (lf 16577798375) (lf 16577798375))) (node (node (lf 79791760605869319544422404) (lf 3260747) (lf 111061680865316) (lf 79791760605869319544422404)) (node (lf 11342749833) (lf 116561319460942) (lf 11342749833) (lf 11342749833)) (node (lf 51132458688525) (lf 119852807847980) (lf 51132458688525) (lf 51132458688525)) (node (lf 2105581) (lf 1004418178778546244) (lf 2105581) (lf 2105581))) (node (node (lf 10403094675) (lf 3375485) (lf 1098981670956531760) (lf 10403094675)) (node (lf 1369129474381414440) (lf 7084387477402337886232) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 990909030104334484) (lf 7822257256844736544822) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1693423836756623464) (lf 7305649318299359805448) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 14698111123) (lf 878301994170105896) (lf 134153572876356) (lf 14698111123)) (node (lf 16711491737) (lf 981870486714122268) (lf 16711491737) (lf 16711491737)) (node (lf 138553297895580) (lf 117654187327564) (lf 138553297895580) (lf 138553297895580)) (node (lf 2056439) (lf 6936714439023520940044) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1335435) (lf 3326251) (lf 8117477200926966628372) (lf 1335435)) (node (lf 10773348923201055662114) (lf 864793393975787578) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 97926681115941660810297348) (lf 95662343831596) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 108807751456828358694338600) (lf 1099000915631702052) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 10403029131) (lf 3408215) (lf 11140464678) (lf 10403029131)) (node (lf 129205167022219) (lf 1117012567442522202) (lf 129205167022219) (lf 129205167022219)) (node (lf 50033618231379) (lf 1117012562409111596) (lf 50033618231379) (lf 50033618231379)) (node (lf 16846315731) (lf 1004423676739420234) (lf 16846315731) (lf 16846315731))) (node (node (lf 10537312403) (lf 878287699444989976) (lf 14764703792) (lf 10537312403)) (node (lf 2007219) (lf 1134990677303197720) (lf 2007219) (lf 2007219)) (node (lf 999917328870719638) (lf 9150449853951027707962) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16980599027) (lf 93467615510536) (lf 16980599027) (lf 16980599027))) (node (node (lf 85837127663781805736280084) (lf 107214061027372) (lf 120959835799626) (lf 85837127663781805736280084)) (node (lf 138001260044443) (lf 819747494782402600) (lf 138001260044443) (lf 138001260044443)) (node (lf 106994141370981130044981282) (lf 666607518017028104) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8657838145) (lf 8560054939110678544396) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 10000343173) (lf 3326259) (lf 7231889378995314442276) (lf 10000343173)) (node (lf 88859811084653856798556166) (lf 107215269199936) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 47834057990151) (lf 100062001020972) (lf 47834057990151) (lf 47834057990151)) (node (lf 16846266603) (lf 1044940128319766570) (lf 16846266603) (lf 16846266603))) (node (node (lf 81000834017453136196747268) (lf 3514795) (lf 846770192460939306) (lf 81000834017453136196747268)) (node (lf 33538393350181) (lf 6862945483724127797272) (lf 33538393350181) (lf 33538393350181)) (node (lf 133604958691475) (lf 864786791067549742) (lf 133604958691475) (lf 133604958691475)) (node (lf 139104933028069) (lf 15839518828) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10268893319) (lf 981891931351760920) (lf 120958225186866) (lf 10268893319)) (node (lf 16443023509) (lf 864776894657429532) (lf 16443023509) (lf 16443023509)) (node (lf 9224371956933029675162) (lf 105559559340096) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727329235005) (lf 8560136001704948105224) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 8117414157133615939732) (lf 13086867500) (lf 134156257230956) (lf 8117414157133615939732)) (node (lf 68723570745373) (lf 783718699374067752) (lf 68723570745373) (lf 68723570745373)) (node (lf 8929278100447367282850) (lf 1062954524547579912) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326211) (lf 8707709956493916209164) (lf 3326211) (lf 3326211)))) (node (node (node (lf 9597689991) (lf 3375425) (lf 1098968476816900132) (lf 9597689991)) (node (lf 26940786663461) (lf 13086851144) (lf 26940786663461) (lf 26940786663461)) (node (lf 50033081294923) (lf 963875879145439276) (lf 50033081294923) (lf 50033081294923)) (node (lf 110016824868412175078228012) (lf 1004406082942500914) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 1171597) (lf 3178869) (lf 8707773023381373927466) (lf 1171597)) (node (lf 25841409253391) (lf 83569326522392) (lf 25841409253391) (lf 25841409253391)) (node (lf 64327672045589) (lf 95663954690094) (lf 64327672045589) (lf 64327672045589)) (node (lf 7986667575) (lf 6272559592575707807752) (lf 7986667575) (lf 7986667575))) (node (node (lf 10268893321) (lf 107212853280796) (lf 120958896275516) (lf 10268893321)) (node (lf 1499305) (lf 7084369465202851627036) (lf 1499305) (lf 1499305)) (node (lf 53332555767837) (lf 5235114056) (lf 53332555767837) (lf 53332555767837)) (node (lf 139104127525053) (lf 129751499767816) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1269903) (lf 138551552344108) (lf 1269903) (lf 1269903)) (node (lf 516155) (lf 864783492264230952) (lf 516155) (lf 516155)) (node (lf 16443613413) (lf 12818939916) (lf 16443613413) (lf 16443613413)) (node (lf 3277079) (lf 129751768203276) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 155659) (lf 3260709) (lf 1044916484390125588) (lf 155659)) (node (lf 12953329817) (lf 1116999921649516590) (lf 12953329817) (lf 12953329817)) (node (lf 614467) (lf 954855485617061928) (lf 614467) (lf 614467)) (node (lf 16040911015) (lf 105014366699556) (lf 16040911015) (lf 16040911015))) (node (node (lf 11342520453) (lf 3457357) (lf 120957285662756) (lf 11342520453)) (node (lf 1044928033423917192) (lf 136352529055822) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 59928551661581) (lf 117653516173356) (lf 59928551661581) (lf 59928551661581)) (node (lf 8255348851) (lf 1044942878508122180) (lf 8255348851) (lf 8255348851))) (node (node (lf 14161207443) (lf 3506557) (lf 1044942872669356080) (lf 14161207443)) (node (lf 11289920815357227327522) (lf 7822284261949826400280) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 1098999269653250196) (lf 9298023804341949300790) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 141303956283625) (lf 8560027915313891016712) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 8043618171440365453450) (lf 92369916067880) (lf 9003074065242245660740) (lf 8043618171440365453450)) (node (lf 33539064487963) (lf 954848888547278876) (lf 33539064487963) (lf 33539064487963)) (node (lf 778327) (lf 1135026961187029068) (lf 778327) (lf 778327)) (node (lf 2023663) (lf 8117306059743079727116) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1089541) (lf 3359023) (lf 120956211920916) (lf 1089541)) (node (lf 11342749829) (lf 102265520750650) (lf 11342749829) (lf 11342749829)) (node (lf 116561454579844) (lf 981880382318559276) (lf 116561454579844) (lf 116561454579844)) (node (lf 15638241449) (lf 105014769352746) (lf 15638241449) (lf 15638241449))) (node (node (lf 13624270987) (lf 3359067) (lf 6936777503711955402790) (lf 13624270987)) (node (lf 1053944578863022218) (lf 138551552344160) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 50033483997203) (lf 1135043453861691436) (lf 50033483997203) (lf 50033483997203)) (node (lf 2007157) (lf 14094426194) (lf 2007157) (lf 2007157))) (node (node (lf 10537312389) (lf 783715955561054232) (lf 1062970465587003440) (lf 10537312389)) (node (lf 12013838485) (lf 6715371533333206204444) (lf 12013838485) (lf 12013838485)) (node (lf 1794139) (lf 1135009369000837178) (lf 1794139) (lf 1794139)) (node (lf 16846315739) (lf 801715503818473480) (lf 16846315739) (lf 16846315739))) (node (node (lf 86322065875085) (lf 102265520603180) (lf 8707854105766852788298) (lf 86322065875085)) (node (lf 9224227824150619963546) (lf 92364077367336) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1876163) (lf 105012487651336) (lf 1876163) (lf 1876163)) (node (lf 2105593) (lf 846753699786522636) (lf 2105593) (lf 2105593)))) (node (node (node (lf 11074117765) (lf 3473719) (lf 8560054952304818077732) (lf 11074117765)) (node (lf 127005338443943) (lf 107215269249088) (lf 127005338443943) (lf 127005338443943)) (node (lf 126458200121538) (lf 102259413696556) (lf 126458200121538) (lf 126458200121538)) (node (lf 16040943787) (lf 103360468844592) (lf 16040943787) (lf 16040943787))) (node (node (lf 85771370446980) (lf 3260771) (lf 990885382684278826) (lf 85771370446980)) (node (lf 59927477755949) (lf 9150341748868272947224) (lf 59927477755949) (lf 59927477755949)) (node (lf 8929188018558074372242) (lf 8043645202929371578414) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104664461525) (lf 1099000919389798492) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14429642899) (lf 1135014318682636312) (lf 7453367414664683094076) (lf 14429642899)) (node (lf 65424633258023) (lf 954848888547016732) (lf 65424633258023) (lf 65424633258023)) (node (lf 53332555817045) (lf 1116998268757852224) (lf 53332555817045) (lf 53332555817045)) (node (lf 114852675792889672121417788) (lf 107761266884616) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 270363) (lf 117660831105068) (lf 270363) (lf 270363)) (node (lf 106115557187741) (lf 9150368779262130241576) (lf 106115557187741) (lf 106115557187741)) (node (lf 7047258181) (lf 860277698176778252) (lf 7047258181) (lf 7047258181)) (node (lf 3178761) (lf 8707745985290935238668) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11208351879) (lf 3522881) (lf 103365099356196) (lf 11208351879)) (node (lf 57727649128487) (lf 119859854393416) (lf 57727649128487) (lf 57727649128487)) (node (lf 58829979607051) (lf 1135012667535654956) (lf 58829979607051) (lf 58829979607051)) (node (lf 1957999) (lf 1062972119552196658) (lf 1957999) (lf 1957999))) (node (node (lf 1319053) (lf 3342709) (lf 8707854088174666743850) (lf 1319053)) (node (lf 91277957943849737030778894) (lf 6862972505321892069400) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12544308438262509764628) (lf 954858784957300782) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16712130743) (lf 7231790284410349322248) (lf 16712130743) (lf 16712130743))) (node (node (lf 1946378259) (lf 963877533110681628) (lf 8707854098070271393852) (lf 1946378259)) (node (lf 16711688375) (lf 837755299040804892) (lf 16711688375) (lf 16711688375)) (node (lf 68725718556749) (lf 136347495530568) (lf 68725718556749) (lf 68725718556749)) (node (lf 9445872513899808129212) (lf 6051198665889813790732) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1564823) (lf 878304193596047406) (lf 1564823) (lf 1564823)) (node (lf 1564859) (lf 7896071247040891846696) (lf 1564859) (lf 1564859)) (node (lf 16443547813) (lf 1062954524816015372) (lf 16443547813) (lf 16443547813)) (node (lf 3490073) (lf 9003074034455920082956) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1204357) (lf 3211559) (lf 103364025614356) (lf 1204357)) (node (lf 352291) (lf 107214598144054) (lf 352291) (lf 352291)) (node (lf 1663171) (lf 9298113868637915480104) (lf 1663171) (lf 1663171)) (node (lf 9076870068535266164902) (lf 882810541331480612) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 2885787659) (lf 3457359) (lf 8707854084876131860516) (lf 2885787659)) (node (lf 58827831877675) (lf 981901280086278228) (lf 58827831877675) (lf 58827831877675)) (node (lf 12249124504285601153036) (lf 963886874261880876) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 8255332403) (lf 945864786217418822) (lf 8255332403) (lf 8255332403))) (node (node (lf 7748434236364146507923) (lf 3408255) (lf 1062958370958917680) (lf 7748434236364146507923)) (node (lf 16308953267) (lf 9150449835259330035736) (lf 16308953267) (lf 16308953267)) (node (lf 12618104422856248672278) (lf 1116992771199664182) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2056315) (lf 6936723444023752441864) (lf 2056315) (lf 2056315))) (node (node (lf 18143888187405) (lf 954870334661230632) (lf 120959567364166) (lf 18143888187405)) (node (lf 67623924949035) (lf 1134992876326453276) (lf 67623924949035) (lf 67623924949035)) (node (lf 1585337444088922204) (lf 981901273442500692) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 1958079) (lf 6936723446222775697420) (lf 1958079) (lf 1958079)))) (node (node (node (lf 4630585349) (lf 3522863) (lf 9003001981259928535060) (lf 4630585349)) (node (lf 30239724216359) (lf 954870335869190202) (lf 30239724216359) (lf 30239724216359)) (node (lf 1630279) (lf 837769590141796396) (lf 1630279) (lf 1630279)) (node (lf 7315742795) (lf 1004406082405629994) (lf 7315742795) (lf 7315742795))) (node (node (lf 7453250302387237781643) (lf 3490139) (lf 8707709970787567370278) (lf 7453250302387237781643)) (node (lf 26941055131661) (lf 702645107706527768) (lf 26941055131661) (lf 26941055131661)) (node (lf 102158438002440724053245970) (lf 9297978763947629002798) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13724936103172250681444) (lf 1098993770618060882) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1677910035) (lf 864780748853870616) (lf 103366038880306) (lf 1677910035)) (node (lf 1548437) (lf 7822176177757792567324) (lf 1548437) (lf 1548437)) (node (lf 104575551798932480008470554) (lf 954868679756546112) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16846119099) (lf 1044909887320358920) (lf 16846119099) (lf 16846119099))) (node (node (lf 121508719730843) (lf 105557613084716) (lf 127557442535506) (lf 121508719730843)) (node (lf 35738222026781) (lf 981877083783659560) (lf 35738222026781) (lf 35738222026781)) (node (lf 1892547) (lf 1004410478170505224) (lf 1892547) (lf 1892547)) (node (lf 3195139) (lf 990868890009862156) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221798021) (lf 3391803) (lf 846766893926055972) (lf 13221798021)) (node (lf 127005875364007) (lf 981891934036115520) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729259987013) (lf 963872580610506796) (lf 57729259987013) (lf 57729259987013)) (node (lf 9224444023324234301610) (lf 122609103093808) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5301723143) (lf 3211625) (lf 7231970447087142141994) (lf 5301723143)) (node (lf 59926403915789) (lf 837753097467297816) (lf 59926403915789) (lf 59926403915789)) (node (lf 51132995625029) (lf 95662612480046) (lf 51132995625029) (lf 51132995625029)) (node (lf 9298276040563618513108) (lf 6272523563778688778248) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 7896026202252887867526) (lf 107212853051420) (lf 7453376421863937851452) (lf 7896026202252887867526)) (node (lf 11437512784544503480342) (lf 1116978477548273692) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 51133398294605) (lf 8043744292016778559552) (lf 51133398294605) (lf 51133398294605)) (node (lf 139105067180221) (lf 108860778528776) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 516119) (lf 10939531308) (lf 516119) (lf 516119)) (node (lf 139100906021021) (lf 9150404808059149271080) (lf 139100906021021) (lf 139100906021021)) (node (lf 7315693605) (lf 860290892316508172) (lf 7315693605) (lf 7315693605)) (node (lf 3244301) (lf 7748542315054057996300) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13356032135) (lf 3227973) (lf 107763145932836) (lf 13356032135)) (node (lf 57727112224777) (lf 13086867532) (lf 57727112224777) (lf 57727112224777)) (node (lf 128657491845314) (lf 117653516124204) (lf 128657491845314) (lf 128657491845314)) (node (lf 1958123) (lf 1004418178241675324) (lf 1958123) (lf 1958123))) (node (node (lf 1543675923) (lf 3424633) (lf 1044932977064558640) (lf 1543675923)) (node (lf 1071961176664260774) (lf 783709903281045528) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 134704470319301) (lf 963865984212058158) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577781943) (lf 81372987424776) (lf 16577781943) (lf 16577781943))) (node (node (lf 6107127827) (lf 1134996726765027356) (lf 111063828348996) (lf 6107127827)) (node (lf 1581225) (lf 864776895597117468) (lf 1581225) (lf 1581225)) (node (lf 139103053766869) (lf 1135023662652096584) (lf 139103053766869) (lf 139103053766869)) (node (lf 1007735) (lf 6936642381429482881036) (lf 1007735) (lf 1007735))) (node (node (lf 8191210140627507527822) (lf 107214061240366) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 35738221944865) (lf 9298023796645367906344) (lf 35738221944865) (lf 35738221944865)) (node (lf 7449944167) (lf 860280997248581652) (lf 7449944167) (lf 7449944167)) (node (lf 3391773) (lf 8117306064141126238228) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1204359) (lf 3162411) (lf 8117450179329202356244) (lf 1204359)) (node (lf 1400995) (lf 981891933365026870) (lf 1400995) (lf 1400995)) (node (lf 55531042086981) (lf 9298275998224501112872) (lf 55531042086981) (lf 55531042086981)) (node (lf 66527500738633) (lf 12819136548) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 2885902347) (lf 3293523) (lf 93469628776486) (lf 2885902347)) (node (lf 90068884478223274941366282) (lf 981902379597906006) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12322920488879339946054) (lf 117654187327532) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16443662547) (lf 1098987173548294214) (lf 16443662547) (lf 16443662547))) (node (node (lf 46731190542357) (lf 3539327) (lf 1044946171204288560) (lf 46731190542357)) (node (lf 8929061901273685835922) (lf 83569326751768) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 118211661586583) (lf 864793388271534138) (lf 118211661586583) (lf 118211661586583)) (node (lf 8255332443) (lf 6567806576947399835656) (lf 8255332443) (lf 8255332443))) (node (node (lf 51129237020685) (lf 1116999921246863400) (lf 115462277578826) (lf 51129237020685)) (node (lf 103916399583387) (lf 8043744272225569259548) (lf 103916399583387) (lf 103916399583387)) (node (lf 876645) (lf 134153237332063) (lf 876645) (lf 876645)) (node (lf 8658067553) (lf 7305676342096147333132) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 2483200005) (lf 3162419) (lf 91270471270436) (lf 2483200005)) (node (lf 30239724199943) (lf 107214866743354) (lf 30239724199943) (lf 30239724199943)) (node (lf 56630687899719) (lf 100060793061420) (lf 56630687899719) (lf 56630687899719)) (node (lf 8255266891) (lf 1004418177033715754) (lf 8255266891) (lf 8255266891))) (node (node (lf 42334217805837) (lf 3408225) (lf 8560172046994641551398) (lf 42334217805837)) (node (lf 59926403964965) (lf 702645111196188696) (lf 59926403964965) (lf 59926403964965)) (node (lf 133605092925651) (lf 837765194645454894) (lf 133605092925651) (lf 133605092925651)) (node (lf 136905641320661) (lf 15570821224) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 5838659591) (lf 107212584894488) (lf 8117477217419641045042) (lf 5838659591)) (node (lf 2007189) (lf 9297915703657241051164) (lf 2007189) (lf 2007189)) (node (lf 121510733439179) (lf 1135012667535720512) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727732084797) (lf 97865662087176) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 121508719730837) (lf 13086818348) (lf 129757136912476) (lf 121508719730837)) (node (lf 68723570860061) (lf 6862972514117985091624) (lf 68723570860061) (lf 68723570860061)) (node (lf 1925283) (lf 12818907144) (lf 1925283) (lf 1925283)) (node (lf 3260675) (lf 7305757406889440149516) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4764803079) (lf 3178813) (lf 11006246948) (lf 4764803079)) (node (lf 8486285992611741450374) (lf 1116999922857476160) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1477220814650114056) (lf 105557948629036) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 68726792429645) (lf 1826864) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 1433743) (lf 3244397) (lf 8707709972986590625834) (lf 1433743)) (node (lf 90673421238059478307602444) (lf 83568118562840) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 46734814781461) (lf 95663954657326) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121147479) (lf 76974940848136) (lf 8121147479) (lf 8121147479))) (node (node (lf 1261025489527685140) (lf 837759151358033948) (lf 8117477222917199183932) (lf 1261025489527685140)) (node (lf 16577388695) (lf 7084333436405832597532) (lf 16577388695) (lf 16577388695)) (node (lf 51133398229021) (lf 9298140903429819285568) (lf 51133398229021) (lf 51133398229021)) (node (lf 141304224522429) (lf 115457848393736) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1319055) (lf 136350381572140) (lf 1319055) (lf 1319055)) (node (lf 16980091037) (lf 7822257249148155150376) (lf 16980091037) (lf 16980091037)) (node (lf 15906709733) (lf 909832137485139980) (lf 15906709733) (lf 15906709733)) (node (lf 3178773) (lf 9002920912068589207564) (lf 3178773) (lf 3178773)))) (node (node (node (lf 22541666164741) (lf 3162439) (lf 9002893903664964468772) (lf 22541666164741)) (node (lf 128104447402149) (lf 13087014988) (lf 128104447402149) (lf 128104447402149)) (node (lf 51132458688581) (lf 138546787188780) (lf 51132458688581) (lf 51132458688581)) (node (lf 16040911023) (lf 1044940129527726140) (lf 16040911023) (lf 16040911023))) (node (node (lf 3422773267) (lf 3539321) (lf 909830483788398640) (lf 3422773267)) (node (lf 35737416622125) (lf 783709904489005080) (lf 35737416622125) (lf 35737416622125)) (node (lf 121510330671253) (lf 1116988373153349678) (lf 121510330671253) (lf 121510330671253)) (node (lf 66528440393833) (lf 6125057697579801018376) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10537361547) (lf 92363473387560) (lf 115461874925636) (lf 10537361547)) (node (lf 2039977) (lf 864776896805077020) (lf 2039977) (lf 2039977)) (node (lf 138553297944788) (lf 981901273039798348) (lf 138553297944788) (lf 138553297944788)) (node (lf 2105591) (lf 8707529812508821061644) (lf 2105591) (lf 2105591))) (node (node (lf 6509830173) (lf 107214061289518) (lf 6509830173) (lf 6509830173)) (node (lf 11806492703664705601568) (lf 981877083783888936) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7986798663) (lf 1004410478975811604) (lf 7986798663) (lf 7986798663)) (node (lf 3359007) (lf 93468420816916) (lf 3359007) (lf 3359007)))))) (node (node (node (node (node (lf 155653) (lf 3178789) (lf 909808493555744788) (lf 155653)) (node (lf 1319069) (lf 95668451147822) (lf 1319069) (lf 1319069)) (node (lf 1597507) (lf 981877083783921704) (lf 1597507) (lf 1597507)) (node (lf 15638257863) (lf 1062954525352886292) (lf 15638257863) (lf 15638257863))) (node (node (lf 10268778631) (lf 3293515) (lf 8117477209723059650596) (lf 10268778631)) (node (lf 15637749925) (lf 117660831105102) (lf 15637749925) (lf 15637749925)) (node (lf 59928551710733) (lf 6443073580) (lf 59928551710733) (lf 59928551710733)) (node (lf 2105577) (lf 13154902084) (lf 2105577) (lf 2105577))) (node (node (lf 12013707411) (lf 3391869) (lf 909834881834975280) (lf 12013707411)) (node (lf 1466419) (lf 864774696171208728) (lf 1466419) (lf 1466419)) (node (lf 1098999269653364884) (lf 864791188845625398) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1693423836756607080) (lf 7453223270889304653832) (lf 1693423836756607080) (lf 1693423836756607080))) (node (node (lf 12550627467) (lf 837761900606865448) (lf 8707854102468317904964) (lf 12550627467)) (node (lf 1116998272919339160) (lf 85768350007324) (lf 1116998272919339160) (lf 1116998272919339160)) (node (lf 1826911) (lf 1135024762163740748) (lf 1826911) (lf 1826911)) (node (lf 2056431) (lf 7231862344203410636812) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1597579) (lf 3391789) (lf 8707773011286746021908) (lf 1597579)) (node (lf 88255274378863047984037892) (lf 878307492936286266) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 97926681115943859833552900) (lf 95662612267052) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16712016103) (lf 1004410480183771174) (lf 16712016103) (lf 16712016103))) (node (node (lf 11476770955) (lf 3424599) (lf 1044926379994775590) (lf 11476770955)) (node (lf 837765199679471754) (lf 1135026963804553306) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 63227757764691) (lf 1135026961187029036) (lf 63227757764691) (lf 63227757764691)) (node (lf 16846315699) (lf 1062960575552520266) (lf 16846315699) (lf 16846315699))) (node (node (lf 10537345173) (lf 878294296514854936) (lf 15570108464) (lf 10537345173)) (node (lf 12685041829) (lf 1116976278525444120) (lf 12685041829) (lf 12685041829)) (node (lf 1108007568553951382) (lf 9298023806540972556346) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980599019) (lf 8117333079141820743688) (lf 16980599019) (lf 16980599019))) (node (node (lf 85837127663781805736280076) (lf 100066497314860) (lf 127556905664586) (lf 85837127663781805736280076)) (node (lf 7010609527555859234970) (lf 837761893560320040) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1892581) (lf 1004384089891045384) (lf 1892581) (lf 1892581)) (node (lf 17249050873) (lf 8707628891700623392780) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 11074084997) (lf 3359031) (lf 7305676355290286866468) (lf 11074084997)) (node (lf 88859811120682653817520134) (lf 105564055633984) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 56630687883271) (lf 1116992771199516716) (lf 56630687883271) (lf 56630687883271)) (node (lf 15906726091) (lf 1098983323848310826) (lf 15906726091) (lf 15906726091))) (node (node (lf 9887797121271134789636) (lf 3539297) (lf 882798990016774186) (lf 9887797121271134789636)) (node (lf 26941055082509) (lf 7084306412609045069848) (lf 26941055082509) (lf 26941055082509)) (node (lf 133605361377491) (lf 864786791201767470) (lf 133605361377491) (lf 133605361377491)) (node (lf 16980582645) (lf 16376127604) (lf 16980582645) (lf 16980582645))) (node (node (lf 12282175639) (lf 107212585041944) (lf 127555295051826) (lf 12282175639)) (node (lf 1098981675118133396) (lf 85766739165212) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 9224371956933029609626) (lf 1116998268757835840) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68726792364093) (lf 8707709954294892953608) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 8117414157133615939724) (lf 116559171977260) (lf 9003074078436385194076) (lf 8117414157133615939724)) (node (lf 11658900736126696767532) (lf 7822203205952626606120) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 1876069) (lf 1098983321566609416) (lf 1876069) (lf 1876069)) (node (lf 3350935) (lf 7453367388276404027404) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10134560903) (lf 3408193) (lf 7305712384087305895972) (lf 10134560903)) (node (lf 22542605918217) (lf 13086867528) (lf 22542605918217) (lf 22542605918217)) (node (lf 58829174317131) (lf 981890277923356716) (lf 58829174317131) (lf 58829174317131)) (node (lf 16980484331) (lf 1004410480989077554) (lf 16980484331) (lf 16980484331))) (node (node (lf 1171593) (lf 3195253) (lf 120957688315946) (lf 1171593)) (node (lf 61026049810471) (lf 1116976278525018136) (lf 61026049810471) (lf 61026049810471)) (node (lf 64327135043605) (lf 1116988373153185838) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712130803) (lf 666607514862911496) (lf 16712130803) (lf 16712130803))) (node (node (lf 10268876937) (lf 107212853313564) (lf 127555966140476) (lf 10268876937)) (node (lf 1499289) (lf 9297978754052024352796) (lf 1499289) (lf 1499289)) (node (lf 68725987057741) (lf 116553870311496) (lf 68725987057741) (lf 68725987057741)) (node (lf 9445872513900345131228) (lf 134149546344456) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1564827) (lf 819750800632234030) (lf 1564827) (lf 1564827)) (node (lf 516151) (lf 864783492532666408) (lf 516151) (lf 516151)) (node (lf 15906676933) (lf 14966423564) (lf 15906676933) (lf 15906676933)) (node (lf 3375385) (lf 134149814779916) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309861) (lf 1098959680723877908) (lf 77978150488493595035746308)) (node (lf 1581217) (lf 1135002774548742190) (lf 1581217) (lf 1581217)) (node (lf 680003) (lf 92365419823144) (lf 680003) (lf 680003)) (node (lf 16577781959) (lf 122606552743972) (lf 16577781959) (lf 16577781959))) (node (node (lf 11342651529) (lf 3359055) (lf 127554355527716) (lf 11342651529)) (node (lf 1400875) (lf 138549404860494) (lf 1400875) (lf 1400875)) (node (lf 59929625468941) (lf 6443089964) (lf 59929625468941) (lf 59929625468941)) (node (lf 7852679251) (lf 1062972120760156228) (lf 7852679251) (lf 7852679251))) (node (node (lf 12013756563) (lf 3539325) (lf 1062957271447273520) (lf 12013756563)) (node (lf 11289920813158002606098) (lf 7896071238244798824472) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1761367) (lf 100060658991158) (lf 1761367) (lf 1761367)) (node (lf 16712114409) (lf 8707601867903835865096) (lf 16712114409) (lf 16712114409))) (node (node (lf 1286173) (lf 107213658587176) (lf 111063962566726) (lf 1286173)) (node (lf 67624059232307) (lf 963856087936237596) (lf 67624059232307) (lf 67624059232307)) (node (lf 778319) (lf 136347495694412) (lf 778319) (lf 778319)) (node (lf 2023647) (lf 8560027917512914272268) (lf 2023647) (lf 2023647)))) (node (node (node (lf 872488965) (lf 3440943) (lf 127553281785876) (lf 872488965)) (node (lf 15369314469) (lf 107214866579514) (lf 15369314469) (lf 15369314469)) (node (lf 125357547602052) (lf 95663954444332) (lf 125357547602052) (lf 125357547602052)) (node (lf 16712016041) (lf 122606955397162) (lf 16712016041) (lf 16712016041))) (node (node (lf 11476885643) (lf 3391835) (lf 97867675353126) (lf 11476885643)) (node (lf 8633913991695749628042) (lf 1135043456478969976) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 63227623530515) (lf 7084369475098456277038) (lf 63227623530515) (lf 63227623530515)) (node (lf 68727597867123) (lf 14966997074) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 14295474325) (lf 878297595049787416) (lf 1098999263142838320) (lf 14295474325)) (node (lf 16443138213) (lf 6862945485923151052828) (lf 16443138213) (lf 16443138213)) (node (lf 51133398278219) (lf 102261024456762) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846315707) (lf 846751500763267080) (lf 16846315707) (lf 16846315707))) (node (node (lf 121506572230805) (lf 107214866432044) (lf 9003002010946742485066) (lf 121506572230805)) (node (lf 9224227823600260169882) (lf 92364211585064) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1876131) (lf 860285394489851912) (lf 1876131) (lf 1876131)) (node (lf 2105537) (lf 882782497342357516) (lf 2105537) (lf 2105537)))) (node (node (node (lf 13221601413) (lf 3506487) (lf 8707628904894762926116) (lf 13221601413)) (node (lf 127005875314855) (lf 954870336271843392) (lf 127005875314855) (lf 127005875314855)) (node (lf 117661100425350) (lf 102259682132012) (lf 117661100425350) (lf 117661100425350)) (node (lf 16846250187) (lf 122608163455024) (lf 16846250187) (lf 16846250187))) (node (node (lf 1171471) (lf 3309923) (lf 1044928579018031146) (lf 1171471)) (node (lf 59926672416781) (lf 9297915701458217795608) (lf 59926672416781) (lf 59926672416781)) (node (lf 8929206032956583854226) (lf 864786792409727022) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16980549861) (lf 1099008064269221996) (lf 16980549861) (lf 16980549861))) (node (node (lf 12282159239) (lf 756694358065217564) (lf 107764756545596) (lf 12282159239)) (node (lf 11437260579116744491030) (lf 963856087935975452) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 53332555817037) (lf 1135012667535769664) (lf 53332555817037) (lf 53332555817037)) (node (lf 114852675792886373586534460) (lf 8560172030501967134728) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 270359) (lf 119857706909740) (lf 270359) (lf 270359)) (node (lf 139101174472891) (lf 9297942731852075089960) (lf 139101174472891) (lf 139101174472891)) (node (lf 7047258149) (lf 860280996711710732) (lf 7047258149) (lf 7047258149)) (node (lf 3211529) (lf 9002893890470824935436) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13355835527) (lf 3547567) (lf 8707709969688055742500) (lf 13355835527)) (node (lf 57727112241161) (lf 13087014984) (lf 57727112241161) (lf 57727112241161)) (node (lf 99740291179273090748661770) (lf 5100863532) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449960495) (lf 882810542942093372) (lf 7449960495) (lf 7449960495))) (node (node (lf 1319049) (lf 3252619) (lf 8707908131370195288106) (lf 1319049)) (node (lf 96218744414351) (lf 7084333434206809341976) (lf 96218744414351) (lf 96218744414351)) (node (lf 121510330785989) (lf 9150539919346505515054) (lf 121510330785989) (lf 121510330785989)) (node (lf 16577880279) (lf 7305577260705321746440) (lf 16577880279) (lf 16577880279))) (node (node (lf 1946378251) (lf 981891931620196380) (lf 8707908141265799938108) (lf 1946378251)) (node (lf 12282306713) (lf 9150422815860589019164) (lf 12282306713) (lf 12282306713)) (node (lf 51132995575837) (lf 138546787221576) (lf 51132995575837) (lf 51132995575837)) (node (lf 9445872510601273245884) (lf 6272559594774731063308) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1826967) (lf 864786796906020910) (lf 1826967) (lf 1826967)) (node (lf 1564855) (lf 8043645199630836695080) (lf 1564855) (lf 1564855)) (node (lf 15369543845) (lf 1062972117002059788) (lf 15369543845) (lf 15369543845)) (node (lf 3522841) (lf 6272631656766815633428) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1335429) (lf 3227943) (lf 8117414150532183326740) (lf 1335429)) (node (lf 417827) (lf 107214598160438) (lf 417827) (lf 417827)) (node (lf 1728707) (lf 9298140890235679752232) (lf 1728707) (lf 1728707)) (node (lf 1908841) (lf 1004410480049553444) (lf 1908841) (lf 1908841))) (node (node (lf 5033271307) (lf 3490127) (lf 8707908128071660404772) (lf 5033271307)) (node (lf 32438747488267) (lf 116561319559252) (lf 32438747488267) (lf 32438747488267)) (node (lf 12249124504285601103884) (lf 116554675683372) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 7718199347) (lf 13289119814) (lf 7718199347) (lf 7718199347))) (node (node (lf 1220629) (lf 3441023) (lf 945866977925742640) (lf 1220629)) (node (lf 16308986035) (lf 9298023787849274884120) (lf 16308986035) (lf 16308986035)) (node (lf 12618104422856248573974) (lf 100062001201206) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8389615723) (lf 91268592222216) (lf 8389615723) (lf 8389615723))) (node (node (lf 33537319477261) (lf 963877533915988008) (lf 127556637229126) (lf 33537319477261)) (node (lf 94905178124558541550665754) (lf 8043735265026314502172) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1585320401457348640) (lf 12818571312) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 9445859000902036996286) (lf 765688905688498188) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1409392645) (lf 3178801) (lf 747687701318516772) (lf 1409392645)) (node (lf 30239321546759) (lf 981886984287633466) (lf 30239321546759) (lf 30239321546759)) (node (lf 47834058006599) (lf 864791188308672556) (lf 47834058006599) (lf 47834058006599)) (node (lf 7315742763) (lf 882810541734133802) (lf 7315742763) (lf 7315742763))) (node (node (lf 1155085) (lf 3539291) (lf 9002857875967457067046) (lf 1155085)) (node (lf 59926672416811) (lf 6420169582758764707864) (lf 59926672416811) (lf 59926672416811)) (node (lf 102158438020455122562727954) (lf 7084387489496965791790) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 13724918087124272316500) (lf 1099000918718709842) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1677910023) (lf 878307490654584856) (lf 107764085456946) (lf 1677910023)) (node (lf 2007229) (lf 7895963154052764991516) (lf 2007229) (lf 2007229)) (node (lf 104576584825608357357961242) (lf 963875879145504832) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9298289549712696230074) (lf 1062924286098276360) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 121506840682645) (lf 107215269134380) (lf 134154512400466) (lf 121506840682645)) (node (lf 68723839311931) (lf 92365419544616) (lf 68723839311931) (lf 68723839311931)) (node (lf 1892515) (lf 891817738707189768) (lf 1892515) (lf 1892515)) (node (lf 3219847) (lf 1044912086343614476) (lf 3219847) (lf 3219847)))) (node (node (node (lf 7231862348606289805445) (lf 3440955) (lf 882795691481890852) (lf 7231862348606289805445)) (node (lf 127005875298439) (lf 105564055797824) (lf 127005875298439) (lf 127005875298439)) (node (lf 40136939708425) (lf 102261024309292) (lf 40136939708425) (lf 40136939708425)) (node (lf 1941613) (lf 115461539381296) (lf 1941613) (lf 1941613))) (node (node (lf 5301985295) (lf 3309929) (lf 7305757423382114566186) (lf 5301985295)) (node (lf 59927477723149) (lf 864774695634173976) (lf 59927477723149) (lf 59927477723149)) (node (lf 64327672045651) (lf 95662746697774) (lf 64327672045651) (lf 64327672045651)) (node (lf 2023543) (lf 6936606350433440595976) (lf 2023543) (lf 2023543))) (node (node (lf 1253401) (lf 783715955829489692) (lf 108864268189756) (lf 1253401)) (node (lf 12282388647) (lf 1134992876326191132) (lf 12282388647) (lf 12282388647)) (node (lf 68725718605909) (lf 9150548936441364922432) (lf 68725718605909) (lf 68725718605909)) (node (lf 139105067049149) (lf 8707754990291166740488) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 86441664369572614215221262) (lf 6442999852) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12953559197) (lf 9297978760649094119464) (lf 12953559197) (lf 12953559197)) (node (lf 7852564549) (lf 882810539720867852) (lf 7852564549) (lf 7852564549)) (node (lf 3260685) (lf 111060070252556) (lf 3260685) (lf 3260685)))) (node (node (node (lf 7305658333200028598407) (lf 3260741) (lf 8117450188125295378468) (lf 7305658333200028598407)) (node (lf 57727649128457) (lf 116561319460940) (lf 57727649128457) (lf 57727649128457)) (node (lf 119860392116362) (lf 119852807815212) (lf 119860392116362) (lf 119860392116362)) (node (lf 1958119) (lf 12819333180) (lf 1958119) (lf 1958119))) (node (node (lf 1812111379) (lf 3449251) (lf 1062947375842476080) (lf 1812111379)) (node (lf 1071961176664260750) (lf 7822203197156533583896) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 117112149942421) (lf 981880382721572910) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577650871) (lf 8117233999950018412552) (lf 16577650871) (lf 16577650871))) (node (node (lf 6107389979) (lf 1135014318951071772) (lf 8117477227315245695044) (lf 6107389979)) (node (lf 1581209) (lf 7822284264148849655836) (lf 1581209) (lf 1581209)) (node (lf 121510733455517) (lf 119853210615880) (lf 121510733455517) (lf 121510733455517)) (node (lf 1007727) (lf 7305577262904345001996) (lf 1007727) (lf 1007727))) (node (node (lf 1318945) (lf 95668450983982) (lf 1318945) (lf 1318945)) (node (lf 70922862567473) (lf 92364077596712) (lf 70922862567473) (lf 70922862567473)) (node (lf 7047274567) (lf 105013292957716) (lf 7047274567) (lf 7047274567)) (node (lf 3440925) (lf 8707601874500905631764) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1335431) (lf 3244331) (lf 108861583835156) (lf 1335431)) (node (lf 1466531) (lf 107214598307894) (lf 1466531) (lf 1466531)) (node (lf 46734412128261) (lf 819750793317302316) (lf 46734412128261) (lf 46734412128261)) (node (lf 66527500738601) (lf 14966620196) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 5033385995) (lf 3342675) (lf 8707628905994274553894) (lf 5033385995)) (node (lf 90068884532266470469812234) (lf 117660831187030) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 12322920488879339945998) (lf 1117010363385823276) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16443662515) (lf 1004418179181199434) (lf 16443662515) (lf 16443662515))) (node (node (lf 10182728842672787832836) (lf 107212584542232) (lf 1062960569982206000) (lf 10182728842672787832836)) (node (lf 1548467) (lf 1134990677303164952) (lf 1548467) (lf 1548467)) (node (lf 135804116164759) (lf 7822284280641524072506) (lf 135804116164759) (lf 135804116164759)) (node (lf 8255266907) (lf 6936741458422261956616) (lf 8255266907) (lf 8255266907))) (node (node (lf 51131384569877) (lf 1134999476013858856) (lf 8117513259410799607882) (lf 51131384569877)) (node (lf 138001394393259) (lf 963856088607408156) (lf 138001394393259) (lf 138001394393259)) (node (lf 942181) (lf 860264503768612872) (lf 942181) (lf 942181)) (node (lf 8658067521) (lf 7453250294686092181516) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 4630683653) (lf 3227955) (lf 8560036937906308562980) (lf 4630683653)) (node (lf 56628540203047) (lf 1116999922454822970) (lf 56628540203047) (lf 56628540203047)) (node (lf 47833655336967) (lf 954863182198259756) (lf 47833655336967) (lf 47833655336967)) (node (lf 8255266859) (lf 12819185706) (lf 8255266859) (lf 8255266859))) (node (node (lf 9887652997285959254020) (lf 3440993) (lf 108862791794726) (lf 9887652997285959254020)) (node (lf 33538124898317) (lf 9297861658262689251352) (lf 33538124898317) (lf 33538124898317)) (node (lf 118211795902611) (lf 9150422825756193669166) (lf 118211795902611) (lf 118211795902611)) (node (lf 139104664576213) (lf 15571083368) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 5838921751) (lf 954870333587488792) (lf 9002920932959310135346) (lf 5838921751)) (node (lf 12684927125) (lf 783712100156801052) (lf 12684927125) (lf 12684927125)) (node (lf 121510733439131) (lf 105558351380544) (lf 121510733439131) (lf 121510733439131)) (node (lf 70926889558125) (lf 8560090965708674318344) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 121508719730829) (lf 10939367468) (lf 134155183489116) (lf 121508719730829)) (node (lf 35738221912093) (lf 7084333443002902364200) (lf 35738221912093) (lf 35738221912093)) (node (lf 1990851) (lf 14966390792) (lf 1990851) (lf 1990851)) (node (lf 3285391) (lf 7453331359479384997900) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2617368583) (lf 3277117) (lf 990882084149395492) (lf 2617368583)) (node (lf 8486322021408760414342) (lf 1135012670153392192) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1477237857281687560) (lf 105558217064492) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 68726792233005) (lf 129755190755376) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 11745222795) (lf 3342701) (lf 107763548586026) (lf 11745222795)) (node (lf 1433647) (lf 954846689523761176) (lf 1433647) (lf 1433647)) (node (lf 64327135158293) (lf 1135002771931070510) (lf 64327135158293) (lf 64327135158293)) (node (lf 8121147447) (lf 8117197971152999383048) (lf 8121147447) (lf 8121147447))) (node (node (lf 1261021641035644936) (lf 878304192388087836) (lf 8707773033276978577468) (lf 1261021641035644936)) (node (lf 135801968320663) (lf 783712103512260636) (lf 135801968320663) (lf 135801968320663)) (node (lf 68725718605853) (lf 1116998268757999680) (lf 68725718605853) (lf 68725718605853)) (node (lf 139104664527069) (lf 9002956938666584981512) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1564833) (lf 136347495456812) (lf 1564833) (lf 1564833)) (node (lf 1135012671898730652) (lf 8043618178033072422952) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16443580645) (lf 1004413776973873164) (lf 16443580645) (lf 16443580645)) (node (lf 3277077) (lf 115458116829196) (lf 3277077) (lf 3277077)))) (node (node (node (lf 40133852209157) (lf 3424585) (lf 108862657576996) (lf 40133852209157)) (node (lf 11342766217) (lf 136352529055820) (lf 11342766217) (lf 11342766217)) (node (lf 59928551710789) (lf 5235114028) (lf 59928551710789) (lf 59928551710789)) (node (lf 1958125) (lf 891820491177246788) (lf 1958125) (lf 1958125))) (node (node (lf 5570256915) (lf 3187075) (lf 12616958000) (lf 5570256915)) (node (lf 35737416622121) (lf 9150368770466037219352) (lf 35737416622121) (lf 35737416622121)) (node (lf 134705007206549) (lf 1135002771931267118) (lf 134705007206549) (lf 134705007206549)) (node (lf 70926621122665) (lf 6272631650169745866760) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 12550643867) (lf 107213658357800) (lf 120959433146436) (lf 12550643867)) (node (lf 2039961) (lf 9150449837458353291292) (lf 2039961) (lf 2039961)) (node (lf 121510666338460) (lf 116554675683404) (lf 121510666338460) (lf 121510666338460)) (node (lf 2105583) (lf 9002677717688710758412) (lf 2105583) (lf 2105583))) (node (node (lf 4362346521) (lf 954870335063883822) (lf 4362346521) (lf 4362346521)) (node (lf 96718788228421268288176160) (lf 92365419773992) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7986798631) (lf 891817739512496148) (lf 7986798631) (lf 7986798631)) (node (lf 3408159) (lf 8117333085738890510356) (lf 3408159) (lf 3408159)))))) (node (node (node (node (node (lf 286725) (lf 3195173) (lf 9932505108) (lf 286725)) (node (lf 12953329821) (lf 107214061436974) (lf 12953329821) (lf 12953329821)) (node (lf 565315) (lf 92365419806760) (lf 565315) (lf 565315)) (node (lf 15638257831) (lf 1098983322371915796) (lf 15638257831) (lf 15638257831))) (node (node (lf 11342520455) (lf 3342667) (lf 8707773020082839044132) (lf 11342520455)) (node (lf 128104447385737) (lf 119859854393422) (lf 128104447385737) (lf 128104447385737)) (node (lf 59929625468997) (lf 136347495530540) (lf 59929625468997) (lf 59929625468997)) (node (lf 140753462198504) (lf 14966882372) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 14161191059) (lf 3416479) (lf 13153894448) (lf 14161191059)) (node (lf 32439284424723) (lf 864774696439644184) (lf 32439284424723) (lf 32439284424723)) (node (lf 1098995421161226388) (lf 7822284278442500816950) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 136905775554793) (lf 90169080578056) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14698111115) (lf 878304193193394216) (lf 9003002007648207601732) (lf 14698111115)) (node (lf 1531963) (lf 1134992876326420508) (lf 1531963) (lf 1531963)) (node (lf 794719) (lf 119853210615884) (lf 794719) (lf 794719)) (node (lf 2056415) (lf 7305649320498383061004) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1597587) (lf 3440941) (lf 9002920916466635718676) (lf 1597587)) (node (lf 10773348921001831055364) (lf 102265520717882) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 125908377182341) (lf 954858784151683116) (lf 125908377182341) (lf 125908377182341)) (node (lf 15638257833) (lf 12819152934) (lf 15638257833) (lf 15638257833))) (node (node (lf 13624254603) (lf 3473751) (lf 1062940778772693030) (lf 13624254603)) (node (lf 1053944579064422562) (lf 1135026965952036954) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 47834460741651) (lf 136347495694380) (lf 47834460741651) (lf 47834460741651)) (node (lf 16309182643) (lf 1062972121162809418) (lf 16309182643) (lf 16309182643))) (node (node (lf 117108525703317) (lf 89620398571544) (lf 15838576688) (lf 117108525703317)) (node (lf 12685041813) (lf 756690502258327580) (lf 12685041813) (lf 12685041813)) (node (lf 1108007568553853078) (lf 102259682246714) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980599003) (lf 8560054936911655288840) (lf 16980599003) (lf 16980599003))) (node (node (lf 85837127663780156267462668) (lf 100060054863916) (lf 129755928952906) (lf 85837127663780156267462668)) (node (lf 9224227824150620029098) (lf 864783491727196200) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1925349) (lf 860277697908342792) (lf 1925349) (lf 1925349)) (node (lf 2105597) (lf 9002776796880513089548) (lf 2105597) (lf 2105597)))) (node (node (node (lf 13221568645) (lf 3408183) (lf 93469494558756) (lf 13221568645)) (node (lf 100617059377319) (lf 107215269232704) (lf 100617059377319) (lf 100617059377319)) (node (lf 98531217821735768159698950) (lf 1135007169977434156) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906726059) (lf 1099000916034355242) (lf 15906726059) (lf 15906726059))) (node (node (lf 10537246859) (lf 3162467) (lf 891806189405732906) (lf 10537246859)) (node (lf 59926672416805) (lf 756688305114120216) (lf 59926672416805) (lf 59926672416805)) (node (lf 8929206034056162730178) (lf 7822284274044454305838) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 136905641205973) (lf 16376389748) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 14429659287) (lf 1116999920173121560) (lf 129754318340146) (lf 14429659287)) (node (lf 1499191) (lf 85767007600668) (lf 1499191) (lf 1499191)) (node (lf 9224371956382669815962) (lf 1135012667535753280) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852675792889672658419804) (lf 7453367386077380771848) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 8117414155484147122316) (lf 116561319460908) (lf 9003074085033454960744) (lf 8117414155484147122316)) (node (lf 11658900734477227884572) (lf 7895990182247599030312) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 7315726437) (lf 1099000913752653832) (lf 7315726437) (lf 7315726437)) (node (lf 3408135) (lf 107761535320076) (lf 3408135) (lf 3408135)))) (node (node (node (lf 11208302727) (lf 3440961) (lf 7453286336677250744356) (lf 11208302727)) (node (lf 57727112241189) (lf 116561319460936) (lf 57727112241189) (lf 57727112241189)) (node (lf 43435877294091) (lf 105559559241772) (lf 43435877294091) (lf 43435877294091)) (node (lf 16980484325) (lf 12819251250) (lf 16980484325) (lf 16980484325))) (node (node (lf 10805682313) (lf 3277173) (lf 127554758180906) (lf 10805682313)) (node (lf 61026049810447) (lf 1134990677302935576) (lf 61026049810447) (lf 61026049810447)) (node (lf 12544200348022960848916) (lf 95663954706478) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16712130791) (lf 6567707497755597504520) (lf 16712130791) (lf 16712130791))) (node (node (lf 720660063086346376) (lf 107212853329948) (lf 129754989428796) (lf 720660063086346376)) (node (lf 2039991) (lf 7084387479601361141788) (lf 2039991) (lf 2039991)) (node (lf 53332555702301) (lf 119852807848008) (lf 53332555702301) (lf 53332555702301)) (node (lf 9445872513900345131196) (lf 8707854069482969071624) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1826971) (lf 878301994572759086) (lf 1826971) (lf 1826971)) (node (lf 516143) (lf 864783492666884136) (lf 516143) (lf 516143)) (node (lf 15906676901) (lf 990896930777956364) (lf 15906676901) (lf 15906676901)) (node (lf 3408153) (lf 8707854071681992327180) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1106053) (lf 3326245) (lf 97866467393556) (lf 1106053)) (node (lf 303139) (lf 1135014320159031342) (lf 303139) (lf 303139)) (node (lf 1614019) (lf 1116985074618318888) (lf 1614019) (lf 1614019)) (node (lf 16577781927) (lf 1004400584444756004) (lf 16577781927) (lf 16577781927))) (node (node (lf 756688309476966532) (lf 3408207) (lf 129753378816036) (lf 756688309476966532)) (node (lf 32438747504683) (lf 138551552344142) (lf 32438747504683) (lf 32438747504683)) (node (lf 12249124504285601153092) (lf 136347495546924) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 7852679219) (lf 1098986074036666436) (lf 7852679219) (lf 7852679219))) (node (node (lf 14161240211) (lf 3359103) (lf 1098986069003108400) (lf 14161240211)) (node (lf 11289920815357025861650) (lf 8043645190834743672856) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 12618104422856248672326) (lf 954863182198407222) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 17249018089) (lf 6272640657369000624136) (lf 17249018089) (lf 17249018089))) (node (node (lf 15944730714125) (lf 107213658619944) (lf 8707773038774536716358) (lf 15944730714125)) (node (lf 67624059232299) (lf 981870486714155036) (lf 67624059232299) (lf 67624059232299)) (node (lf 1827035) (lf 138546787385420) (lf 1827035) (lf 1827035)) (node (lf 2023615) (lf 8707601870102859120652) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1409359877) (lf 3457327) (lf 129752305074196) (lf 1409359877)) (node (lf 1026913085091496068) (lf 107214866595898) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1026937276495052932) (lf 1116988373152940076) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1117020816129425576) (lf 860285396771553322) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 13624369291) (lf 3440987) (lf 7231970444888118886438) (lf 13624369291)) (node (lf 26941055131685) (lf 1135043458626453624) (lf 26941055131685) (lf 26941055131685)) (node (lf 63228026216531) (lf 7822239238048180518958) (lf 63228026216531) (lf 63228026216531)) (node (lf 68727597867109) (lf 1004423677276291154) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 7822122132367603810436) (lf 878301993096364056) (lf 1062977062656868400) (lf 7822122132367603810436)) (node (lf 16443138197) (lf 7084306414808068325404) (lf 16443138197) (lf 16443138197)) (node (lf 51133398212635) (lf 1135009369000869946) (lf 51133398212635) (lf 51133398212635)) (node (lf 16846250203) (lf 882780298319101960) (lf 16846250203) (lf 16846250203))) (node (node (lf 103914386186381) (lf 105557411594275) (lf 9003074068540780544074) (lf 103914386186381)) (node (lf 1548349) (lf 954855485616783400) (lf 1548349) (lf 1548349)) (node (lf 1925351) (lf 860290892048072712) (lf 1925351) (lf 1925351)) (node (lf 3162371) (lf 909804095509233676) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11074183301) (lf 3522871) (lf 9002776810074652622884) (lf 11074183301)) (node (lf 127004935774343) (lf 963875879145463872) (lf 127004935774343) (lf 127004935774343)) (node (lf 126457193447558) (lf 102259816349740) (lf 126457193447558) (lf 126457193447558)) (node (lf 16846250155) (lf 107764957872176) (lf 16846250155) (lf 16846250155))) (node (node (lf 5301723147) (lf 3342691) (lf 1062942977795948586) (lf 5301723147)) (node (lf 33538124849165) (lf 783709901133545496) (lf 33538124849165) (lf 33538124849165)) (node (lf 8929206034056095482002) (lf 9150449847353957941294) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980549845) (lf 5460866824533992112136) (lf 16980549845) (lf 16980549845))) (node (node (lf 14429642887) (lf 878294296783290396) (lf 8117450201319434911804) (lf 14429642887)) (node (lf 11437512784544503578662) (lf 981870486713892892) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 68725987057755) (lf 954868680561950784) (lf 68725987057755) (lf 68725987057755)) (node (lf 139105067245805) (lf 9002893888271801679880) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 270351) (lf 119859854393388) (lf 270351) (lf 270351)) (node (lf 12685107357) (lf 7084369471799921393704) (lf 12685107357) (lf 12685107357)) (node (lf 7852630117) (lf 105012756086796) (lf 7852630117) (lf 7852630117)) (node (lf 3293449) (lf 108861046964236) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11208417415) (lf 3178821) (lf 7305793448880598712356) (lf 11208417415)) (node (lf 26940786647049) (lf 136352529055816) (lf 26940786647049) (lf 26940786647049)) (node (lf 99740291233316286277107722) (lf 5235081260) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7449927727) (lf 1004410481660166204) (lf 7449927727) (lf 7449927727))) (node (node (lf 87970460827784) (lf 3375481) (lf 846774590507466800) (lf 87970460827784)) (node (lf 131403384971431) (lf 783709902878392344) (lf 131403384971431) (lf 131403384971431)) (node (lf 134705007206611) (lf 9298113871936450363438) (lf 134705007206611) (lf 134705007206611)) (node (lf 16577880247) (lf 7453151213295266594824) (lf 16577880247) (lf 16577880247))) (node (node (lf 3959660571) (lf 107212853477404) (lf 108864805060676) (lf 3959660571)) (node (lf 16711606441) (lf 864776895194464284) (lf 16711606441) (lf 16711606441)) (node (lf 68725718556701) (lf 116554675683400) (lf 68725718556701) (lf 68725718556701)) (node (lf 1056891) (lf 666609713886167052) (lf 1056891) (lf 1056891))) (node (node (lf 1564815) (lf 878307492130979886) (lf 1564815) (lf 1564815)) (node (lf 1564847) (lf 864783493874843688) (lf 1564847) (lf 1564847)) (node (lf 9003074085041038983332) (lf 1098983321835044876) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3244315) (lf 738671705970737172) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 1597573) (lf 3309863) (lf 7453367392674450538516) (lf 1597573)) (node (lf 1351843) (lf 954870335600754742) (lf 1351843) (lf 1351843)) (node (lf 1613893) (lf 1116985074618466344) (lf 1613893) (lf 1613893)) (node (lf 66527500755017) (lf 1004413778584485924) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 2885804043) (lf 3162451) (lf 765703199339659302) (lf 2885804043)) (node (lf 90067113590792198824411146) (lf 1117009268907638868) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 61028197556295) (lf 1117009263874179116) (lf 61028197556295) (lf 61028197556295)) (node (lf 16577896691) (lf 14966898758) (lf 16577896691) (lf 16577896691))) (node (node (lf 46730922074131) (lf 3473791) (lf 13556596784) (lf 46730922074131)) (node (lf 102816619585683) (lf 83567984574488) (lf 102816619585683) (lf 102816619585683)) (node (lf 103367511432038389123694614) (lf 864793387868880954) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8389615707) (lf 8560036922513145774088) (lf 8389615707) (lf 8389615707))) (node (node (lf 51129505521677) (lf 981891932425502760) (lf 129755660517446) (lf 51129505521677)) (node (lf 94905178124558541550600218) (lf 954848889352650780) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12987084341976450695200) (lf 1826879) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105473) (lf 6936741460621285212172) (lf 2105473) (lf 2105473)))) (node (node (node (lf 2483134469) (lf 3244337) (lf 6936723459416915230756) (lf 2483134469)) (node (lf 56628540153895) (lf 981891933633462330) (lf 56628540153895) (lf 56628540153895)) (node (lf 56630151028807) (lf 100060390408236) (lf 56630151028807) (lf 56630151028807)) (node (lf 7449960523) (lf 1004410480452206634) (lf 7449960523) (lf 7449960523))) (node (node (lf 24740957888523) (lf 3318163) (lf 7453367402570055188518) (lf 24740957888523)) (node (lf 33538124898341) (lf 7084252369413516525592) (lf 33538124898341) (lf 33538124898341)) (node (lf 102158438020456222074355730) (lf 837765193034842158) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 13724936101522781798484) (lf 14765514844) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 3691192343) (lf 89620398833688) (lf 108863597101106) (lf 3691192343)) (node (lf 1351829) (lf 756690505747988508) (lf 1351829) (lf 1351829)) (node (lf 104576584825608357357895706) (lf 105559559307328) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2072701) (lf 1098953083654111240) (lf 2072701) (lf 2072701))) (node (node (lf 103914386137229) (lf 4832198691) (lf 9003002015344788996178) (lf 103914386137229)) (node (lf 33539064438813) (lf 1116985074618040360) (lf 33539064438813) (lf 33539064438813)) (node (lf 1990891) (lf 909832137216704520) (lf 1990891) (lf 1990891)) (node (lf 3227907) (lf 1062926485121531916) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1105927) (lf 3506491) (lf 891802890870849572) (lf 1105927)) (node (lf 6715398561535624495238) (lf 107215269396544) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 57729259986953) (lf 1116994970222805036) (lf 57729259986953) (lf 57729259986953)) (node (lf 68726792478797) (lf 122609640030256) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1171595) (lf 3342697) (lf 103365502009386) (lf 1171595)) (node (lf 90673421238059478307651596) (lf 83567715909656) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 51132995624981) (lf 954858784151896110) (lf 51132995624981) (lf 51132995624981)) (node (lf 8121147507) (lf 7305541231908302716936) (lf 8121147507) (lf 8121147507))) (node (node (lf 13745439023113) (lf 878297595318222876) (lf 7748542341442337062972) (lf 13745439023113)) (node (lf 12282290327) (lf 6715398554930970476572) (lf 12282290327) (lf 12282290327)) (node (lf 51133398294557) (lf 9298122889031309770816) (lf 51133398294557) (lf 51133398294557)) (node (lf 141304224653533) (lf 111059801817096) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1319067) (lf 13087014956) (lf 1319067) (lf 1319067)) (node (lf 16980123837) (lf 7084387486198430908456) (lf 16980123837) (lf 16980123837)) (node (lf 7852564517) (lf 1004410478438940684) (lf 7852564517) (lf 7852564517)) (node (lf 3293453) (lf 8117477196528920117260) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1122313) (lf 3293509) (lf 8560172045895129923620) (lf 1122313)) (node (lf 11342766245) (lf 117660831105100) (lf 11342766245) (lf 11342766245)) (node (lf 128656485138570) (lf 6443040812) (lf 128656485138570) (lf 128656485138570)) (node (lf 1958063) (lf 14966816828) (lf 1958063) (lf 1958063))) (node (node (lf 3422724115) (lf 3473785) (lf 882808885621522480) (lf 3422724115)) (node (lf 1071961176664227982) (lf 7895990173451506008088) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134704470319253) (lf 9150566940944269787182) (lf 134704470319253) (lf 134704470319253)) (node (lf 9150697582724241866934) (lf 8707529810309797806088) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 85232590957988797898440714) (lf 92361929850915) (lf 8707773037675025088580) (lf 85232590957988797898440714)) (node (lf 2040001) (lf 7896071240443822080028) (lf 2040001) (lf 2040001)) (node (lf 139103053766813) (lf 138546787385416) (lf 139103053766813) (lf 139103053766813)) (node (lf 115457138689183988937637950) (lf 7453151215494289850380) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 2214830105) (lf 107214061273134) (lf 2214830105) (lf 2214830105)) (node (lf 11806208975238779502624) (lf 92364211814440) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 7047274535) (lf 860285395295158292) (lf 7047274535) (lf 7047274535)) (node (lf 3490077) (lf 747678905225494548) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1597575) (lf 3260715) (lf 7748542319452104507412) (lf 1597575)) (node (lf 1351717) (lf 1135007172595253302) (lf 1351717) (lf 1351717)) (node (lf 97926090784102505085681668) (lf 837765192095219756) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 66527500509225) (lf 1004423674189283364) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 5033517067) (lf 3424597) (lf 801731996492890150) (lf 5033517067)) (node (lf 102816082649227) (lf 1135024766928781398) (lf 102816082649227) (lf 102816082649227)) (node (lf 12322920488879339913230) (lf 1135024762163740716) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16577880275) (lf 13557555274) (lf 16577880275) (lf 16577880275))) (node (node (lf 10182981044251920580612) (lf 107214597963811) (lf 1098989367538040880) (lf 10182981044251920580612)) (node (lf 1466533) (lf 981868287690899480) (lf 1466533) (lf 1466533)) (node (lf 135804116066455) (lf 7896071256936496496698) (lf 135804116066455) (lf 135804116066455)) (node (lf 8255135803) (lf 7231889363602151653384) (lf 8255135803) (lf 8255135803))) (node (node (lf 51131384569869) (lf 1135014319756378152) (lf 8707809069770579001418) (lf 51131384569869)) (node (lf 102816351084699) (lf 981870487116922908) (lf 102816351084699) (lf 102816351084699)) (node (lf 876647) (lf 666607515869544456) (lf 876647) (lf 876647)) (node (lf 8658034785) (lf 93467883945996) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 4630814725) (lf 3277107) (lf 765702099828031524) (lf 4630814725)) (node (lf 56628003266567) (lf 1135009371618508858) (lf 56628003266567) (lf 56628003266567)) (node (lf 56629748359175) (lf 963870381587218476) (lf 56629748359175) (lf 56629748359175)) (node (lf 7181262891) (lf 14966669354) (lf 7181262891) (lf 7181262891))) (node (node (lf 9887797121270128132100) (lf 3473761) (lf 120957419880486) (lf 9887797121270128132100)) (node (lf 59927477723179) (lf 756688303235072024) (lf 59927477723179) (lf 59927477723179)) (node (lf 133605361361107) (lf 9297996778346138517550) (lf 133605361361107) (lf 133605361361107)) (node (lf 16980549875) (lf 15839256684) (lf 16980549875) (lf 16980549875))) (node (node (lf 84023517546404981246148614) (lf 963859940656201752) (lf 115460666966066) (lf 84023517546404981246148614)) (node (lf 16443220133) (lf 819740897712635932) (lf 16443220133) (lf 16443220133)) (node (lf 9224371956933029675210) (lf 954868679756578880) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727329366109) (lf 7453331357280361742344) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 6936696433977169445004) (lf 13086851116) (lf 129757942218856) (lf 6936696433977169445004)) (node (lf 68723839311917) (lf 783718698971414568) (lf 68723839311917) (lf 68723839311917)) (node (lf 1990819) (lf 990896930509520904) (lf 1990819) (lf 1990819)) (node (lf 3293443) (lf 103363488743436) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4765048839) (lf 3309885) (lf 1044925280483147812) (lf 4765048839)) (node (lf 8486322024707295297670) (lf 1135014321366990912) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1477237857281671176) (lf 105558351282220) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 13429788191944845590572) (lf 129757338239024) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 11745222791) (lf 3285391) (lf 8707746001783609655338) (lf 11745222791)) (node (lf 26941189349415) (lf 963853888912719896) (lf 26941189349415) (lf 26941189349415)) (node (lf 64327672045637) (lf 954858784151928878) (lf 64327672045637) (lf 64327672045637)) (node (lf 7986896951) (lf 8707493781512778776584) (lf 7986896951) (lf 7986896951))) (node (node (lf 1261025489527685128) (lf 864780749122306076) (lf 9002920938456868274236) (lf 1261025489527685128)) (node (lf 9076653868811560468630) (lf 9150368772665060474908) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332555767885) (lf 1135012667535917120) (lf 53332555767885) (lf 53332555767885)) (node (lf 139104664527037) (lf 120955406614536) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1826977) (lf 136352529055788) (lf 1826977) (lf 1826977)) (node (lf 1564735) (lf 837761896110571560) (lf 1564735) (lf 1564735)) (node (lf 15638241477) (lf 945860934504169484) (lf 15638241477) (lf 15638241477)) (node (lf 3293461) (lf 120955675049996) (lf 3293461) (lf 3293461)))) (node (node (node (lf 40134926082057) (lf 3457353) (lf 8560181053094384680996) (lf 40134926082057)) (node (lf 15637749927) (lf 138549404860492) (lf 15637749927) (lf 15637749927)) (node (lf 42336231399437) (lf 116553870311468) (lf 42336231399437) (lf 42336231399437)) (node (lf 1958121) (lf 1004411581708681284) (lf 1958121) (lf 1958121))) (node (node (lf 5570453523) (lf 3219847) (lf 1044938474622779440) (lf 5570453523)) (node (lf 35737416605737) (lf 9297942723055982067736) (lf 35737416605737) (lf 35737416605737)) (node (lf 134704470204565) (lf 9298276001523035996206) (lf 134704470204565) (lf 134704470204565)) (node (lf 1693423836756623476) (lf 738665108900970504) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 14698127515) (lf 783718705078321192) (lf 127556503011396) (lf 14698127515)) (node (lf 12953395353) (lf 9298023790048298139676) (lf 12953395353) (lf 12953395353)) (node (lf 138553297944732) (lf 1135023662652096588) (lf 138553297944732) (lf 138553297944732)) (node (lf 2105567) (lf 6272631652368769122316) (lf 2105567) (lf 2105567))) (node (node (lf 6509830169) (lf 963877534318641198) (lf 6509830169) (lf 6509830169)) (node (lf 11806492703664705503264) (lf 1116985074618269736) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 6912794663) (lf 909832138022010900) (lf 6912794663) (lf 6912794663)) (node (lf 3440927) (lf 8707628896098669903892) (lf 3440927) (lf 3440927)))))) (node (node (node (node (node (lf 155655) (lf 3227941) (lf 990873288056373268) (lf 155655)) (node (lf 1319065) (lf 1116988376039227438) (lf 1319065) (lf 1319065)) (node (lf 581699) (lf 1134999473396219944) (lf 581699) (lf 581699)) (node (lf 16040911047) (lf 1099000914557960212) (lf 16040911047) (lf 16040911047))) (node (node (lf 10268778629) (lf 3391821) (lf 115459727441956) (lf 10268778629)) (node (lf 15637749897) (lf 13087014990) (lf 15637749897) (lf 15637749897)) (node (lf 51132458639373) (lf 138546787221548) (lf 51132458639373) (lf 51132458639373)) (node (lf 1990771) (lf 1004423676336767044) (lf 1990771) (lf 1990771))) (node (node (lf 12013723795) (lf 3441021) (lf 990899676335603760) (lf 12013723795)) (node (lf 63225878470707) (lf 864774696573861912) (lf 63225878470707) (lf 63225878470707)) (node (lf 9003002017000365523092) (lf 8043645207327418089526) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712130793) (lf 8117306057544056471560) (lf 16712130793) (lf 16712130793))) (node (node (lf 14698373275) (lf 864783498371137576) (lf 8707908145663846449220) (lf 14698373275)) (node (lf 33539064487979) (lf 85767142080540) (lf 33539064487979) (lf 33539064487979)) (node (lf 778331) (lf 1117012562409111628) (lf 778331) (lf 778331)) (node (lf 2056383) (lf 90169349013516) (lf 2056383) (lf 2056383)))) (node (node (node (lf 7158066364012550996100) (lf 3506477) (lf 115458653700116) (lf 7158066364012550996100)) (node (lf 10773348923200854310916) (lf 107214866546746) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125358554259650) (lf 963865983540641836) (lf 125358554259650) (lf 125358554259650)) (node (lf 16712016101) (lf 14966636582) (lf 16712016101) (lf 16712016101))) (node (node (lf 11476787339) (lf 3490135) (lf 1098969576328527910) (lf 11476787339)) (node (lf 1053937981793255562) (lf 136352529055840) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 63228026200147) (lf 138546787385388) (lf 63228026200147) (lf 63228026200147)) (node (lf 9224480056519836713138) (lf 1099000918181838922) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14295441557) (lf 107212584615960) (lf 16375513136) (lf 14295441557)) (node (lf 16443220147) (lf 6420223628153316507676) (lf 16443220147) (lf 16443220147)) (node (lf 9076798001593970114710) (lf 954865381221662778) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980598971) (lf 8707628889501600137224) (lf 16980598971) (lf 16980598971))) (node (node (lf 85837127663781805736230924) (lf 107214597963820) (lf 134153975529546) (lf 85837127663781805736230924)) (node (lf 9224227824150620029082) (lf 92363808931880) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1990885) (lf 860280996443275272) (lf 1990885) (lf 1990885)) (node (lf 17249050817) (lf 801717702841729036) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 10000375941) (lf 3424567) (lf 8117333094534983532580) (lf 10000375941)) (node (lf 96218610196615) (lf 105564055650368) (lf 96218610196615) (lf 96218610196615)) (node (lf 127008023044231) (lf 864793387331960876) (lf 127008023044231) (lf 127008023044231)) (node (lf 16040943819) (lf 105015977410608) (lf 16040943819) (lf 16040943819))) (node (node (lf 10537246853) (lf 3228003) (lf 11408900138) (lf 10537246853)) (node (lf 33538393350157) (lf 756688306724732952) (lf 33538393350157) (lf 33538393350157)) (node (lf 8043744303020015894674) (lf 7896071250339426730030) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712114389) (lf 1062972122370768988) (lf 16712114389) (lf 16712114389))) (node (node (lf 12282159251) (lf 1134996726496591896) (lf 134152364916786) (lf 12282159251)) (node (lf 30239992635415) (lf 85767141818396) (lf 30239992635415) (lf 30239992635415)) (node (lf 1810525) (lf 105559559356480) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672658288700) (lf 7748515291257270468616) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8117414157133615890572) (lf 117658683621420) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12953559227) (lf 783718700582027304) (lf 12953559227) (lf 12953559227)) (node (lf 7852597349) (lf 860268902083624972) (lf 7852597349) (lf 7852597349)) (node (lf 3457287) (lf 8117450174931155845132) (lf 3457287) (lf 3457287)))) (node (node (node (lf 13355786375) (lf 3506497) (lf 97867541135396) (lf 13355786375)) (node (lf 26940786663433) (lf 117660831105096) (lf 26940786663433) (lf 26940786663433)) (node (lf 58829979623499) (lf 1116998268757737516) (lf 58829979623499) (lf 58829979623499)) (node (lf 138554371817700) (lf 14966734898) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 1155209) (lf 3309941) (lf 129753781469226) (lf 1155209)) (node (lf 91277957943850287122137102) (lf 6715398552731947221016) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12544308438262509879316) (lf 1116988373153202222) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16712130775) (lf 6936642379230459625480) (lf 16712130775) (lf 16712130775))) (node (node (lf 1269787) (lf 954870333855924252) (lf 134153036005436) (lf 1269787)) (node (lf 12953510041) (lf 837755297430192156) (lf 12953510041) (lf 12953510041)) (node (lf 68725987057693) (lf 6443073608) (lf 68725987057693) (lf 68725987057693)) (node (lf 9445872513900345000124) (lf 8707908112678497615880) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1237135) (lf 837765199141748782) (lf 1237135) (lf 1237135)) (node (lf 1581247) (lf 7822284270745919422504) (lf 1581247) (lf 1581247)) (node (lf 16443547845) (lf 1044940126306500620) (lf 16443547845) (lf 16443547845)) (node (lf 3424537) (lf 8707908114877520871436) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1138821) (lf 3162407) (lf 7453331363877431509012) (lf 1138821)) (node (lf 319523) (lf 878304194132918326) (lf 319523) (lf 319523)) (node (lf 1630403) (lf 1134999473396236328) (lf 1630403) (lf 1630403)) (node (lf 15503777959) (lf 1004406082002976804) (lf 15503777959) (lf 15503777959))) (node (node (lf 1138699) (lf 3440975) (lf 134151425392676) (lf 1138699)) (node (lf 32438613270539) (lf 963886881576763476) (lf 32438613270539) (lf 32438613270539)) (node (lf 12249052438445024641036) (lf 138546787237932) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 7986896979) (lf 1099000917779185732) (lf 7986896979) (lf 7986896979))) (node (node (lf 14161436819) (lf 3383707) (lf 13288128560) (lf 14161436819)) (node (lf 12550856883) (lf 864774697781821464) (lf 12550856883) (lf 12550856883)) (node (lf 12617996332616565440534) (lf 100062001168438) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 1153058410315284712) (lf 747672308155727880) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 33537051025429) (lf 107213658636328) (lf 115462009143366) (lf 33537051025429)) (node (lf 32439015923739) (lf 85768350040092) (lf 32439015923739) (lf 32439015923739)) (node (lf 1827031) (lf 1135043453861691468) (lf 1827031) (lf 1827031)) (node (lf 1958111) (lf 9002749775282748817420) (lf 1958111) (lf 1958111)))) (node (node (node (lf 2483101701) (lf 3506479) (lf 134150351650836) (lf 2483101701)) (node (lf 1368103) (lf 954865386523361338) (lf 1368103) (lf 1368103)) (node (lf 1026937276495052932) (lf 1135002771930857516) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1925227) (lf 1004400584847409194) (lf 1925227) (lf 1925227))) (node (node (lf 13624500363) (lf 3473755) (lf 103365233573926) (lf 13624500363)) (node (lf 33538393350187) (lf 6198808653873847435288) (lf 33538393350187) (lf 33538393350187)) (node (lf 50033618214931) (lf 819750796135940142) (lf 50033618214931) (lf 50033618214931)) (node (lf 68727597867093) (lf 1062972121699680338) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1237015) (lf 878304192119652376) (lf 1099005860212703280) (lf 1237015)) (node (lf 1548453) (lf 756690504137375772) (lf 1548453) (lf 1548453)) (node (lf 67626072694859) (lf 105558217130048) (lf 67626072694859) (lf 67626072694859)) (node (lf 16846250171) (lf 9127198728) (lf 16846250171) (lf 16846250171))) (node (node (lf 121506572230797) (lf 105564055535660) (lf 120960372670546) (lf 121506572230797)) (node (lf 35738222026797) (lf 963862685005742120) (lf 35738222026797) (lf 35738222026797)) (node (lf 1990887) (lf 882810539452432392) (lf 1990887) (lf 1990887)) (node (lf 3187075) (lf 9395634188) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221666949) (lf 3359035) (lf 801730896981262372) (lf 13221666949)) (node (lf 100617059360903) (lf 981890282822516800) (lf 100617059360903) (lf 100617059360903)) (node (lf 1035945575395639430) (lf 954865381221548076) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15772246187) (lf 122608700391472) (lf 15772246187) (lf 15772246187))) (node (node (lf 3154239495) (lf 3178857) (lf 6936777505910978658346) (lf 3154239495)) (node (lf 59927477723173) (lf 819738698689380376) (lf 59927477723173) (lf 59927477723173)) (node (lf 1744981) (lf 9298023799943902789678) (lf 1744981) (lf 1744981)) (node (lf 16443547861) (lf 6051162634893771505672) (lf 16443547861) (lf 16443547861))) (node (node (lf 14429905047) (lf 89620667007004) (lf 8707746011679214305340) (lf 14429905047)) (node (lf 11437512784544503578646) (lf 85768349777948) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332555816989) (lf 9150539929242110165056) (lf 53332555816989) (lf 53332555816989)) (node (lf 139105067180253) (lf 7453376393276635529224) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 221207) (lf 6442811427) (lf 221207) (lf 221207)) (node (lf 16980091067) (lf 819747497601056808) (lf 16980091067) (lf 16980091067)) (node (lf 7315693637) (lf 860285394758287372) (lf 7315693637) (lf 7315693637)) (node (lf 3178765) (lf 8707754992490189996044) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13355901063) (lf 3195205) (lf 7453367401470543560740) (lf 13355901063)) (node (lf 57727649128485) (lf 138551552344136) (lf 57727649128485) (lf 57727649128485)) (node (lf 99740291233317385788735498) (lf 116553870278700) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7449731119) (lf 1004413780195098684) (lf 7449731119) (lf 7449731119))) (node (node (lf 1204243) (lf 3408249) (lf 11945787440) (lf 1204243)) (node (lf 855780147877691534) (lf 783709903146827800) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 121510330785941) (lf 8043744282121173909550) (lf 121510330785941) (lf 121510330785941)) (node (lf 16577781975) (lf 7748299118475156291592) (lf 16577781975) (lf 16577781975))) (node (node (lf 6107144219) (lf 1116999920441557020) (lf 7748542345840383574084) (lf 6107144219)) (node (lf 16711606425) (lf 864776895462899740) (lf 16711606425) (lf 16711606425)) (node (lf 68725718491165) (lf 1117009263874179144) (lf 68725718491165) (lf 68725718491165)) (node (lf 1056887) (lf 6567707499954620760076) (lf 1056887) (lf 1056887))) (node (node (lf 1826959) (lf 95668450951214) (lf 1826959) (lf 1826959)) (node (lf 1581121) (lf 9150449844055423057960) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 1099000914021089292) (lf 1892455) (lf 1892455)) (node (lf 3277083) (lf 90169885884436) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 1138823) (lf 3326247) (lf 107762072190996) (lf 1138823)) (node (lf 1368227) (lf 963877534855512118) (lf 1368227) (lf 1368227)) (node (lf 46734412161093) (lf 1134999473396383784) (lf 46734412161093) (lf 46734412161093)) (node (lf 66527500754985) (lf 1004418176631062564) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 5033287691) (lf 3277139) (lf 6936741474914936373286) (lf 5033287691)) (node (lf 90068884532267570048622626) (lf 1135023667417153620) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 43435743043599) (lf 1135023662652096556) (lf 43435743043599) (lf 43435743043599)) (node (lf 16846332147) (lf 990900782491205702) (lf 16846332147) (lf 16846332147))) (node (node (lf 15944596496389) (lf 3506559) (lf 990902974870536240) (lf 15944596496389)) (node (lf 133603213631667) (lf 954846689523990552) (lf 133603213631667) (lf 133603213631667)) (node (lf 135804116164807) (lf 864793388137316410) (lf 135804116164807) (lf 135804116164807)) (node (lf 8389615675) (lf 765686706665242632) (lf 8389615675) (lf 8389615675))) (node (node (lf 33537050976269) (lf 107213658783784) (lf 134153707094086) (lf 33537050976269)) (node (lf 103916399648939) (lf 9298113862040845713436) (lf 103916399648939) (lf 103916399648939)) (node (lf 1585337444088922144) (lf 1564767) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 8658067577) (lf 7231889365801174908940) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 4630618117) (lf 3309873) (lf 7231871364596804927524) (lf 4630618117)) (node (lf 56627600613383) (lf 102265520914490) (lf 56627600613383) (lf 56627600613383)) (node (lf 43435608825863) (lf 100060658843692) (lf 43435608825863) (lf 43435608825863)) (node (lf 7449960491) (lf 1004413778987139114) (lf 7449960491) (lf 7449960491))) (node (node (lf 42333143932939) (lf 3375457) (lf 107763280150566) (lf 42333143932939)) (node (lf 24741897609229) (lf 702645109854011416) (lf 24741897609229) (lf 24741897609229)) (node (lf 120410953392339) (lf 7822257252446690033710) (lf 120410953392339) (lf 120410953392339)) (node (lf 139104933028083) (lf 14967079004) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5838675991) (lf 107212584878104) (lf 111062620389426) (lf 5838675991)) (node (lf 2007205) (lf 9150341751067296202780) (lf 2007205) (lf 2007205)) (node (lf 104576584825607806998102042) (lf 1116998268757803072) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 68727732084845) (lf 7453286321284087955464) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 121506572181645) (lf 10939334700) (lf 127558113624156) (lf 121506572181645)) (node (lf 68723570860077) (lf 1134999473395957800) (lf 68723570860077) (lf 68723570860077)) (node (lf 1925315) (lf 1004418174752014344) (lf 1925315) (lf 1925315)) (node (lf 3252619) (lf 7231970430594467725324) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2617319431) (lf 3522875) (lf 909817289648767012) (lf 2617319431)) (node (lf 8486322024707362447522) (lf 1116998271643877440) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 57729259970569) (lf 1135009369000722476) (lf 57729259970569) (lf 57729259970569)) (node (lf 68726792478765) (lf 1564720) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1171591) (lf 3178861) (lf 8560136020396645777450) (lf 1171591)) (node (lf 90673421238057828838834188) (lf 83567984345112) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 64327135158341) (lf 981880382318772270) (lf 64327135158341) (lf 64327135158341)) (node (lf 8121147495) (lf 7453115184498247565320) (lf 8121147495) (lf 8121147495))) (node (node (lf 10330320810210796666888) (lf 878301993364799516) (lf 111063291478076) (lf 10330320810210796666888)) (node (lf 16577388711) (lf 6862972507520915324956) (lf 16577388711) (lf 16577388711)) (node (lf 68725718605901) (lf 981890278326222912) (lf 68725718605901) (lf 68725718605901)) (node (lf 141304224653501) (lf 8707773004689676255240) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1319063) (lf 136347495268387) (lf 1319063) (lf 1319063)) (node (lf 139101174472861) (lf 837761894499958824) (lf 139101174472861) (lf 139101174472861)) (node (lf 6778560549) (lf 891817738975625228) (lf 6778560549) (lf 6778560549)) (node (lf 3326221) (lf 8707773006888699510796) (lf 3326221) (lf 3326221)))) (node (node (node (lf 40133852209159) (lf 3342661) (lf 8707745998485074772004) (lf 40133852209159)) (node (lf 92919941079177) (lf 119859854393420) (lf 92919941079177) (lf 92919941079177)) (node (lf 1053962173196812426) (lf 136347495497772) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040943791) (lf 1004423675799896124) (lf 16040943791) (lf 16040943791))) (node (node (lf 5570207763) (lf 3506553) (lf 891816085010481200) (lf 5570207763)) (node (lf 26941189365801) (lf 8043564126041450856472) (lf 26941189365801) (lf 26941189365801)) (node (lf 134705007206597) (lf 9298140893534214635566) (lf 134705007206597) (lf 134705007206597)) (node (lf 2039929) (lf 9002677715489687502856) (lf 2039929) (lf 2039929))) (node (node (lf 10537361555) (lf 92369915838504) (lf 9002920942854914785348) (lf 10537361555)) (node (lf 1384601) (lf 8043645193033766928412) (lf 1384601) (lf 1384601)) (node (lf 139103053717661) (lf 6443089996) (lf 139103053717661) (lf 139103053717661)) (node (lf 2105595) (lf 81373255860236) (lf 2105595) (lf 2105595))) (node (node (lf 4362346525) (lf 95668451000366) (lf 4362346525) (lf 4362346525)) (node (lf 11806492703664705601584) (lf 954855485617012776) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 7449927719) (lf 882810540257738772) (lf 7449927719) (lf 7449927719)) (node (lf 3522845) (lf 6936723450620822208532) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1204363) (lf 3309867) (lf 111060607123476) (lf 1204363)) (node (lf 10773096719422698307588) (lf 1135014320695902262) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 97926681079912863791333380) (lf 864786790262095916) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13282128667113555558440) (lf 1044940127917113380) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 9597722763) (lf 3359063) (lf 846767993437683750) (lf 9597722763)) (node (lf 129205167055019) (lf 119859854442586) (lf 129205167055019) (lf 129205167055019)) (node (lf 1728595) (lf 119853210615852) (lf 1728595) (lf 1728595)) (node (lf 16577880243) (lf 14966931530) (lf 16577880243) (lf 16577880243))) (node (node (lf 10182981046450943836164) (lf 13087014947) (lf 14093533232) (lf 10182981046450943836164)) (node (lf 1466517) (lf 83569326784536) (lf 1466517) (lf 1466517)) (node (lf 1108007568553951430) (lf 864793389479493690) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 114248065300118170422165562) (lf 7453250292487068925960) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 85837127537679366701088780) (lf 95668450738220) (lf 9002956974950468698186) (lf 85837127537679366701088780)) (node (lf 138001260109995) (lf 783718697226567720) (lf 138001260109995) (lf 138001260109995)) (node (lf 942187) (lf 860268901815189512) (lf 942187) (lf 942187)) (node (lf 8658034753) (lf 8117333081340843999244) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 9463472261) (lf 3309875) (lf 6936741473815424745508) (lf 9463472261)) (node (lf 56628540137479) (lf 1135014320964337722) (lf 56628540137479) (lf 56628540137479)) (node (lf 56630687948871) (lf 981884780365135916) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040960235) (lf 1004423674591936554) (lf 16040960235) (lf 16040960235))) (node (node (lf 9887797121271134789642) (lf 3490145) (lf 127554489745446) (lf 9887797121271134789642)) (node (lf 59926403964941) (lf 6420223625954293252120) (lf 59926403964941) (lf 59926403964941)) (node (lf 120410819158163) (lf 864786790799114286) (lf 120410819158163) (lf 120410819158163)) (node (lf 16443662549) (lf 15838576735) (lf 16443662549) (lf 16443662549))) (node (node (lf 10268893331) (lf 963877532842246168) (lf 8560235103986494619698) (lf 10268893331)) (node (lf 16443220117) (lf 837755296490553372) (lf 16443220117) (lf 16443220117)) (node (lf 8191345281055680184474) (lf 981890277923455040) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68727329366077) (lf 103363220307976) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 8117288054694580748428) (lf 10939383852) (lf 134155988795496) (lf 8117288054694580748428)) (node (lf 68723839311901) (lf 783718699239850024) (lf 68723839311901) (lf 68723839311901)) (node (lf 1597603) (lf 1044940126038065160) (lf 1597603) (lf 1597603)) (node (lf 3318163) (lf 8560136003903971360780) (lf 3318163) (lf 3318163)))) (node (node (node (lf 79187223900077411688054791) (lf 3350935) (lf 1062939679261065252) (lf 79187223900077411688054791)) (node (lf 1384489) (lf 10939367496) (lf 1384489) (lf 1384489)) (node (lf 1663051) (lf 954868679756480556) (lf 1663051) (lf 1663051)) (node (lf 13429720636300764741676) (lf 134153237332016) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 9597722761) (lf 3482023) (lf 111062083518506) (lf 9597722761)) (node (lf 26941189316623) (lf 981868287690637336) (lf 26941189316623) (lf 26941189316623)) (node (lf 51132995510293) (lf 981880382318805038) (lf 51132995510293) (lf 51132995510293)) (node (lf 7986798679) (lf 6051198663690790535176) (lf 7986798679) (lf 7986798679))) (node (node (lf 1261025489527668744) (lf 878307490923020316) (lf 115461338054716) (lf 1261025489527668744)) (node (lf 1581239) (lf 9297942725255005323292) (lf 1581239) (lf 1581239)) (node (lf 68725987057749) (lf 9298276011418640646208) (lf 68725987057749) (lf 68725987057749)) (node (lf 139104664395965) (lf 127552476479496) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1269911) (lf 138549404860460) (lf 1269911) (lf 1269911)) (node (lf 532543) (lf 9150422822457658785832) (lf 532543) (lf 532543)) (node (lf 15638241445) (lf 1004418175020449804) (lf 15638241445) (lf 15638241445)) (node (lf 3326229) (lf 127552744914956) (lf 3326229) (lf 3326229)))) (node (node (node (lf 9740205152082650513412) (lf 3162443) (lf 8707755005684329529380) (lf 9740205152082650513412)) (node (lf 128104447402121) (lf 138551552344140) (lf 128104447402121) (lf 128104447402121)) (node (lf 59929625469003) (lf 117653516156972) (lf 59929625469003) (lf 59929625469003)) (node (lf 1941737) (lf 1004413780731969604) (lf 1941737) (lf 1941737))) (node (node (lf 10134659219) (lf 3244411) (lf 1062952873400696880) (lf 10134659219)) (node (lf 1369121227842879528) (lf 819738699897421848) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 1098999269653364932) (lf 7084387493895012302902) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1693419988264583272) (lf 7231862342004387381256) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 12550627475) (lf 878297596123529256) (lf 129755526299716) (lf 12550627475)) (node (lf 16711688345) (lf 85767007830044) (lf 16711688345) (lf 16711688345)) (node (lf 1135028616763703452) (lf 981902372551442508) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 2105535) (lf 738667307924226060) (lf 2105535) (lf 2105535))) (node (node (lf 6510092321) (lf 981880387217866798) (lf 6510092321) (lf 6510092321)) (node (lf 17248559293) (lf 1134999473396187176) (lf 17248559293) (lf 17248559293)) (node (lf 16040927463) (lf 12819005460) (lf 16040927463) (lf 16040927463)) (node (lf 3490079) (lf 846758097833033748) (lf 3490079) (lf 3490079)))))))
set_option maxRecDepth 524288 in
private def p33466 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x211e4798846a61b01a40f8530b8cea1a12984c6b3084221d4473530781ea4b32982c205080108261048400a6071f7447353018bc610ba97fc6630cca17028ffc18523fd4bf6038860f089d037606e80db004d10862028420a5f700542d4822ca5f316c400e8258a5ef16143d08594a5eb1e842b0811925a2498c97352f3a5e6136c26b9016a5e7409c2719178a5e31c942ba8766a5df0fb406c9202a5db085402192b925d7168c11652e9842a1814939800d04b54b9e0fb83b125cb05b40d052e3830a03540f852dd8f3a162496e84a1115222ac4878905116e22842ca81cb0a2117662ec862ca5c31e742b092d103f24b7e46181a10fef21ac3fb52c983fe4b2296ec1730e3a128429952db8e4e0e922cbc5850b2d10b6022842ca5b3181431652d7a2fa40ac26f91b6a5ab19cc33885c0a5a722ec478c8f311e14b462c281f90ac21652967c47b09123f62946c5eb251940c6818918509b246d2966c405007604749478420a567104c206850496d74acc5bd8b6b075e2d42965c58f23da4ae437785249c0f381c75984d91d1d4b262c287a10b2a4b1e92983faa58b29641d88a3aa5674acc63383b118a94b0e2d8801d04b50e9e1f483a69043217c41052c180a210ba95fc10509954af695b92b8a577421c2689070a573019412d44c58b1a163c26252b78c1a18243c9430b84260c2a95ac4d91e914ace1da83bb1a414ac616482d31efd4abe39383a6a4931e9492444c988261322956c5e50459234e46987cd916a1f320d5c78d0f1606aa955c2170c0a095a1d4c3e907514aa61f4872707514a9e32780af05510bd61f682f4a54b4a947d18f9505663f027d1d1cd055e3e8a952cf931f520af47da51df858e477a951c5c90c414a86108809105293f9633c86770b811076202841c9faf0844048829a9fab3f548be845522d93f5622b845323253f1e7ea8fd71f8e11ec7f24fd79faa3f5c23c8fc8a53f115c2e484209faf11fc7eacfd71faa12147e1529d828a148a94dc48108fa460a94bc037252d4a66108809d05354a5e2e7842290eb22d443a529581ee00e426d92192527484408e47dd916a1f72948c405090e066490e9247251f21dc3efc85f0fbd4a36028822ca51716b42d78732a3db183c8f643d787ae4a263d38400a50f1e6c1fc528584161002941c5cd0e7e1982940c5d10c6608440489221053249fe40c8802a4fb20e43ec527b8e421e8c3c9470d8e0e1c343c95279813a0a6241cc8fb107149de08784cc869f0f8c1a752758f9621ba939c5df045949461ef9250a4e300c420f526f8bbe49b6024822ca4d70294239526982fa05e423952678b1e47c4013817703e149964308829921e20a2931c8b924c324143f847218e461c842e0422d842a08b212cc21704b1497e0528474a3db085c8f6525d8c9611d423880210e52170292dc7250aea1da292cc16f0a69495e0528476a4ab1ca425e8540a4a7219c45fc8c1117d49460ff83fca49f011c07f8026a49b1c740b98392a4970fa439792498ce21e4a215c04f0855071e06c820b01d907160e281d5038d491e27180f5023d08962e58224a48b02ac2d985b10b5a0aac921c17f004d23f603f88050f9723f43e55241859e089a91fc18b0afd48f61068803044948ee3938792a47308341125237836e032291ac8d9100d48ce44f890f0fc548c613882228f6f1edc438522f84de0ab4111522d8b52168c226522b8e7a138435a5221841a00d49105229837215fa3edc20d056a089a3ddc8730f761f6c08f5227873207c2912c41f0cc221c446cc8eb11b1488e39f86b4a4430b44113521f8046005c226521d8ba600ec2718422a437136c07b811ea433175411352178de6053c291521583f2074c2ca87f9121e22da909c11f24232024907c8dd0fb5483640387b78f6e236432f47058e0a1c243c9520b809610aa904c1370db2057438092078fd2230447b52058c8a170401182a8a40719d417a520187c604d436d83510e02210c48788eca3ff1c942a051f7882247da8fec60504fa0d54036825aa3f718c423f8660a3ef193c057847482031cbc1d240ff820203fc0f8487f856647ea43cc83911f6238240bc3ed05e51f0e3e188168f5f23ec43f40058f5e21e2001c005000647da3b5c7a50ed5222646f888891071034441481991f620628fdc005000218cc14c48d1828a07c244bc7bb112d1ece3d988d0a3f317748f951f7870e1a34186483d8f7620f2408c8fd102147d62ef85eb0bca461a8f9c40d0855220e2f384fd085d0bbe1f682ee8f7f1efc441480f91f6203a40dc8eb103547c60a4814d004d051e0a58147004d04fe0a0813f004d10061f38400a3df1c940be8540a3db01c412d43c98792081420051eb909e243c48043fb87be0fea8f4c0850112009a8f3d1e51f260b4486651e5858a0b0c1568fa2a3c73dfc82f82bf20794786846905905963e1a8efc2cb056243628eec1d703be070a0d9c411081a06cc8ad8489229106ce241847d229d06ae0d581b303e107660ec81e10385476e22884571ea1088e1068222a3b329dc2508a74a3af1dfc3bb817b074d47563bf877d23a701a403681f0a3a3012c21751cfa39e4744015802f1ed147468e78edf006a3b328e7c02d006600e476751cd85a60b2415e8f92a3970af416482cf207947268e48fe1090e46e28e4c489090a3f728e3c1ff07f1) (ReplayFast.packedGroup 6 0x3eac23c8faca7030a34860537f8dd61e4a9bec46126f719bc24d53798e560e9c34fc69f0f254dde10287ab08014dd6401868d0ff94dce09a8350a6e3219c45f8596a6df4dbc243848122054dbe883847d222d4db63d68803044d4dae0b683b103454da63cc9312a6cf05b49b2c71707294d8e32282a491a3163c468536187f61d249afc8dd10c54d7642f8532a6b7184c985535990fa22f29abc8a30a254d562cb930f02b919de17782f50cee0aa29a9c80d10ed4d4638e84610a694d3e1fc934da61205729a5c0d309394d263988544a68f08bc1a853458a8a150c25b8580a68710cc37093418276144a99fc08b267b081c076533ba4c21fea485c7490fef1fdc485533982e61c741ca533782e614d299ac06504b14cce3cc85630cb64a6e94d9312a663181412c532f8bc6109a996c17d0a854cae38a8534a653217c484532785a2488491a8660a64b080409281be8fd71fac459532381b2205a990c7a107f54c7e93181a2a63b036496e476d8eda4c4a98dc16d034521ae3d0886aa63302940645317a4c64c4a984c7e910cd4b8e0b78715094214ca96ec675102d4b2e33782e6a57b177421352b1912e21ca94fc7150a654a6e3a4929791ba22e294ac26b20b9208641087f8a52304dc0ac40638f8e22da030c06100c607c2943c7bd0fdd4a060e988c6a4f3174c98452718e2a239292ed0530ba6418292cc7990ace4c4a924c67505e1491e42b88c2a45f23743a54907920e1f9c0ae40cb83f2032a90ac58524294896202922485e7085c179522b8db24b7290cc2172579481610b92ca9f470b1c7d145958f3a16528e3c219240924662e6922a922f175491149158b1a4b8a489c483253524462449296921f00c494f47238e464922486c2cf256124161ef92869207083494a48ff85a24a0247dc40524e123ce01d929091d718f493c48e58b0e496246fc03924311f6e2ea87da844b083411248c18822497245ac03b248d22c62e5922e843f083410f43fd87be0ff214bc211052d0a6e108829a8533084414c446f881211ba1a8c3e306a1090e10782428483083c12042e787ca0b9a235c40908d50d361f1834c86970f8c1a542e987ca0ba2110c20d04410a561088294844f0834113430d84260c32184c213061121ae1ef91c687f30f7c1fc43f787be0fda1fac3df07e9107e202841e8847101421144b1881612c2222c407088912d620584b48a63161c29845358b0e14d224dc58b09351fb643587ec90d321ac434485790d6215a426c86b109920c643588308fd721ac3f541d39182074a3fac8c10fe9224e460889290bf230445847e991821fa2005c85f0015203642f880c8faf217c3eb484190be21023dec8b50f791f5645a87d4913322d444c47c191be1f02448c8df112121f646f887c905b237c416489d91e62272451c8f3114521ee479887a91bb241448148ab920a22aa443c905110d21464828850904724144114801921e20023e3c90f0f8d22a648788a8913f243c44f488b921e222a427c90f109d210e48788428f8b23743e2413d91ba04f2466c8dd11c9216e46e885a8e3f23ac38f417591d605d241ac8eb10691f4647587d08ffb23ec3fe47ad91f61eb244ac8fb11291dd648a8774919724643ba48c992221dd2463c9170ee923164898774900324343ba471f91fe1c7a2d0c8c90b411ffe46385a08ffb23142d047f9919a16823f7c8cb0b41074e3ff81d28fdb20040e947e18ffa074a3e3c7f903a505d63f681748f8b1fbc0ba413d8fc204f202fc7c500bd1f063e3805e80171f0400547bd8f7a002a3dcc7b900151ed63da800a8f631ec400547ad8f5a002a920c20d0b9a490298ac04f09f210ba1c9c3e107250e561f083948a6f161c29b45338b0e14ca286c5890a1914462c485108a2b162428a450f8b12143a289c5890a2512662c58498893b162c24e446d881211b2259c40b09654c4e2c285948b2316142c845938b0a164a980c40d260147fe2c691fea5ef07fc97b52ed84ee4bb2974c27925d14b6e1f492da885b103421652b9842e4ae28e8c40d23a14b0620692c0a53b163c94e52af87d24aba95fc413257d49463d09250a53318f494c5269882249a2935c41124d549de3529276a4af104492b521d880a4872910c5d1244148b6033922ca49b0f84926525f8822497a215c40d0855482e206920aa4ab163492a520387da480a080c3e9020147be2ba91ee85e30fb417842a384320a8a153c219054d0a9610c82a48a7b163429e4429881a10a2217c40d085d109e206842688e710442394471882211c21aec3eb06b90eae1f483aa874b0fa41d243a387d20e8a12dc21704b5095e10b825684bb085c12e42a984320aa2266c4130999131e20984c684ab085c12a45278b1e149a292c58f0a49148e2c7852287930fa41e4431984360c62155c2190555113e207844e889b103c2264449881e1122225c40f089511d6208847488ef104423b44cb8826132a28fc58f0a3d14862c785208a8b16342a245418b1a150229fc58d0a7d150e2c68542a5fb103c97e52c38bca49b2262c41309894a9e10c92a68b7f16fc96143d7840a0f5a90bc58f242d47f602591f89107085c8fe47f1809e220a065c5850b2a22e448287f107c205b490a81a3019602cc076531182b24c3e45d87e791e61f9a179c25504b6182417947fb8ff6074a453c8c1114d)) (q (ReplayFast.packedGroup 6 0x23542678e6b007a108443b880d2472097c13882572836168c2d68dc30d9a199a735cdbf1c4a3a342f086cd1b3e097c138941b1b5d367e712943d1b7e39ec2f9944307d60fb491c802f1b5e199c0328ea291ab38946df8e1928aa367c74888d5101a48e4110803d00723a346fb942b067e36f671982b51cd5367e1f583ed07ce097c13882572836512c6e185a30b5e36bc6d5833907061b446cf81530eb603d46de84df25993a467488e979b7e3a0a748ce251c325154a1e803d2472202c43a842128ea3a6474883391bf53a462f084d909be3a4474b869928d551d62f9861e82070fa41f58103063151ce09b93e728e3481c0ac546f8e821ad2a36c64324bd51ae3ad86d0a8d3138c9835425807a509491c408180b20202a33c27b283551860179460a84b20143d99424a8cb19543fe5463a72648e2a25c3e907d60fb412a82570032512aa20d44110dd5186a218224a8bf17cca21545d81460aaaa2dc091017951662288e929b6b0fac1f6825504ae506c00b85ad08ea36d2a2bd43d07d60fb42f785f304ba01946d954558f221dfc3424ea38b5a09726ebc3e907da372632780af0555229e45388c69b83375c2584dbf9c4a50f46e485c30bd617742f385e307da0fac2d1825704be097403283e90b4a005c15585a700320c646df8eb91d260fa41f682ab1c7638640178ec3042217cc2038dc1044a200c3fe863d0c6611d47514dc18d1a39926dfcdc31b8236cc6df8da51b4e36ac31984070be6083415c868d0ffa200c11054538c661ff2310c62111aa2034a244dc99b925146a0e8db89b933724712544f802210ba6e4c075287a0fa41f583ed0856482c8f9800d001e0044014805104aa097412f85ad0b5e181415583191b923ae47498e191bfe38ec732840700b208342e5809101ea48f63d6923ca89b09c4112544b8b5e0c62a24c02f0449511e1c99298a88b162c06981d2a42303d49085443900a51063d9861e9bcf200c40587ad0fba02dc08f4dc987d20fb415584751b91375e44c880a9b93379c6e38dd71b9e37646cd8dc91b96101c10980f500b20274112943f8f7a202aa1ec3eb07da50ee307807104b950e62d6801704b9495e3219256a86f1e1c3bf87350ec61ad42f184cf085d48d62e88227246a47eaa1ac53924ad50ce3b081bb07b550c60c583daa85f062c39a83da8d4b179c35248cb87b22d02352c4f723a1043e1f483eb021e1a9418c48319062232aa16c3e907da509aa15c3e907da4d8aa14c09101811f463e88806a84f028c1515211823a4844112542588a217cc95154238d2603f42585421844e1acca0fc8cd1011507602291f2a57f1a6495f541b87d60fb40328254a8330f8438b8800a82f210c4305415a6a6088aa09c219042e0bc2351c7a90c561a1234fc6a30d3d504638b8748a81f00e410f540d8bce482a9bdc0d326f5502e44b85a0a8131de43c48684a80f1b6409b8512a80b22fc42f9313039214d29dac7992769500e06a80d7004d05e60bc817727af021c041802682d702dc0b581a2a7a71b8409d83508cf30f04146936685df082c1f380d90cf24f4c40b82ef0ef610041e9837127ad032e2b38799026a032aa00c56703454ffe09b86d90a214f4e1ba93d2a7fb20343fc53fb86061aa41a1490b8772242a9fcc54d1b0d4f4e33c80a327a521362cb93f1109a230a927c0a30432493a9fbc0a301914fd60fc816f0a9e4c7e98f93128cf30dc433c53f3909e4d9a9f8c1350db60d4233cc7ab0cf147268e482d1059641728e4cfb3058a3e2a7e3d093225a0b0c7f349139f8e244c8e49170a7df187490053a98e2a4ea2953d2a7043215140558181055216dc01351e1a3c24fbc16882c51f5d4fbe89282c31fc14fb60a78526a7d71c5494d53e983fa05729f3c6d90df94f9609a93e3826e30f29f0c13527b50436086810903e14f7e38b9332a34b46947f0847d22fd2aee022808c956f2aec2b18567156d2aee590856515754f7609581bc8cf3082c06c81c70cf210041e3837306be19d417a8065257216b4154800f01194f6e3ce935583fa4d5233cc81705de19e41b8835f25714f4e06c87ab250a480c1e382a90b5a169432293d2a7b30f5494453d786be0bcc9eac00d002e03229e9d30b04fa18b29e8c3e902f607c29e7c17b07514f360928164a7970adc70453c9a0a23ea415b90c0a75f04ec9d75339875e0a3499c5321851a0ebc38e817326420e544288862a78f028c9e2c645054d3eb61e88faca78707fc99053c1896e148a031c585026e018c2cb53bf8c9a0aa29dec7150e914eee44888bca773157c0fe93b4a76f053c29253b5a6264a5c3a353b3909a232a94dc799253514fe20984110a7d4ec60bd81c0a75f1b841a75357a6ae223a9d6c18103e1242e0b687171216068a9d5c4350ff94ea60b78532a74f1f5c43b534d8f364d341fe53a580964c029bcc3e926f14e8e8b3901109c6452a9d0d29726254e7e0228428a73b182c227539b8d52127c2825399830e0e9a9cbc17b05160ea29cac8ab11710fee1fd81a30fea219a9c9d35308414e46051938f8ce20a9a9c6c89f116e165a18ac24f062a009a942c7ab25094e2e0bb817923d14e260639266a70f04cc098830b107a1ee29b2c16d26c94e160bb8179004d4e0e0a28524a6cb0ee49b252a9826a0572944c20b25113ec6455888c9f5b05ec9544fab9f62) (ReplayFast.packedGroup 6 0x207440c883d10060c34119c59b044d05ae9588422812b098411140099c32025c00484cf1d0600f42eb8095068605ac6e78dc71ba20a5407a82271006202c403880d10721f7446c811f03360c1c6f2830d09da1a4c6ee416b9ce600f42eb91fb10161f74401880d1cca37fc20284cf01ea047c0cd8eb50d9a20e41f683e709da3aa4349830d06160e1c1dc83b11c760a5c66740959c3200242678097012a373c6e383050d1a03d43108e330465025670c8e830012025c04a83330a1202661f483e728650256a1685d7007a10142678621041e07a43c68333012a37d46f88e031c0a0ae4319868d044e200c40587fd10ea17bc2fe84231bf611ec6fe80a508e64f042244095866650b41d685d7007a10142678621041e0f7473280f5046a390c6cc8ecb0572089c401880b0fba21d408f811d084607d42428dc300ae05543d6809501324cec0b542359d7a50b41d685d7007a188411a8e8d044d08d634680f5080a083c401880b101220e43ee8875119a22d421186b50caa1ff42fa87f3046900260048e82851f20e440142338072175414792388013002470c809704663782182c3331bd908ce119830509be37fa182c2331bfe3ad42718ec303760fa41f3875f07b50a460fb83fa846750b41198df1285a38b407a85d7007a18841998e430d1a0a3c91c82611c510a3e1f483e7101620243ee88cd023e50bc35a42358d1a0c2c18686b50d660d249b3873b0e0223c442942339cca0ccc2eb803d080a18841078df301ea08cc13285f5242248e4401880b101220e43ee8875119a047c211890f03ea370c34686b50d661ff4186856f0f2e18cc48542339be60eb41198333060a0ab472f423381ea175c01e84050c42083c1f483ed0d1a1fcc46f92391a0208cc11a8231196e0a3c14892868fe71a3407a88031016202441c87dd10ea2334185830d116a047421186b50d660d241c781f50ade1e5c0d1870111e21fca6f9c305055a37ca182cd010c420fa41f68c4f184a0c1414985d7007a10141078231047248f2680c3e907d60fb46808cad051a30ea758c42310ee20341134dd981fa3762751c5d71c8f00f41134de98c0611226ecc693096500260048e729b9751144634d098c4248e41308e46801300246f04307870e37646e580f5080a0fac1f683e703360ee41d88de51b7a37a43ad8d09199e0c1c14b4dbd88f618c433042978c42083c1f483ed047608e43fc87ad0c5e023c1554295856a0b3c6e5942b1bd1002670c80971d06399401e85d723f6201c46c8803107220649118009056a50b46f84009801237c46eb8ea31b7a37f4701862f08f6197a004c3871d620a5c14a859f00120c32758ceb10c41488e01e85d723f6200c41c88190c4203d491182b5070e0c342cf92a3852e48d616e8e56a44750b471d51fb8c4248e41138261056a50b47144eb185ba37ca735c30d10821fe2729c3c5061a20e442c405b841e025402d800a812f025c726c31d1c31025e04b85d71d0538ce1308dcc8f6f1edc2114df781de39aa6c9c01f01911fae3b08666812f3a0c18f87eb1b2637fc0878321007a3b0c6cb8ea9012e48e26c9c62104c237cc31082611b9a18841308d930642397a6c9c62104c200f40878df7044e394c6c980969bef1884130942d1c520ad418d8e46812f1a2c26d80f70816188410783dd1006202c40488950fba233425884b32436047435986b50db204dc38a855b02de07d43cb8701241223dc02b885f03a61eb404b85349ba7136c34592229b7b0fa41f6945c8fd70c7c6ff8dbd007a101431085f504ca043c10782251006202c40487dd10ea23346e984e3243a243c754889501ee1a2c90d811d0ffa12c425986b503ea04dc23387150ab223943f5815c9ba7374c1908dec9ba700f43108265044a043c754880b10ea101426c890f0642370e0738dc29b7b374c31082651c66089411080391bee50b41928dbc9c67374c40388351c66184ca2a4e339d4638cc726862104ca0ab416e82fe9d470fa41f6864528b93a66295846c9d2f48341104e918182156c8fd4e8d858a0ae47144e8980fe234c30f4e7b85f24c826eccdcb1bae3762712c73d246936ce3a192348c4338946d986209cd703dc1f483eb021e0c6434d8eb09c2323f491c4dbf8062108493a807e9b670fac1f6827d255518867128db30c41208631e8821253136d605b87ac9b6709d41f583ed04aa00341f583ed25d6095a6d7c1ed03b603b26d5c5ad0ccd367e006822c9b370fa41f583ed054a50e415146219b7e188446ac8d50b96172470848d59d12175c70f46218c423ae23e6c8470fc1188670c94550f9a38946df86210dee50f41f583ed28ce0de412b85ef1b3623541388db891ab00f446a4d9b87da38941f5837904ae168ca338dbf287a39ec7468daf0d8609c422a8d9e8c431bdca1e83eb07da519c1bc82570bde366c73d8daf04e211543104d9ba87a00f46cd88d5a47250944028db30f66115c95147cd9c4a3864a2a88d51d2e00f46cd9239101620143e687b31b56115c30f83eb07da17bc12e805500fd36aea338db89b3700f4202820d07d20fac1f6825f04e2095412b941b2896515c00680170b4616b46d582ab0d1a369c6cd88030ffa18f46da4d9b87d20fb41558da70fb6089c6d682b70cce366c1ec80c891ab38946df88d51d0650f4a2c48d59c4a3864a2a83eb07da))) (q (q (ReplayFast.packedGroup 6 0x2d446f8f43056e191478d42379a021754028804500be03ec2d6862f0d16133c2f780290816226c47487f909621acc37b81330be6110c21f8439046e237c91c82b704be18b47b386451e4908de6f38d60826700342d6850b089e01147a840b5805234042ea84cf1b820144022805f01f618bc345840b0fbe203490d811d11be48e40c88199056e0b0c05a800b026608dc2d088cd112e1ad435984b30e2a1e5c4838748846f097c2d685ef008a003411b866d0c8a185c7b2466d9e3232dc78646179be63cca1c9c09309023a6207dc20d04223c2c3228efa80bf0114028805f041a3c1202fc5cd0c5e1a2c20580fb00be1ff207dc04500a2200c78280b785a2237a02fc05f005217346e780cf0b5a1a2c267804500a200342058895096612c4285844f01f602dc3d684431e023d3c09cc2d10b9a185c46f40b781263c0c79b8f3d1e3e3d3c7018397087202dc69240fb8b0e1ebc1f0924d0e3a05cc42a885f01f61eb40498f030a6a066470140fb8272110c7808f4f1c0611ac0c880d103a5017e01485cd1b9e18bc34584cf0816084415f80fb00be1ff207dc2bf0422200c46f8d0080bf024410888191fae017c14c40cf81f6340202fc40b112a1eb425984b10272033c11e8443249a214402f40fb8f820c0c014804f008a133c32786430c5e1a2c205820d0baa1dd471680f701f6200c4048da11b3a3bd477088190ffa2334168891711fe3f5c35a86b30cda1c5c3cb86d7119221441c947c1808a013c680877501fa03dc7724775899e17540068029008a1a2c321864f1c5a202446686b30d6a1e5c106862f0816200c3fe88950b5a12cc25885870a161c542278e331e421b7e36f820d012223fc3d683e50cda04e4067823d08861f043ba4e339e4e3d4c04884430f5938b69108227056e3c9a702c603089937061668dc09c07484c9104dfd889e3baa6f2c49f0a8e37926fdc2cd044d37d6022804f1de137ce3b08dd09be3065c90d4ded8e4a14f26f2c53d0a5612046bc4ddd8a5635e25cbc741172d374632286669b8717bc2134dc1832e484c1134d998c8611d2680c04500a23c12429c64f08ed21260228f628bdf012c0228051009e00a400785e70bc610942ee81550bde136c7b1800f005217bc26d88491fc50a3e147830c9093003c01485ef09b6423c00780290bde212426d91c09093003c01485ef09b646fc13885c305a2088c40587d509b6169423a8853234d17be8158ef10b863ddc2f785a508ea407a422c57902fa160240fc17d0a8917be2f7902c90231e7c94047f384e251222f7c8111fdd166e906822282ab169c2d285c30b4600a4008800f001a102c24f859b02aa17bc3f98f791ed23dec106868b289a200c4048819119a245c7b8884508ea3dd431887fd0be63dcc227850b103e3dbc4248f6b2532485c1c283189093169c0088397242e0c62422c2c51ed91fce3f9902c903f09c434580fd1b8251223f9c5a50b861fcc7f7481184e20b441118617900e236430b47f384e20b44111880711b211d480f86178c62120c32f446b812618c423545ef8b4a170c77a8edf1dee3b34168868b2442200c4058809112a1f5446686b5122e1cd439e8ee71de60c6c7728dd90a5211dc2bf8eed0316024c24180c082ab16942e185a30052003c00687f302aa3c1434580f7081608342f78edd0c2e12c4259850b0a52113c23b8ed51dae17cc318852b0b423b6c466920f0d6a486c32bc735247d185e106889b112e225440688e1044a237c35a86b30c2e195c2d045ef9ec21a2c07b92211006202c40488950fba2334259921b0d6a2464294818b0e6a15fc7ae41558d1603dc2d285c3102217bc0aa82712472200c4058809112a1f743ea88cd0966486c35a85290316066439a84770afe46e48d082d110a5055634580f70b4a170c2d1840b211a207c10981550fba226490d8dc308aa01646b180b70f79207e2d2881f090620de23a9064903f168c6b18455089a418a0aac1550fb222546cc415591ce1a2c35986f9211a1ad439b8dcf01ee102c90d811d032206340aa8d01112e419c41f821306160c3440f86170c3a168432a8d62903f0e143cb8815103e17d402b82410b420b6c31982ab2089207e41b881f06a22114424884310a220b4430839507f218cc15f80910b420a643dc85f1019e0c041734dcf9ba6065c47387dd2435371e31982bf1fad370e258850b089e41ea2f7c5a30b8617bc2d28d9911361f7c90d8197063641a26ccc68b01ee340625884b30a1614a42278477211a420483d848308aa358a2f7c68b01ee102c10682712472200c40585ef112a1f7416884b12436142c05c844f1ac611548ca48118d1603dc7c382712472200c4058809112a1f7446684b324361ad4294818b0e6a156c4084cb786a6096a408c57f1fb91fce7f187f323811ec640887b08fe73d8c2e18029211e0b44138822310161f543f988538126120c05e47f398de11548d38297232d11ae241846a8bdf202c3ee811d0bde01dc63745ef9bce31f22cdd02b237e03dc2e180290d1646f48458fdf1ebe0834168859b11be12cc40588090a521f74466921b0d6a24640c587350afe46da2cdc20d113622543ef880d11c2047446f92390d6a196c03e8d6287f74a4c91043078d961d92182c6f327d90a5e2d285a3089a005c23a429581fa0c341478226846b00e41c380f50536) (ReplayFast.packedGroup 6 0x3b2c279854703ca0ca40998c4b06fa4b9c72a4e219c0204943c7877d0d0a3b3419a8e209cd316342bc857d099e062c2118e55a74e0302723c78f0efa194c3424e23837215ea70ec4091006202c43a8e991d023a3c711868b0ff919862c6880b100e1f5446c80c10cae19826f2c5f500ae09ac1204d8788fa3a2a6bfc5cb246122ce36d88008df7191415444f389de240a1c9c1ff0f420ff492992f686fb3a1474f8ec51d56135c74c41958b1a13dc4598906824b38041c98eb71c3a3a7c09284f30efa1e2c38784810b1a3aac2958d86824b3adc1c98e1d1d3e12042798ebb0b1e16346f28ec50df63aac2958e47032a35fc2cb858d032a22ec46187e710d204949488b1c824b16340ca812502c62e346dd819d1cea0fe469f837d0676300c1388e1a832b06540fe8b8d024a2c72723c58d1b09379676287851d56134c6f24441895e11043d64e238b1e17d42f98e2325fa39f270ece8507263adc75d85c9006e121c70e8dfd10ee1f5c74f8093006e02f472c82c3066a386a71fc58f1c4e4bf474a4e398082058c13d8e2f80ca023270ec4dd1d89385e027930087270e4c70087f11d6e385c3c28e1d1c5e38da706c58d0aaa383271bc9171d5538be2688de49c3b120448b80b30f0a07740f2858d1d0214ac6f28d850abe15846c48b8d03861d747458c8106820b447094e17922e02cc74d8ea11cfe121c2688e1d1d4a07740f2858d1af235ec2a6854f1afa385c5c44e1d922e3a6c7508e7f09a2121c7378c7c9c2f1d740e14e0d8ac236121c9c3931c011eee2e58035044d13f62958dd887273adc75d84cf09fa13d43dd8e0d1d3e18f41c98e810a56391a1c9c63d0902172401b842310da21dc3d7880d07260d0470b88b11ca9383671a8e371c7238fc2e480370a563a6443688951bb20cb471747bb89ea13f426787bb1c1a38747408e7f1d0e14ac3188e478726220444b8dd9065a398a70ecebb1cd2391c1a08e1c9c8f101448882d11c8d39a6202891110e2236443b87d710da1ebc24480371d7617147348e9e9cdf0b441a08e149cd3024c318839308da39a416883411c2d39a60498e909cc31d0c1698dbc9c1b3aec7528ec71d5e3a2c23e852b0b9200dc211886d112a37641968e688f7713d427e84cf1d761eec1a08e131c3a385c70a85c9006e37f4295886d112a37641968e0c8f773aec26784fd09ea1eec74280350b96391c6fe8eb69c8f172c72347bb806a172c16687bb1cda39dc7388e6f0a5637f443688951bb20cb473047bb8bc21d746e8441d8f761072483c6a503ba07942c687f1120d22ce3af8578915b1a2c6fa921a90af4b4c38043fb8d1a1f7c2e98405116a03d435a86b303ea05bc1fd830d0616156c29983b9026a22b4459884710ae1fb49f8805b26cd3b5e09b81fd0f324c449894ed58f0a1df42c685790af606ec3b244f189e2245a6d5c5a31b553b363ad858d09f615e2765c5e326293a6623e842289e713cc4814e47a6a6391a266c58f0b1a11cc238801f0b6a1332746c58d0af1214e2c680af10a5397e1ec87649c8716342398471001e16942174e3391e21c02716c58f0b1a23a26fec487084537d698186b49bdf1da419987629bcf04ac0e04ddf8d9a1e143be8dc387b21d9a6c1c58f0b1a35fc2a68d829b4307bc0ee85e3283a482c0764d9d8396165a6b0d35f0e8d340622b84551d0a3a542258449001a168c8f949038b1e16344814cb7899e138c26c8def1bbe245e34c84c4920f06f42bd4903820a131a474c41324ed21463b09228909321bc3d994748f8316343dbc64308e11dd6033844a8dbf321c641854d19011b5e3cc874a8cdb1cc40c383a88c2f1e6c38a93608bdf18c42e787b68a174dbc7d543fb8d221c5c18642378ac6063637e92d3262504e62c2855f0d5e165496986fc82670f3c95740fb8f4a48ea05ac0f50d1a047493e830c80bf340402f88490d16370c2678029041a175405a8df51b8203ec181813902660adc46f88031016202440c88950fba2334259921b0d6a1acc0c681990f2e1c543a489091202217c42794470a6904e634584cf008a003c9108803112a12cc2948477041a04e47aa413381f600a405a88490baa370c2678df51b82017c022800f1e420aa41cb8f3e81f702d442485d51b8637d402f868b0bde011400780fb05a20adc2678f391e420aa41c2830d1072238435a87350cce3d8207dc0290baa133c6e0820d0d16011446f89031006202c404880f107222543ee88cd096612c490d86b50d66161c09b8191031a1c543cb86d91e720c3418583e1241205743f18843109e227c3e3880127a64d9c28982e10bee0994067c05d048102d602780450169017e022804f00be02d607b8ef080bf370c42480cf0d16133c0228051009e00a4006805f1dbe3bb410685d5012603ec40180b481f716b4317840b112a1ff43d684b10a16110c6fe40b5a442089c77a82b70c8a3b8202fcd011092370c02f82130c5e1a2c2678029081617546e080b52442380c1fd88031012064441c88950ffa2334186830b096612c435a871d0276161c39d815d0dbe4fcc3f140b5909217546e1805f042618bc34584cf0052102c05a88df1206200c4058809112a1ff43ee88cd0962486c35a86b3026606443cb85f3241102d602282b705863ccc02286451e2d017e267804500a200a402f80fb1a0217546e08237101a)) (q (ReplayFast.packedGroup 6 0x505c1fc52cd97564b345d352e3a6b2165a47ac1fb269d21f643e88f4a5a70e6415452cd88662eba960cba500fa316295fc45520fd4ac60fd923aa52707fc9125291a622165a93ec4330a2549de0ff923aa4eb079c076523da5ee494c435523b8f424dc443548d391a601fa918c3ad078e0f545d19411176d46a623091a8a4531dec3c4870ea44b215c2cb5223988a486636d87008187030c839847f20dd030e23d8485210502fe0618001017d485e18f81bc91f700c447d5213830e1512908c0671c0923ee03f927511f547ee9698596a3df05ec1d351cf974a2edc1d98ba29f773eec23d8fb69f8311f47e04f6f8db6210c7b751c990ea243a8e3c1d503c203b27f4d189235a11f47f4514d87524f3c0c180c89c9700c422b80571bca392c03f5065840606f2831cbb720c62e8c0ea817b08023dca831c3b307722e949828b24a057019c2264fc78e2e4eca7d5cfab05920b1c7c64fab9f020b2c8354f7b863a0e9a7bcc0d91eef080c0764f7581ea06627b9cbb7164a0efc5d24f7190023dbe47686fc9edb02ac15348ad89b622b274bc5d11d2d0a5634982949a1347ec6844e03806a380a410c4091041018e0fe8062862b086c18a4f6b8b9e4892730c5cf1cc1198604886609cd300ec7344dc1806a370209cc7970271373e2e68dce8bdf11ec2f74f698a9a4faa7b3d1c91f8d3d960fc94009ea71e649dc4f4fa836486249fc1f9127d38f62eb8e3c9733153c5cc4f3d807248e274cc0371d3103ee1f480fa816f083405b4df1806637c26fec0371bf936f62e78dbc91970f544654f3787ca5112792c0d326f93c7e0b993509e33155497145958b0a1652776c5d71dd90a6615f82989aff00bc6bf4e0d8ad63832786c1f924b124462028910921f101448748df841a237a142c04305093c0e08987ba89eb13d495f4ef58b1a47ba779c37107b53bb601e841e930f261c17c82fb12ed261e4c382f7135d3bae2eb84df1c790a66048863305313b9e33b82a29dcb1bcc9db4ee18bfe18043c94edf8bba5072766c5731d990d3e36d834e9db7028c04f88169dab4c4c9dd849c9d9b12dc2a0c17d0a813b2610093cc9d8f01f49f44eb18f121e0c35392d49d5f01bc2254ead8c0e1132750c7910f12163c0a685251d3701ac0f84e918406035c0f84e8d86ca0de412b4e87863e0c6c0e04285850a49ca6d4c62104c609846d44e77a56e096c0a0930c9ce307ec0ac493f8a9e4c4a49ec93d127e1702591c1ff03f62c8a737ce6f090a11ec8ac4e6fa29a11fc8a44e5d8ac240a2721c67304b938f601e8eb09c6f028c1544dc58ef61e0c3b14db78f461c3a48ac207122a4f5c2c693ac9737324c3578ca4973305bc5c34b8b83f206825c3c1f903452c860fb936a922f1e749f3461f90d24942278cea710a639120ccc68d061506563ce81fd271a4ffa040ce3f080e07740f2858d0c260204278861f1bc63aac0928033022606540df8eb70332245c5908e9f10a611cc3e08e3d011e3b0410882bf091603045c68b8708821f3a590c52b09022e3248bc58f0b1a2e2c5cc854b173521be2a68b208c3f5034040ce1d1d0a020471f89070b9200ec210886f0f6606e430f83371c3609bc72c47cb8072484c91c41158f3a4fd2040c081022a3a142718ec4822b04542678e36822b020426c8e84810338fc08a85eb099e169c26285e71ce2178c76a939f0101045608a84cf085904562678e3f0b1e1634737891723a20204a2784c6810302046db84db032a3712040c113239e133c7218e1b00b2115420385cb04e2045404087cb100a397208ac2710b96083408a923910061eb474f80931bc539c67388ec909b63ab2738c4e109aa3aca48bc4cf1ce2245c75b84e11d8939c675b84d51d5539be26792c09cd3136474c4e5d84e248e272ac3390a01394613d92b89c97203c3e44e478b6a169c3334e31807a518a475c211055e0b744754e2b81460a9a711c58f0ee9388626884791bb9387619c8e009c2b178c9054d878eca15f2483c4511d09214610885c528a51eee19a8e008cc30aec0ce80c086fb13b448b41b98bea17cc71f4125824a1f0470741259d7616340928e010372172c01a87bb10a20b0c70a880b0faa0df43308ea51c3a15ec3c2877d01263a343b2818b0182241c6c34e1d8b1a388a330cebb041a172c01a82c31c2a198474f437d901621d427984f909f60df2428c1251c0206e43dd80351d76172c1068e511cba0b449108661890618c404984f30cc2133c27c84fb1c391eee01a8ebb0b9638847188e2b10ee203442887bb1c9521462c688508f770b343dd4e2b9d9638aa718cebb1c2a202c43a8ecb006a172c715c4f31d9a0df2710cebb09f63b2c01a85cb09e60df443b880d1cb2385601a85cb058609bc11141b9824a38040dc80371c1e3b2c7424e0f8f1e1df43424e0b8bd64b020dcce471d82388435481251c0213cc2c68e151c56382c1638e0f03721d842be4e2b8f0a07943c5804d067617941168329074e1a9c72a8e31058e0aec7154e319c960ac47184e558f1e07bc32282a5238e092417a4e15824a380472a8e6908fa3852734cecb1cd139560928e011d963954734c3351c2539567008e551c2b0cd470a4e55824a1df475d8e210b8e1aa42a381dd012639a43b084011906316c0ff87a1262622e49308e1b03ba1df409280931cd21d842008c5b1c02) (q (ReplayFast.packedGroup 6 0x1c4c11d8e6a87e3035415342ff8cd2170c33a845d04be51fc3c185a5291a0bfc36a867b0c521e5c2d1822b06c21dc499d83ad07e20ecc1df88350bce423c8e091bf232e1d0c22a91bb1ec64e7c26784f909d640bc8d980f70f9520d62f68fd506421b3c41a8ae115b64f3456748358f0619a43c488350a4a2294a3d93e127c520d609781df28f60e9c6294771a64240ac14446d58f2e2b4c62e8c1f135a26c41808c6518b6519c069883303fa165c2b183451daa203c11b88b7117210dc21a87710daa20a446e82430ffa1d1431982e885ff1e0c2d2867528fe523433d845d0c52097c3cb86f70b8619a4115836128ce0f7c99d83bf0e821cfc39c94b7211a46f475f82210df2201c40088c7106a22dc44982ff25ee322c6418b9b169e3c942b98c9ea6774cec0fd83f9256221944338c2b19163104478889301a604d490c849d08aa50f2a5bc7410e7e46e2a4fc3bf169d519e3cb8ad318ba307c6328c5b28ce30caa46cc5915aa31d495883ad07660efc6248b4302f6080c9e783a71c560a9c053830f01da30d403a93e0a8ff0dc422e48a59916229464c546783fa158c06993e10db63b5422a92248a67316417d8c2088bb11741f786750a6611729d9c1131c5606f29d5c2310e2e4eca299c6550a662ecc43ec2fb1855195655e82fb159914ce0ff87350f061deca5d92b111760eb41d98847298e0bec5d19063291a0e9a22ec79708ba2e945698c6518ba07f49608c59293e1874630859727c24f6c91288bb116e30cc0e7877110f623c4454845b28ce10c462f8305093e12dc631854d0a651176942867b0cea19a433e947f0caa0cbc22e46558f2e2af45708ad50ac618742c888bb11e248641af8ace88bb0eb43cb85c3066617b420a865529a62ecc63a807d0c3a21f422e46558f2e19545d98c2b18ea0d7c30e94b71881195635584150f2e158c0fe8591117622e443d88dd0caa52ac9d5845d06be30d222ec61d08b94eae139923184da422a32ac563060225d44bc8b9f17562e9c918883301a63b5432a93aaa9a71e5c2b181fd276a1dc411b547f8f2e51faa68c56303fa52baa67c717295623129bec0d303ea4df2a66cbb329922eb2a3fcc7b1846320c56b83e501a652c41e3835f168a312c61b856702da04d490a503b84e6099c136903aa3cb1e5c357947e8fef02e41e081190fed3df68f28f7ca99715a420b84928daf157432d86af0dae0eb416082af20973eac715904aa99307f409c86af0ee23d4aa63cc1f25620eb41d983bf183a2cec0bd83a706060c3ca458c1aa98b4ac41d6815ea98715d49965471a8e21bf2a60d3e1297f115490c54bd8db650623fbc65b0ade1d2e0d287f70e9552ee3ce8596a5bf4b7c2c95263a4c6164aa5cc14f06b952de1189200a96b1b0438754b3a95605b43f054b187a64ddaa57d3a10dad52b609d8510a95704d43f388f102ba09cc90c504d80ea0a227c7d04d05623e3aa54d263170d4ece1f186e127664f4aa53d3e926aa1f8c3b787b4a6af4d5c24e54a58aa211848b954a385820b1c7c354a1826a51ea452c433292a527c45281cd11221272a4fc137292a48ce919815ca93b159c1df923ca93715dc3b35499882e11848b841498292132aa4bc4311dc9525609b8512a9270c3c0995491861e04cca47c1df06b95236181830f1742522e09a834ea9130c0c1a7548787622c9298dc1f9076a4c6aa42c79d1099144e21986d90a254eb6430886aa3b7476c9d6484d83fa2132a41cb3d076230c29dbcfd5276d41b622b845520d9520698181af0ecd234e02c88d328e903fe07f8150a8ff15a43a5547d992e158c63e547b8f424d52917d22f10c535fe219919491fb00bc6bf845500b223f2a3cc15d240e1bf2a3bc7e902b93e667688f9908aa3e8243ec87d0e0551ae8bf845123293f3e7f38fc908a23f3aa33c6af0e053bb601e8eec9e3b00bc01e8f1ca8c743ac793845721b9033e2fe80cea8b73b1c9aa94598fc61dbca2bc84306a1514e7728c7ea89f07dc1df8904a89b1b046e25415a37a3f7c244917c9ec31b143874eeda82a3bb23e8c0350fa2516a05fc035017e1f463e88222851f3d848bf845323290726346828e834f4c5c5cc41a5834a07240d343078e2a23120afc7830ef60c1a0adc15f0396056a0d0c1cf0341512e1e99304a893158c5d4537d82da1c5c9be54478ace3c3493181a6a88b01c4756544382fe47a2a1ec79f11e950e62ef91e09f1b01b412d4f7d9efa3e32a17c65b1ed14d7ea178f6708a24d7c1658f82a867039c8f0542f9f0a0b2c83f5425a6060182a0bc6db28031e7491253f5894206529f9ce2b23c14fb622a8f84a123061c1d540c38186421483b847921214fae03882589df33be41348f08a69f01b49a750399e0a099c81c53d7a11a0acc82252bfa7ae4afc159904908aa410a7c6d04b05623e329ebcf0b05663bea7bec2cb05663df2973c79f03f64b9a9e6c6db02714ee69dd8596a76f3d7c8ed8f488f6b227c93e417582ea1ed29d6cfd51ebd38ce1fc8e3310c94e9e007801701194e363cb937d8db604d4940536fa11609a481c536b910607c29b3c79d26c307f42cb535fa12641fc2289076a6b32e845d99353826a4d529a8c00d26054d3e1aa825aa67749dc570532180e21132981c0a1035a032295fd093257e3c2a980c43327063182975cf0520e2114c83d52e7a7e2) (ReplayFast.packedGroup 6 0xb240d2415ba09619d43e584c90c4e3a8433287830ef6176c3b283ad0ec6151c911815b0ae24d5a264d04b1d4219943e586750f061dec3c484c90d921d943b183ad0a8e15c43879356a7434afc631537d91163c929abc9b524464c866328c5d18b6318c960c1fd29764afe9dd8f2489933a843bd8789296a1322911c2fb247a2eca0adcc6518be4b040fe859311761f9c0ad81191195132675086650f96169c2d287830ef60e0c365815f065e0f643b185ed0af64e7c214800d001e00440258ead08ea471c77284c90a89412e33a87cb1d42412c33285a52446177c65152238cea1f2c750904b1faa2f1c0fe86650f061dec91186c10eca1d8c1d68547247a164c5dd88bb00fa1f9c9f4813506ca32aa911c6750f963a848258665179e2f1c0fe87830ef64d64a5d88b924c2488c36487650ec60eb42b88577256233245ac80b91731488e9ac8fd5178e169460a8ca3082e17ac8bf917d059218749588bbaa097199433a8fb1983e53146154ea18f960bfc33a8bf106f219d417f87cb17e208ac33487cb05fe19d45f886290cf63ec482582f91a9635740fe8d5f297622dc445934b086234e42d28ea0a09719d467d8ccf17e2169495883ad05920b04157822b20953ec66178c6906f23d8663c8c8f0cd2329c0fd87a10b2e22dc445934b0866327421888bb11e232a47b084551dca488a7b0cca719524f847728c4497e33d847d882f905ee2fc27d8cccf05fa2f2a7b0cc2f176e0bec6344ca3a7e62c8a3e5c77b0f1219f43e58f6127b2328a78acf1f1f623c92651d2bf05fe1f2c9908ca31d7f3c549424ca38f0619a43c48c871952329c647879d03fa165c45d88b71146222ca4a8f2526964dec64e8ca30862117c25b854503be149a3e5d3d906ea0bfc95f820b250a168c33487cb26423afc64b8c871952329c647855d03fa1e7406985931daa22ec21988f1193a3b94a608c44a64331e417b837117fd2c8e59193d69d8f04d476352bf8cea0bfc94291f504163afc9ec8cdaa45f22e405c9261263547d69ec8c2ea1c3034c09d93209ecf33343578cc49a771e5c1de81fb245e2f7260accc505fa2f0a605c13711e92be61de9276958f2b1c17b8af8978f2f1c17b91f4978f332c17e8bc697bb0ef44824bcf99820bf45df4b358bc21c3a3b8c3e5181630542c5879729620d7c1e38b35179e4df45ee46cfa74250421a5c71711890bfe17f86751ece1b3c1a586d795f20be4587434b8d9e3d9c1a5867d0cf60bfc33a85a50cd21e6436b82f916062c1c582856326ae164236bc6cf069619f433d82ff0cea16942d1877115d91b3e1a583790d9e3d9c1a5867d0cf60bfc33a85a50b461b5c17c87711a691b5e367834b0cfa19ec17f86750b4a168c3b88cd88d9f3d9c1a5867d0cf60bfc33a85a50cd21e640fe8d3b0ac6438417c86cf1a6e352406992bf1da91b3e7b382ff21c20be43cc81fd1a76158c98988b911ba221c1a5867d0cf619d42d285a30ee2158c32d85a504561b5c69886cf0bda105424980b3058602e47be8fab16da0f3415250e185fe3d9c1a5867d0cf619d42d285a320c632fc3b8c22b0ee23a8269dc1fd0f323d9c1a5867d0cf60bfc33a85a50cd2438417c8d3b1a5e165c9abc0d3116e222c24e92bf886208ac75050e1a0c633027b3c37106952b162308715277a50144844ac388c243821a5c2ff0cea0d2c5628abf957e0bf417b8aea957f2afc17c8ac2958b082c942834b05fe19d456282f71d7e2bb2562c20b250a0d2c17f8ebf15890d2e33e867b05fe19d41a583751faa3d9c17e82f700fa332c1b286df026a32aa7b3cf67178e47d617c8bec9ecf19a43cc81fd0b2e22e44438365257e0be45f28be3179a034c32d8563026a3b5436f845508a647d424980b31ecd4c8621986e126ad0d2e33e867b05fe19d41a5932126b34d6417e82f719994d665e482f917dd4c867ea86692642187417e82f71982196c8de53219faa1e5c1c192bf05f22f945f68be301a607f42b18ed5086210cc7728be8a57f2eec5e39063877a4ac27eacfd505fa0bdc65f4fd5977a0be45f0434b8cea0bfc942834b1e2b082c75fc67d0cf619d42d285a30f960cbc750d1e11c56039c65ad2bf16470ab416290e686970eb41a582f719b233440fe93330e2e0f1c65a434b875a2fec5f981fd26661c5c1e38bd685ff0bfc33a834b06e22c8c1bc8ae296470de42d2878318ce3294591879b0b2e22ec3f383612562310c1d683b3077e04d462a8b511ce24f3c0bd820327650d2e33a834b1d4219545694ea18cea0bfc1a589b50d8a3a8403e88a50f3207f42cb88bb0fce0d940ae813518660bec60d4ea18e6a16943c1877b17662e943cc836525624d641d68f73239e01d4831820307522e6e71582a7014e03b24dacbb518ce0bec61648a598560bec63246c58a662e9a1a5c6690b8619d417f877b069619f42d18789114a2af45668ad715c60da412b8acf04621c3c2f386c515b6105c85b48a58cd2170c33a82ff06960dd41af8bb5194a310c03e8835826a1b7a3e5d02b08921134006806b0f963a82410c26f04c23c523e5d30301d91b7e3cc93548dab1cd436f85570ac6327a2fcd44917650d2e56a8c75184226d46368c7718d62e9c2c2879903fa158c1f280d306d24c4c76a8c35117622dc09a8231108e20a444587c706a20d2c174849b071e17e436e882088bb))))) (q (q (q (ReplayFast.packedGroup 6 0x4fce36d88bb116e52ac9f954d7967a306c61c8c3129aa159c1f280d302da4c049f2921486971e74a02834b192f325c5a9434b8db60f8c3ce81fd0b0a5334a6494ab0696313aa6ac9a713464b52a63c8bb262553164ef89e10b8152264239489260153063ce81fd0b0a52ec93b9291116e063c3e354b7908e26bc4d98c3325aa04d499d834f18c20c0c98054b598be51fc61954a98ef60f1ca4681d5080152363388783074e0ea410d8313054e008c96a4c97988a325ca3fc13515f1519e36c9418a89b1e0c1e693cf272206f2a24c7830ef615dc35d8762a80b310461d94c918894fcea0c8ba2a7cf05ec1e6830f074d4f8e0fa9313117622e43f39261034306840ac4e5f8f061dec72f490192021d1a464c8ab11914f5e0b38544a7671aa428253af83fe1e842cb933b11754e8618983a6a7071e5c35786fc9f83456c7e0914ea6df005401180c88a8312f42a0535782f604ca465c8cb29290f263bd866907920f5c568941915c94cee47885110d524f9a988c3370ec94c063c1878909721afc3534c9d8eca327296fc4bd0a7949261988764a45f530c65052238f061dec93b86fd075a1aa439c8765188942fe4d789b30b8141f625c814d8a46147c0a6844c9f63104c207851e9d7f0c0c1d34cab924a249c2e04c1593b227742e04bcf937e27042e04bc993a227542e049c3938627142e04bb9801a005c58dc1af01911b8601f808c8a231b8409d87830f12228c4238510862f0c5c1d34af983fa046498892d0936304dc0ca93e709b64a424d6d07d08a641d2465c6d9113e23b438048a59dca2eba446c219042e4922419d36f04de20ca288c511275e127c18186a69067098485f470389724a7237fc7030ede1bfa3e5c53d030a11d2364cf67199d0e0660a82f705f22f9a0adc2fb184903c6078883302b61b241bb83808d93056c1bb80f1106619d42fcc8a517650e0633a8bc681e303c4419815b0cea0e042fc825f06f64d622fcc15b06ee19d41c0815b0bf20be4078837b179117e60ad837702b620cc078837b17dd0e06078883302b619d41c0825f06f626d21c0c15b06ee056c07883810d9207fc3d088330cea19a43c48bab136a034c7d88ed50a8e17e45db866528990e0633a8c2d07022e7a364c0f11066056c33a877b0cd21e2460f8c5d18ce189c1c08ba50a66316c911934b111622dc09e94b518d104f63cc87ca81e31e7441986750f061dec078813d05fa0bdc660867b0d92333c365815f0ec60f3c1ec854719662d6491785908d9304f433a80f105ee0bf4419815b197e1874660879d0ac6164445d88f124320d8c655413d82b60ddc33a80f1027a07fc17c879d10661e0c3bd8bcf0b2e22e49308af917e21994365815f0ec60f3c1ec854717722c9c05c8b20827b056c1bb867501e2056c419813d0f3a3f545f1888d17e219940af86c9079e0f642c88bd5245e2cb2446cbe50f3a19a43c4888d163504f61bb8bba81e31e74419815b0cea3afc299861d01e20bec0ff92250db60d8c60d40f19d7e19d4419815b0a6618743ce858502a61e0c3bd8669183e31744d689b107ca034c96f8c690cca1b2c0af88cb0ec60eb41e781f90a8e311c2cb8ed502da22ec45b88b9086e10cc3e388f1111649849bd8b8b034603c404980330f72486409e52df9066317433a8c1f1d7e056c299879d0cd21e248258591116e222c9a5922388624c02825c56318b53afe0ad837702b620cc75f81ff0f3a19d43348789173e2eac2cb88b711164d2c7d8c43127064b3275fc37717493a861d987170d5e1d1a58dc591116e222c9a5843108664e0c5f446c98a8e15746e286c917cd22362b18be290670dcc0ad47cb8ac616423b6cbab17523c945d844e78ace158c5a244e58aba157c64341a795d62bbc5598af70f4207fc05c81a6860307e418042ffa952164a0adc67b0cea13940ad82ff09ce2afa17fd3d909ca056c17f867515fa2c6c17c8ebf162513960ad82ff0cea1e0c3bd8ae5159a2b6433284e50d922b8456b87630a8e15c42bb8adf15623c9423081f9111a222c45588b70eda2392272c15b05fe2b9456a8675159a2b64069858b07ca169c3c186690f122b6c9ec8ad315ae2b8420b855d0f4207fc2cb8ed5117622dc2188433113a222c56e851f0a4a4dec0a4849f025e117ca6184e50f8e2ac40c7923a899307e42b092de860313242c9415b8cea3a84332815b0602139e2d2822b1945132645c80b924c22e62180cea10cca056c12f87cb0cea3ec418086290ef61e24a5a86650992531465286cb0f3e19d43c1877b0cd21d941d683612675052629281490a3d13260fd87830ef631d46358c6d0f42132463786c90ec6151c2b89313257e31ca264c7a103f61e0c3bd855d0b2e22ec45b88b9113a222c9308f2526f631cc22f94c316864bd408c8c49030e151424f84e709ca1aa423e8765075a0692180c6650b861e0c3bd8c5918ba0c046328c5b106607f42648c5f0d921d8c2a385712742164a264c1fd136226b43c186690aba105c2c988bb116e22744458f2526964dec631843508be118ca6187fd16820464272868b09d1056e825815b05ee1f2c17c8be50cea3f547508665178e2f8c0fe82f705f21e0c3bd84c917ce1b243b185470ae2164c95f8bea899307f417b82f90aba105c2c988b71172222c93088871e4a4dec5f5845f29862cb408c80b90926) (ReplayFast.packedGroup 6 0x222c9bd8f2508be0f24650438b93b2277496a8ca50f061dec64a92f518aa1af41e789ce87133294a4e8c66860f0d2c33a80f1060e0e241c585f88d2311840b9871d249a1a4429b438b98ca30ac1c58b4f1916162c4e889d525aa1e7c1ef87830ef619a464183d928ce1af4978876718a6327c2a38f1f0e3a217c38988c68717322c06989d113aa4b540fd879f07be1e0c3bd86bd07160d8462081350ff61d9c1d683cf07f2314c433816d1e6d1fee6418c8b0b1627544e885470ae2327c0b784610ff61f8445588470a620d3c348c49f06063ac21c5cc8b0b16324c08c8361188204d40ac87e310861f1c1a7816702da0c0c0998c5287130c1c3c1877b07120f641c586cd29350e2e1a58307071219cc33883d90f3a07f433a80f10ef6269c4a8838b0d521af4a6a86db0dfa23dc45f94ba87170f7c0c5879d03fa161439a87830ef619a43b392f10a8e48f498988bb116e1f9c423888b13a604d436d8159069e200434880f50716394a4a8c0f10cea519c3398671069652cc5a586bd13864b5420989bd12a226ac77a855d245627325a5c67b1cbd269e1ec8c1f135e26cc2e086bd25e24c824a8c413081e0c144e446d589863bd21c4c1fd060e0d2c33a80f10daa269c1c48951169a2cf409a93af29764eac5a54b4d8d0e1b34267879d03fa1cd433a87830ef64ac41d683b10ece151c2b89313117622dc3f3884711e2222c4e981350db648640ac834f0dfa171c07a830d10f21ad24e9cc1b187230dc7928c3e92a319cc33883df179e535409a895125aa267c5a6894e92a30f7c4d08b4d12a10e261ef879d03fa16143c1877b13a61af495883ad0ece151c989857b1176230c4238c51189e2cfc59e8b3b168e04d41a780d307121fb2627c3b1186251fc6274c5186264e624e9c6730ce2270ca6a813515f225444a792d4934f1e740fe8b41296a52dc45d8c5b0aca4c4a36ac67501e21e0c3bd94b30daa269c36692b1075a273e33d8764934f1e740fe87830ef61e2495883ad25be269c35e83110ece1a9c2a3849f262615ec45d84c311464ffc6488c5125ea2d2a4d3c6730ce2270c96a895125ea26aa36ac79d0f061e2460f89b325aa1af418886a70daa12f499046d596821e0c3bd8c5f02322be42b0813727c631841d684c30af61d9a183c34b0cea03c4334830718ca27444ea85f9194e1e7c0fd92d51916162c36a946718a60ecc1fc886128321c4e36d836118811b562c5868718ca07ec3cf83df194e30ac4e789d30cd22d3c1df83f910ca219c430884711e20d8462081350db64b9c1a78f372832200411d81690e2639ac35686fc860f325c1a5867501e23dcc1838fc71ec219d4101812b209603c47e3879d0b0a19a49f986d5134e4eb44d553f38f3a16144d189a9275b1b6c1d993ac8dab19d4101812b209603c47e392d50daa0ecc618813503fa4ebca5d8c512757522445d504b82f651327e3c79d03fa31a4a5b904b298d1b563c192d5247a1b542a38540860f3dcc64b834b0cea03c41838c4518d22d4c6178c8f07c604d45a6c0d329810c1e3ce85850cd24eac1ef949d167a25444a781350db64b54183830306260d3c7e38b3e860f253c4a892d50d7e19a49808eb1169612f4288830716994eae3ce81fd168252dc2b394c69ee7325c1a586751ee64fcc33a94b30f064f9c3ce81fd0b0a03c433493ab280a104c20789ab060a0ecc4e4886b0db25336a0c8860a967267c1b08986a80b1e0c9f3867501e21e2496a83110d7e1a9c25e86d5076630741b082fb17451b5636a923ca7571e742c28669135e26cc8258c4725aa4c4c18888b726024eaa7b9cc97069619d47b993f386c22fc27b9c0f10f061e247b9949d12a2253c96a83110d7e4c043538b4b093e06527b9c79d03fa1e0c3c489af13662d0496a856706221afc98993010d4e22ec630849f11464ffa7b6cf6d074d325e1a5867501e219a47b98c9728ce4fcc6348f619ec230ba9f9c1fd280a4fcc09c86db18660ecc61854058f3a1614a0294c90db6317c62793ada8324eb2a33c17b079a523264bc79d03fa325c5a4cb4902721b6c619949d16794eaea338c609ee719d41a587831ee64f9c1b093aaa7e7317c1d98c4ea75707f45f893f3239e056c357855f27554fcea6694c902b7056c62f4f73869619d41b081fd17e22d24a6486af0abe3dcc9d5c595117623c437f861d0d892d2662f949d16914b7e3388783061e4a1ea4683a51937060c153434ba7b20d2a273c8b711163c949bd8adf08be0f262b892de86970d2c5718ae10f3a16140788927124a4b5433a8acd0ef6082c200866915ca0d7c56786db07920dc4a54831b26022af456893ab15b90f265718ae10f3a161456d8139270607e447683c915610d2e1a584e727b232a2273c34b06be310c09a8ca50b0a03c44ee89d925aa19d4616877b04161004334879909ce32541b894a906364c045da8c552756326a273c79915f252c45a8443f887e4a1a1a5c67501e20d2c1af93d91882322c2c589d513a24b54615877b041610043348ca70f2e139c1b894a906364c043b88c5327563262273c79718821b6c3348c93270623b4a0c83c718a50d2e3bd820b08020eb433a80f10cd216140fe879d06be52c49ec837129520c6c1a584e7188a2d4c6178c8f176e315c1f1813501a652ca273c79d03fa161433a80f10cd2535c9f984e72625)) (q (ReplayFast.packedGroup 6 0x3fca4e1c9f325a91ed633a80f10cd21ed4a5894a906be0dc45aa8b5f16b62c9c5ab83e30db61e5c2c281fd299d1ed63bd820b080219d418380f10cd20d7ca54837106660c6c4e18a03140a33ec6728caf19724b5475887970b160f8c36d87b50e2e127c67488c52602228c9ff8cf0938707d43ce8951138632c45068a0b19da2f2c96a8eb1295612f445d893f19ed270e3ce81f50cd2159c98988bb116e228c45489c313a6273c4be94ab13c5274e3ce858513d252f44f249cfa5aa3ac4980849f097a4ffc9d48cee93872f0ca558cac936b159c98b8f6492a31e741c448b38c920a921c4c1fd0ac20e2408c92d115f20b1c45c81cf24c2067a0d0c3bb023215ac0d04555877604642aa81a090af196c6bf47f7a6be0b0c7e747e1865e47823dac79703ea0464357834a8edb1abc3fb4703856640fa36ac32f0d8b477c95246b9a666350a32ac2c5055a3ff22a0c3cd0a8117e60fc9313117622e4423926106a2073c5c3438995f2073c1c44541862647ba296c5730a8114463c187891a0a341c67f84bd06261a9a1c4c11925c10da6a5d86d910ad0d3e1a7884b108622fc3f488ed0b2a056427086fc860f0c1c1bc836906f60c1a1b4c3690cea25442fc43698ce619c4183867501e219a43c486d507122b3432a8cab15b22b54569907d06d22b748708ace87131e2407886710ce607f433a866907121c0c362907d13a604dc288807d26aa4fa4a3d876f0fc61ed462e4511974a2e7c5d587a109cd0e261838369060e19d407883890eda04d41f181fd0b0a19cc33886690f1222cc11889b518da269c06986b920fa31c4288888f11761f8424d859302ce151c296925518e5269e4dc89b70b8122ce1c48c2100fa2b6a3b6c6730f1230d461c94d500fa41f49f294a718790e2633986690f1225dc4bd8ba71742270c1c48bae8dab0c1c33a86d50caa0dd456946d58ce619c433a80f11166273c4a887030d8a1b5403e876d05f630cc09a823128b51db660f94a118351b560fe8669174a2e7c5d089c3175e1e8491d81350b2e0eb44d388b708ba222c8e786d50ed92b6e60d883523e9273e5d68c2518de30ec11889b580fa04d49aa945927d1269e5d28b250f422be24a8c375060d22ce1b283068e07269c85f44e788662b6c2cb43078cea0c1c273895106ee26d2273c95109ce0c1c33a80f1139e1c0c334836b116630ac6208c8b1932438463a48b38cd22d244598b4d0cf61b643ce86690b0a0f7c0ff8597116e200445d88f111461e0c3bd92770dfa488c1d686a90e724d0c3b28c8e969b26e44db8c35275e4b52459c8b318b12d263ce85850f061dec3348c61187a0f7c0ff86db0b2e19ec93b88bb116e0eb447888010dfa1aa439c8c9c95b74eec9a547038ce61e2438181451f62149496a89d5803611324e7c9510cea17e43628adb13aa273a56dc6730ce2139c183867501e21e243818fb1134e26bc96a49cf8cea274c339867101e219a445989a7275e273a4eac363060d274e6308baf05f6309a4e1cb9f21c22eaa459cc1f18ba31848708c328d771d6c33344e792a2139c33a89b506ee0c1a273c30712a219d427383770bf1139e0788675060e254427386bb11660d8c4e1837701e219d4a3381ff07be1e742c287830ef619a44e786db02722fc41ec86bd25e21d9c2a38591116e222c40089d305f61db24e9cc1d0e3a30a24e1c30712a2270a459c0f10cea1aec0ff8363169222cc4e187fb13aa0bec1bb8b2513a62e8a4eacb3b183a274e2b083b12479273e60d82fb1741270e33986710cea03c41bb89a7934e17044c3899e934f268417d897a916719cc33894c516a6158491e83ad0762117462b46bb935e19cc33889b30b820d8c61986db183e0f9462e879d0b0a1e0c3bd8669134e519c62388b318d20f6435e92f10ece318c2a386bb18b522ce35788b2934f1e244d786730ce226cc2e0836318661b6c60f83e50f3a16143348b4103f24b445a488bb116e31a499d88010ff63184623871d18c6130c94e44e78cea0ddc273495186e60c1a464c26d1e2522ce3cb8c1f188e30cc1f287170db63dc23fdc3cf08b91aee2c58f1f0e3a23220d0c1f503420fe2273c15b17591176338878306264a1a1e4c11903f60efc2b689050343219443387e70fea06821c4d07d25a905a636d813507ca1e5c0fa88430f8e20049f8834f02d211721a5c1350db651c2183c67501e21e0c3bd866906960c1c5668925124e2b8c5708ad325aa07fc56c83c907122ac435d879d0b0a0f945728ad50b2e22dc445934b086210cc56e84b91d9a0c1456f8acf0e2a22ca1c4cad915a607fc3ce8925124e4b543c1838915ca2b5c2b284e726250f2656c8ae115a607fc5718acd0f062b6c1e487fb15ca2b5c2ae8595116e222c9bd8f2508be530c56f47fb95a607fc3ce855f0b2a22e446e8ea128ce2b421e4cadb15c2249449392d515a62ac42b0838915ca48f435e8ab10f061dec1d683b10ece2b44628857a871352745694307869619d407887830ef60c1c4ec89dd194a4b541c48b5107921fec35dc5770d76370a3fdcc671952519c62a871387664ac21e4c38916a232346528c670f4207f46168783192a0f242cb8c85116e222c9bd8f2508be48ba1e4cc671952157ca338c5507170ecc91e4389985a32346528c670f4207f44ec89dd25aa1e0c1c48ca9071632142b29313116e) (ReplayFast.packedGroup 6 0x1e5c3c8878f0cd214448ef92a5018e03840d780c503e2130c10a91f102d20edc14690d48d2329545118a450a8307f41db93de8a2319c416f80f1060e06841f282f9022a252c188857308e2199c33a9467116604ac10181bb03623df410a8229067a47cc959850525aa1304a0180b123d203b2261c671097b19d4651830688bb482c28343118f2e25744af92d516f207f4188845d116e52ea22ec95f12ba4b5435f8b710b1619a4a0c880116ca1c541898add16ed0c4636c86db16ea2d84188930085bf252c18381a105f203c416f8a5d14b64b5469c8d4b0ce619a43c48d5d0f3a07f42738d552976053445b84c3111635647928d4487132f945f5898317c50b7e18382df076e0b2415783ad03420be408a86710cea03c41c494671166199c873438992ba257c5b2845d25a90b7e18381a105f20454338867501e212f433382df28ce22cc1c4828d0e2e439c871865b0e7a35047a98d3c85bf1e5c5b98b7905be2dba25ec30703420be4338867501e2199c2c0946711660e2414690d521ce06ec1658f9c87131e5c68b8d1f1a360b7e32d86af29a105a668f8d191a2a34740fe84e6822b07d40c58671060e068417c80f10f061dc43338389022a35745298a551a821e5c2b792d50172196c4858d1f02d212f40c3854523ee497c1d483ab06463df20b4cd411a8e15f46ab8471235104561c480f1060e19d40d082f90ee215040fa811514ba296c6a292d50172159418094bb1ab222e425e92610d7e3ac498d83131a4504563ce838901e20c1c33a81a105f21dc42a081f51386159c98988b911ba04543c182df0eda4b540fa879d0ace4c4c45d88a3116e161426786bf02d214441888eb126021a423b6c413082229449098a228d23127c25e93ff1aa10e263b8830703420be43488d5d1a9a0e246a046918316160433880f10cce0c1c33a81a105f21dc42a08ca30d0e15942b38d448d0f0cbc8b042df8432086c5279091144105a634388f1108e19a436d921929164fc499d86fd0b8e084c18182df02d24c0452645418ce219cc1d683b50782297452d8d2308ba17021e4c56524790e263cb876c834306849ec8389034219d41e494b116b90f261c4867519fa0c1c07881a119c6196c94283ad017233e42b781f50f3215044858cba8713252c0d0c675060e03c41e481a1199a33e4671838916ba1a441d78ac28d2307ec67387a10b2e22dc454884f1412281c96a877b28ce0f6435e8cbb25e21a4467a43898f4207ec5048a0725aa159405c93131172498459087fb197506861e48675060e03c40d0838915f22ca41d787cb28ce32e23e5c7cb12a92ca667081fb0f3e03c41fc886710c2217c4278b5b1406281496a85bd0b7633943bd87fb19720f6435e92f10d2233ca57cc3070712068407892b1075e2be44aa946713d2279c96a4af98f962b6e35e8b4a8f971fec5ab438983422d6466580f113da27ac96a8cc10712331433d9448871307f4a5d88b7115203c42ae89ed13d64b54661877b28ce0f6435e8cb325e23c7c66441a1860e03c40fa8af90f3e0eec1fc88670fea0e240d08a03140a4b54338878319c202e43e58b210ff632e23e5cce10a8e156467984bd23fe2b6a0d0c79f19c2068467443898f3e07d418383bb07f2219c45f80f10f060e2491e893f0a8e15943e54af9860e03c46608ccb017227b44f592d503ea1594a5d88b924c21fec98d8cb292ab254c4aa92d4939f1aa437f43c98cea0c1c07883c919fa273c5ae8ce319f233341de81fb26661c5c561d4671975273e67e8ccd077a07ec3cd8ce30cb602e42b7890b197633e42a0ca09140e4b547b4944719ea04641898ceb097a1afc75843c98cea0c1c07883c90a822d7c67d8ccf25620ebca338cbc8a8303c41e48675060e1e5c2a08ccb03f60ef45ee886311ba273c3c18ce116b6280c502865b25aa14b467985572779273e18383bd0cea3384674865b23c915061e48675060e03c42a0906303fa0c1c078878313d627b46618cc116b24b542b1865b0a5a52ec66488b908c23da444386c9858e12422a0c541077a532491e856319b915063c189eb13da1b246628b5925aa1d2c2a08cb28e971c5c1db8f52879319d43a581f5060e03c46658a0319f628143cf8bdd25aa219443388a310be0f246748ce10cb602e42b7890b1a7632e43548313139d1d2e33a83070e96333c1dd92b08e971e740fa830701e21e0c1e08567262622e4461888711ba21a408a8bdd199227ac4f68cc125aa196c05c84910e9626d422f84bd27ad270e2b386791386215416587f52635270e1e0867923d650423a5cccf0d92331408c856d0e95252e9ec87708f6b04bc1ae4771860e1ed417b866912964a141b88771182d260e32d8ac292970c1c3da82f707ca19d4078877b0cd216140fe879d1306512ca54928506be0dc418d8b291672252c4a68b2b0db64f3496a8717118a2cc4980933b1665260e3ce81fd060e1ed417b83e501e21dec105840106be0dc4199831b075a0f1c4a88983133a266c6078bd318224b5475880d3026a12f44e18c1293071e7417b8567262622dc45c884f11ba19e408a8bd9130626145ed92d515bb12f475849c38a9e05bc90a41158ace1e7408a82cb27791ed69ec87b48f9733743e58add1385274e4e98fea95bb104c208853d14011f2e338878319be495425e87ca95b711d429e49d38566))) (q (q (ReplayFast.packedGroup 6 0xc422b8f6a8bff03a433e86750cf61e0c3bd8e5f0bfe1d9259bd10b2222114c7994b33a21e4414228912296372c8458d4b31a0ba432c15c912c9657430c15c90529653415415c90c496132c245b68c59076a3452590d1cb219a0ad482f4ab9a1820afc87f4771857647348664669957219a22ffc361065e17fc1448e430ee24f548e34b1ba18243fc15c905096271e0c3bd8dee962307e44aa4b0fa7764dea586cd1f076a3192585c54f1af12c2658483bb07623122584cb43075e2d9a583c79f02da0a42582c2150452009a581c7830ef60f3c33687650ed21b342bd4b01879e0ea2334c76d0cd12bf6009802101912bee0b7854f17151f467d7912320b2431c2e587d095f3175c7764af780f6057257ad121220a4454710911e95e74dc4928411982323972578c1ff0f42165c92993c295df2bbc5b483af169d2bbe1dd83b118a51f4615b87d095d74b6c64d92ae95d30eec1d88ad095731db40fd81f715712b9e786924726c91fee0c087fa95bb1e748fd891695b7077c0f380b1027d2b2e357855f27692b263cd83b31e3e4ca4a08424380ba090a563c6bd06852b0e90586be958304bc1a84ab783fe165a55ac8dd0e891dc63c8878f0ee24c3412e43698f3a0da224ec79d09392ace36d8a58955f1b6c42a4a598f3e4a4a3fac7f50349295e1df83c8949b1d0c1e249838faa02f2174c0d305d125560b682fe8d9f159c367495182f6485c1d3494b8306510a22dd2e308b524c601e8039202d242e3cf83f890af1b343b347fb8ff6151242ac79f1c651fee2a184bf0b0101ce06b80728f975334482477180da390a3b6c1ff03f207f455a46d7a2f63d7422991908dab438c16e90bc8d7f458c8a584571e7d1ae630384488d0f075c93a4669961e07d45bc45ff8bfe1824144464788a611ec2a0c5cf11f514463238474893b1b6424e44e78afa141a24ec433093a223c44588a3116e367493e44c38f221e3c04fc0a1013e07c21c4c7910f1e22cc1f8922680d701ac22641a781422c6a08ac1a7022a03c41c4822d0086081c33a867117360c1c078926d0cf61b52189c0ab03e10b7e17b8cc6835f0b1486c41a786ee04520d0c1a9019104561838675022a068416f8ac7060e06bc3ce8abf250a52c41e393d906be069c57e8ab315e62b9c0fc93cc835f0c1c55f9285078e4f641af831b060e2afca5880f10f3a069c494892b25aa4c040d742df95f60bdc56441af8b0a0c1c07886690f3a069c494892b15fa2bd45748ae725aa1b641f08717267623120d3c2f7155e2b044e18aca83430c1c33a811506e219c407886d709ce19ec0d08427194606bc26182a50d22519c0d341af835e0be4577841715e506be58284171611069e55b858123720b2434341a18cf60c1c1b881150cea1b5c07885110342519c0d781a70d9a397a0d7c1a102fa15cc29f81ae834f069c17c81ff15fa2bbc57b83bd285d069e5898b05161a2c042b1813d272a3c7a0d0c67b060e0dc408a86750dae06843ce85110f061dec16f86cd1b8a1d942a38571075a16440d388b705f2222c5828f2516190b7e33d830706e2045433a86d70342139c28886730cd20c4c22482df15fa2bbc42b8af486271e741898afd156652745754313860e03c417c893312622c4c55a92d513864c041898b008a232bc417c8b0689cf2bb417c8b0285bf1e7417c8b07156a2c0c58581f909cd068657d82f91621045616f8115060e068417c867501e252c4a338a5914ae348496a8adb1abe0edc38b8d5b03fa1ae2188c413081a13fa16fc115060e068433a8311022a0c1c0d082f90cea03c41b88b7b14b2295c0fa92d505be1fec6ad8d431a4202e42b2926326350b7e18381a105f20dc408a8d5f01e2295c52c92d51a922dec16f8d5b05f234dc0fa86690f32270c2738d211aa60c4c98042df822a0c1c0d0867505be0c4617b9359166e303494293d9078e07d41af8c1917be2f4433c816d026a3cdc42a42df822a0c1c0d082f90cea03c41b88b7b14b2295c6a7811925aa0b7c3fd8d2116d605b42648d5a85bf045418381a105f20dc46a78b7b1abe15b433d85811a86196c8dc41158f061dec08a82df062215dc3668dc286230c1c0d082f9022a0b7c1eb86710cea03c421386910cf6328c72f84c3042a1af496a8a451496105c52042df822a0b7c3bd867b0f061b343b2832f07110b7e4a5830703420be417b867505be0e045968951178d0b7e4a581150ce20c1c0d082f90cea03c433d867d084e328c11483110d220b7c26185410a22039c0648119002e34c475691da8d2319c415282a7079e02aca46454181e2109c18382df0502130c28881191a7a34c405c94150a5b115c76c451196de2dcc20b8b6c8987436c159917e897b0f3c1524311842a0d04194812d004a041475842dfa05a0acc7fc4169803e04b208ac30703420be40788783022a0b7c4a5816914ba296c6a58b7d25aa14b46ae8d59258235120b4c94b05be045418381a105f20bdc1f2867501e20c44a3381690d2206bc5e38bd50a822f8a0d7c12b01e206bc0e2920b0712085496a86bf0a110e2633d84c2835f19ec078812b0ce212f4114833d23e614220b4c67501e20c1c0d083e505ee0be408a82df12960c44a3388b30ce215cc333847102d22f54146838882d30c1c0d082f912960b7c07883e5022a0c4433a94670d2219c433388b30406) (ReplayFast.packedGroup 6 0x33fe3cc94ae99fb465c26b918e99f71a2c2594b5584ce2d52455c7ab0d09228645588a0830b07e498f4181830a0602054c0a908e933e619583a699ef179c21341818302009a67ac7250a891cb60c393488e531ca439685c099e71754269874116e502b6056847682d3003c0b44cf18f523252677c2b91d4533b60b1808c99d717ac8f94ce98dce4a72185c6930615339e163838705ba4a82672c4d11c7902562eb809485cf034c1734cdf87d61ba43c94cdd8da61e241a8822f05e9333e06c92030c1f01c43074ccd8c4e188c2e04ccb9f1e0b0c1568fa49993474c12e4cc78b6e16a43334cbb9f8a3f342288fde935b32ec83689ac8c1f183c2264cc5a4fe089a65dcf091dfe1144780426590660992292c6ef0a4932861cd93be85e319d49018ca105e132e62d685a50c5932ce2ea942099474dac90140db802e036c12d92028d4347dc65184748d3b1a8434e8792996313742718ff0995f178c8f94cad9b3247dc651c0db102d328606d82a896eb178c5ba91f28d2f181412d46958d2e1a543c94c9d84fa4b6264dc7150aa61d1264bc0d325951b8e37286e30b813256373870e829b174c45a868d1be905262d185a7029a052426580190899324e797912308ae441235cc4490d7226263058792905f4edc4c440dda826009c06e806505e90b9e337937b105e0b9a418c58b07ca19bc41882e693ab16cc4ea49b7936e26e40134b399672441c89584e3200d32462a986af2061013e02784288c97192c2384c618f061ddc3424c5f8f3e2bce0ff8af2984f189c3118720905f224c4174c198c4a18a43904263841a098c02b943f043d2f4622a8e88969744247d9847d22312c4e2e68dd2960700cc6e74b0183fe39ea4d3c549245521262eb8bd08fa31c9c580477b8cde4d2a365c72529851a4630793ea8a23115442444c38d5250da220c407088108de3cb8236885b04d49c340e5a2f63f7423e91a0807f19ec60c8673160640ac28886750ce21a4401f86cb0d7a1b3436183330c5a10b408a8b1b1666269a01fc789007e19f45a5403f96061e0c3bd867b0eca00fc3398115063619d43488c27183240ac33e87d081bf010c956403f96061e443c1878f0ef600fc06f80e51626058426181f12902032200dc01300360232628c0671d59099682c912304ca4282627c5e32839305e0ae930907e92ff60328bca97b315642b28d90977334f41dd8b88969b2ff415a82cd1f2d2ce659c900b09ba400259cc4e109be4432589cb0301ca1e443c78511007e023403087830ef62c4c5dc876696272c0c288803f011a03943c8878f28492bbe60b8aee96072c0c34393d90cf6309c5ec8b030cf6309c3c4867d1696306408a86750d222c4c2a3851107062ce410b944525f20d4c5a687d0984f1e0c3bd833924912ce64108b39184d30fe18e835c97b705bc0b68bda8c13182412b4b75801e3662410c82116e930f60b680d3242930ee62c839318e930a62e58455182701645864b9b840e03b406c8b9a96734f646098b3923c5309e9ec8fb520be433415b8c1298331e0c3bd832f26211a463c1877b0c9222cc1e7869115d5305e59c9045057e3e1a609cba507262eca577d0e71fc20adc84645ff95de17fa608c207181f1a1c0b24c0d83fe07e45964bfda0820aec7c14bdf9f7a41a415b90d497170b745c54821a076208477c4bdd9d46175c01e939297b3081c0b24bd386a60d0a5e8c5cf0b92424a5e7c5cb0ba2175c8c34bcb8c1209625e0d25d0baa175c8864b8b84d6392a5c3cb871dd23bbc26b8ef6970f2e1c27184d91eb52e1e7a684db1e8d2d261318b4896fb431c15c912496f7441489384e320092dd65bc8f3116ea3bf25bccb79252a40ca5bcc27104c6428a5bbc0111b252dd613882651e1d2dce34586b4960719f45814b7185f22f025b4cf331dfa0ae478b4b6789ae17ba5b0c2b91c792d7679790a116ab098c82c4b07a21e44142298f2e960719ec9ec8511160619d418380f127222d547ea926d19692c0e33d851116aa2d945818675272219cc33886cb0d7a49b44d38b1b07b24dbc57e8b4c96071dec3c1867b0ec6144405993d916aa19d45b28e5f27222c0c3b283ad0ce64f5412c854716ba2d845834b5596aa3ab41ec93d496cb443c797845522452d86797912304d6428217fc1f905fd2d763c48db696b7432c87e82b520b92d562078ead0036057a5a6c6cb16992c1e5fe8be1165e2c1c5eb415f8f061dec3b2815f169b1af496a45559ac635946b48b7f18d634bc58a879f0aa92d2e3618db69693015c5864b398572479a176c2ed271d2c360178e1090a300ec27192788d230c843b245ff961a2de2288c67d0bfe19ec3398511205619d41bc81150ce2214436586bd0d9a10b43488b33224a431c7d782bf134d214639a87830ef61d941e788b3224a431c89391231f5e443c2e28633057e101c2f9865d11ae2144346831b21dd1f4689290c7224e448c7d7910f23c2416480290ef0b8a08443198033080e17cc9ba82268bff039c288c67506f2045433986710cf617fc33e8b130a221b2c35e86cd0ebe1a4421390fb1e5e44948829123239a115c4d345118f061dec3b283cf1166097c1b0832f0512390c00b8511224a44547d784830fa117fe33a8379022a19c433d873524be4e4433e8b130bfe50343af90fb1e5e449488a90c7220a448c15e863108f6)) (q (ReplayFast.packedGroup 6 0x4a642cf8ea91d3a0c3434c84ed0a7203bc265419181f2105419c800882e33ad470c80f9007a175c3c381e3059a121c1138ce51dd6202c7548dff0faa13d433085431bae38ea07cce190332399401e85d700b63af46cb862107ba3b0c346830b02e239cc1668d591006202440c8839119a216c0c887350d6203e40c9d42b1c7503e6346838706123f5c950830d078a0f0c1a383490c6e18ec17080f9032620420c8c03d1ab2202c43a88031032066473285d70c42064474c8e9d1bae0a6471d4191807a356440587d5059a016c75e83e907da0644155ce3b1b9219141558e9d011e11f405e4191899e175c01e8d59101621d42208eb50faa200c40c82cd03323994048838725323a7405d8d5f247d05c6761817100b63af42eb8ec30332399401e942b1c760adc113880b10ea202446687dd1006024434684050c42083c6cb83dd19661ad43cb867f1d7217d448786f906621ff46ff86370c7603d445a811d118e06442169476888313746fe430b9c3210546f0800906160cc4739430b80b63af41f693c71c760664732868d007a175c15a87db070e200c40482951032233475492991d3a190c92b94351abe51bc75a429999ce395a0ccc31f021e3aa40cc8ec309ae105404b85d71bfe03dc6e0823f863639ca0ccc10f1d52105404b85d70d520cb46ff8df709b20c9c6e08e7280b7105402d8ec303323994195810f012e0cb470c8ea9091237fc16884d91c79066602d8ec303320cdc70c423b85ba37920ccc23b1032200c0cc8cef1c7508ee0cc8e3b00b63b0c11d8e19047a0cf4739423d8c66188415e8387254508ee11d80b3033238ec2e78415043a00f415c8009044e202442d823d031606d40db8e731d6a0e1c526423d833238ec15c85cf007a089c40388d9047602cc20a821d0012011c02d8ec3047a36f498c8e9c847b0ae419f8e73070e1d0c14a92991d6a3aa474e853909e908ee0cc8e3b1bc208ec70c82bf091218cc2e7920d244108ee6f080370912066471d805b1d8608ec19e8e73032e0d046ff423b857e1884a1487cf103248d414c419980b63b0c2e783e903b6078c1f68dc91d3a11ec0cc8e73047e08eca168de1047a06f211fc037285a378211dc1991ce60fb41f48dc91d3a11ec02d8ec30b9e08eca168de1047b08f41a08e18847b024c169863124424c9c401880b0f5e1f5423680c10a520ee427a82951d5108ee0cc8e7307da0fa46e48e9d1bfe03d4a16847b0c6237841698093032e03043e787d30fae1ebc90788db08da047c6de8e610a52133c39a857f1d69066602d80a586663b0a02dc0a51ce6016c0b8c4e3066237fa052c0a51c3200f402d84d71d52043c732868d0d52173c32984050c42083c3c383e90efe0fb41d6873f059e49043b28803100e20e446c8dbd1d3a375c71d8633070e0c243fe823b1979029602d84e3066a37fa02dc5cf080a0fa41f6805b1c76372474e863108f650b46f080371222024c436887710e61ebc3ef88cd08da11ac0528dff112a18c4310820f1b2e0f740828e65021e3aa434580f709622dcc29784410ffa1acc08e86d9280e1cec2fb88a6820b20e4107868d01ea1ff43d6823f033102964068621041e365c1ee92211c320ca4732868d0ffa17f42fa85fb0bee3a4c75c92111b72015c00580fd02e21acc35a87970e6e1cf49ae88c680b7173c31081e90f1a016c08285231d521bdc2448de101ce36e472b805704ce36fc5c584531d7237a4749405b8c66173c6cb862107ba37fc052848912222d8402d8e19047a3992052cdff0c66173c20a84051b2e18841ee8de10012025c0248e650d1a03d402d921d08f612140528e9d1d520c2c3ec88b503164c62185c20f107222543fe830b061a3764a1185fd0bf60e4499b88a12681016e07a868d00761014107886d10ee21cc41c87fd0fbe016c4668199061a17dc45a811d0d661ad40b6839103ea4e32052c47b090a3a7475a80a50a7211ca082c10510e2122423d84851bc23a7475a853909de50d42da84ca90e32d8470c85cf10e2188237bcb611c32173c31086f710e321c42118e5705ba21fc40c88d7162521c643888d9162718cc72b82b325060cec73946f796c2386411e8e6501fa127c34686330d52173c20a84050c42083c1f683e71bfe141401d921d10da21dc43988390ffa1f7c466830b0bea17ec45a811d16261acc5b9823b03ea1bdc42a8f66847b18cc2e78415080a18841078329021e025c6ff8ea9006e024448880f70d1621b43d688190ffa08f414c4d5f89ae137475485391d6935762d785a70c59352e2c7937e91231a7c18c429181720a420e6c4610e3a05cc78f8d4b115e0734448849a9ab713dc2f3842e9ab317546fd4d5787b2355610181c08fdb0f8c09a87ec9aa718846d282671c11354684484e1211d353e3cd816f0ab60a426a6c54b08c2352e98993950a69352639593a09a8f1d443c94d3b88ae36fa189c2a3014e0c4a184c68d070e0c22696c79704624fba49bca451486009a49ac937126a009a691c0fd061503fe07f81f09a4316e42d586669897348464383b3189534861de83af1a59347e2e785c90ba6471268ec5c90ba646fa67eccfd22d91ec696a868484831ec4120423984721eb268dc3310011346601981970181345e33790e09a0f1e7430e82312432489447681cb28ad33ae0288cea9a0b1e3c3be8caf0d09) (q (ReplayFast.packedGroup 6 0x103c34080e30eea1134916941d028a23442d685af122a4e1492284710afa244c291810d0996058c284833715de11dc221449b99c20bec60244998ace07e494d43818d2209920adc375245a50741bd815a847f23443c981832515056e3d492110eea056c3638c9482b7019c046804324221a4403a843108da08fc24c838102b5126624c8fd505ee0bf420b8cc0893314cc20b8c5b08ef0bec611446d884a110422181fd08da15742c988bb10f611647ea8ba688b3105c22c446d87022eb2235c63f0c821e4a221cbbf17520be45f14441957e2af221fc13527d110a6069866f1da910965e38bb288173f942e08645102d10163a6874f0a110ffe6a88fee87bb18fc3229322878741a41618fbc863332841ff8792861705f43994309a0e2421c26c8fee85572f3c42490770b8a41d214dc6b70d82170214cd02d09c6470214bc0df04c9029e32280a684c7024c05e423f847e40dc1349074847f09bc13090b8847b174ca3442398d1a0c320f6cedb0191067e0cf81ed205e0cec8b341ed86820cf4808419fa11e41a419f8fee833b0b1c68c40a78df60a9405382f48333175c7184193826e48cca0340d181b20bd2066c46102de239405c85310ee61c6438d848f033e1244257849b0932173c01d80cd01a210fa0c8c6451c6d05c60a18f8c82ab0eb49528fa30ee1047e1d6811f05823eaa08fc90d20be0b347da410f860e1a1205bc6f32971013e2f4822c80231224899848b0022403402784f92281017e16e82408023120c02f800f002247cc89b8297226900460088ceb20cd00460878011032613ac203805f001e133c10680b71006202444a88cd02e2064407b868b023e055422184b0832347e489f4171880e17cc89e81558b9a1a2ca328b72821f00440c984f7228d017e008848b02e244f4087805f00b233ac00884cf0916450483384f7023e451a02fd13500be16942d691f3001a1132087c05f0b4a043a02fc05f0022064c275913c80bf122c02f9140821f507479c405f8022133c27b8ceb021e47cc02f8155090620dc0c884752275064600884cf023e015c855860f2269055602c8155228d043e2f391470022122c087913d02e313ac8a0410f881a004421285ab021e009c02a85eb099e0556833811f81ee102c019820d016e380c6da8802821f00442f385eb099e120c245810f226e03bc23b852920ce451c05b8803112a33ec89e410f89d612fc23b91388023043c0088428821f0644087811f00ea382c089865301664af42138cf70852055489e410f82e2120c245810e8327122c8a0419182e2120c245810f227a136c67b9146821f44dc087914082e3169c213411fa73e3ce2087c5390995041612282f4820704d43e6948a81f305b41dc81a2814b09c447e409988f211fc8bf409783821a940de405b812e399402d831f1bfd016e04c8e7300b63ad404b8e65021e3aa43c3877f03b6078c089819b09aa07040528e1906563b0c3b38503172d029604b8e65021e3aa402d8eb509aa0264739819b01ee00e408f87dd11ce33cc1908ec28133025c18d8e6480b7025c732823f014a3b0c04b8e65021e3aa402d8e83075a040c0828ebd0e7e03e46ff8e4d0d16136c04c41058206016c70a8e828207029476180971cca043c754805b1d0637840818ebd1d9637fc0198df1241e20246ac8e4c8207029476180971cca043c754805b1d062c0c6ff80f98206169c98a40a5812e399402d8e8307d20fac34d83190022356a04cc5d500721ad4a0f8d08812f026470c8335012e39cc310820f0f0e0fa43bf81db03c60fac1f68dff01ea041475a81c1033603e471d8dc9285650b474e8ebd0ed23784204809305a61d0c01980a516c62d7c11c87ce81f318841f483ed01f104166ff80f500b63a0c04c8e190bd6025c7398621020a50b435291d11c763b0c26784eb070e1a34754830d107e20ec44c881b1bb208f42948ebd24ae3a744758e56820b026470c805b1d0607b40ed928d050203b207cce57070e0b745ab40a58126067424080c08133025c739805b1d060fa41f68099014a38eca158dc9054a50b41518ebd1d3a18bc6f0800f0ba2120c01a93271b661cfc75a8d5b1d85029604b8e73013218841f483ed070e48d460e4099859e0ad40c98ebc812f0cc402d8e8301323af404b840916ea3a7204bc0971bc20cbc70c80991d7a50ac71d82b70122016c74185e31bfe03d401c862104c6514204cc0971bc20cbc70c8dff007218841f483ed2442174440180991c76372415282a31d3a18bc0478409020a029204cc32f1c32025c6f08621246a23fa04bc05b1d06012c6ff80f5065e386401c83e907ce025c1998ec30d1a237c2ea8803101620243ee88cd01f23af49d28099099e130ca18811e81f31a34a168e3b00b63a0c0258621123218cc75a81bb2632032474e808f0812041204bd42d1c760cbc70c82ad1cad016e07c832f032239940b88dff012e02cc02d8ebd285638ec1f481db03c639cc0de82bb032e0e1c59f4191863a03e20b8c33501f1025e07c833501f20cdc20a80971cca37fc07a805b1d7a03e4a158e3b02e239cc1c38de125863b0c34684e305060a041868eb91b72472441f4171865e03e60b8833301f105c607c8e190332399401e85d700b63af41f483ed1ce606441668171044e202c3ea82ab059a089c4018839103202441c3829b052a) (ReplayFast.packedGroup 6 0x17ea248ca5503f21e64522856f04ee27b4208841314924c4c45b88b91116498446e8f2526f629443968a2301f2120c31b4277892209dc1778a5d12be18cc1e089b28c6709dc24882ef12be29540fc931d05162974012801d00460054208841315ce288c3968a5113661c5499989368b7f1aa4959449185de008c2db841108261244528872d05524c72248c27712be29540fc85bf1492153c2c988b9110e194c52289b308c202e424845bf88222914011801504ee03244af89b3017229542b281f90b6e104c977931d0f4a4c2c2c982a911721cb49308a511732047c13c92fa84ef0bbc52480d90b52008c2db8411082626cc13b85bf14ba19d498e81050552291433392fb14aa1cb432d86330ac61e6452883ad158916fe06c869b04ee008c2db931d27ce0aa213bc2ef136629242d480230b6e1034207841108261cec977931d0b7e0aa4522872d14a2118439f8a5d0cce196c319918d22ea290413b84531ead1cfe1778a450826104401185b7263a0aa43968a51149211840bd873b04061034520873f0cfe1d0c07393dd1496105c8b84743881a103c9db473fa5de16fc3d2827d261518ce4d980230b6e104420987430c6641ac8ad82ad0e7e4362319c41108260b041db90850c66288a3a1c9b3004616dc20884131636446c39fc2a90c671cb43198a508e77008c2db931d079a0aa239bc35704b51c6608992b28df31044209816f02da273439689aa8def2504396892e8dc310442098a270e5a29a2360ca1b060a2a6a35bc79d0b211ad62068413236e46c4268917c8d671034209812b0a011ac64ab830512d11a963bb84008d37008c2db87830e4e0aa440b46998822104c6f646618cc2156c2b38a9e8cc325b42a6896a8c7f18fc2b68567152518fe4b3855f12d918ee0958506839b152c0e6463787725042319c025003a008c00a8461126d17ee51187150e5a29422f5c40d082617aa2fbc6e71f6117162e285bb0b52103420986d10bd746bc8bd84d72375179e2078413028a14822e6c40d082646bc8bd84d92051171629985c5153e154453c45c58a6615742a48a768b5f105c20684110866529454c453382fa14fa298c5690aa22a9227ac4f512cd14be2068411122629ca27cc1ff07663da227ac20502fa2a440bd8a3103c2008c2db8a9326ee292c4e282a916024b744fd42059526148c49d84f90a5e28c4a498133142a081452584f50f4214c227ac72709e914c635486c3152a3dbc2984205840a3a1a297c523127607f4299852f14960dd42658a9502261e74948452f8a7e2a4429785398a9629ca297c7a10a7e2a4438e8523127607f498988b7115214bc99b4533881e104c09a813709ed14be540846114e513e629f8a91152e15342978a9506ea13e4525452f8a5e28c429f8a91152e1534291893b03fa165446188692962292c1d9886a8a5f14fc5488a970a9a148c49d81fd0a5e292c1ba8a950b2a22ec423853123ae4c12298c303061e522c50a452f8a7e2a4454b854d09f1148e1008123038113e654b85a90b6e27145398667077a196c8b444f7942a0c1454744f58f4a1d9a276c5a30b5e188c3d844eb8e2a3c643cb86af1152240226ec17702420702265c20507a60702261d4a320d1019e3078066895f32a4a4e8b50893708049e84067a5de019a236c3b3159511063aa874f0f2510962f0840a880b21ac91e88650a8e23c44e7850687031a742654209a93a2cba0adc30f06b9019e21280670412023402193a70dc248440ad8431022a0e0424d844103fa10143428795089a165c2d688b7054e222c7be8b9f0ef62eaa202c49b0412056c20283eb07051016104815b09360e0408a8067011a01140208e2300ea10c4226860b0d021e4c23684051b55126e0ad811507ce12bc24d860b205512be0ad8115242222aa24dce23095e48b424d44af9c461eac235449b8cce1e9c6a39288884b019c104808d00864844348826502b604540338209011a010c9d386e11c4611342d6860b054e10945d987ab250a0f9c7be879308b71d446d5438180ce0824046804324220e02221c6db1a0d08fe0b68565076a02e40c24209888648440ad8e2300ce01d4218840f18a2038c91689d50eea11340a2860b0412116c5f68bbb17de2f845f28be30f3a1dec447888b10f622dc22c859117ce152c9e08bea841316bc1f387ab04121e4c11f87510f61116e22d8fd50a65116e033844d0b5a1dd40a289d5245a507407380e318a2110c04382072422056c34880750862103c14b86850f2a1dfc3d288d1122a4e14238857d122635046a18b6f03f2116a11fc145010e081c3c988d1122a4a2c11f92428887110c0ad80750862126c0ff87a1095e0bec671845b19a112be6008bbf27721dea221c3ef088610941f78bc710f9110e0338c5108864844226860b0eea05144ea868501c6081c0ad8e2300ea10c420781ff0f4212bc17e82fb185a130c46889150f26059c388845b19a6353466b44c38c4209a413080df1c3d12fe1d99410895f019c6289211089a182c3ba814513aa021c3428caf01c6081c711840f00b6234448a879302ce1c442578bf51a9a2fe2257c60b0f26019c03a8431081e165c45d88b710f6222c22c84af253a0434013823f024e1012257cc090ef62f0a22dc61d08b511de2a585650aba2e4a221c9d501ce1e943bf877907de021c1038e2300ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24c9b640398d161754106803911be03dc401880d112a12c4259843908761fe423487ac844308342e8863127fa089a05fc59b012a10342088413017e41c484092bb0dae039c7c38037012602f43eb887704ce37f205fc59b012a007420680150822104c35a808d04be02fc8b891790a56108c31f84ff0a020cb419f91332296376434980fd11362104406830d043e08841c28387006a174486d8fc5032245fa31fca910d3214cc31f8a968847104c206917909a613548c08339202d02fe04a8015003a023412f80250826175c01e8223101621d436b8423099e134426f9027025a062c07380bf1fb51b5e04a840d0822039c07246b58b36026404a840d081e104420981630a02173c35a918b22da463c23c84d114e51ad62078413012a0584290840d02c6140436b86b508a245e426a90168daf2a3c2198a808b9f025404585a90b620dec316459b812a1034208908922f6468401e80e701ca3f74243c093017a1f544058ea2868b2aa42ab8a9e851f10342088773230108768d2821d22e2120c7e240e581ca121c8b884811f89099e2e785c9211a19fc845421d88f608720cfd1a308fa3f7a04cc025003a008c00a89b6812b067c12f8099081a02547a4841122e21f4c133828320e200bc33f917f0c620b142e8859a84cf103404c840f276e29820cfc40d012a3d243e985a90b62067c136827304ce41c48be90b710e20d94316419f931a02662068095081e1f4c0cf93b70cfe0a3c1a286d7013225ec164914a8daf16c4207840d033e4edc2d483450c5a02547a487d304da099c97590b706ca21c21a2c095081a02641a2914a81330254206841122e2103c0cf93b70cfe0a3c2418fc501321b5c0dd936e868b103c206819f276e097c208809522e219fc14786311e9245b420991790fa6100c164828304fa4bac85b820d005e17442fe822310061ff434586932302090e1909132833f008c012801d002a26dc2068411012a45c42db8a6308c21b841c282a921b64c7414689f0812b090c04a834504ee27c4248819f0fa6009400e85a9004616dc00a89b7054e2c8c33392850ec20f2c34c8a6b14c6289c39d8a68868b02545308345033e02543e98025003a008c2db8015082226dc17c89f1263a298c15483850dc2118484082c122ad0d1604a82430ee20d149b74771848602540cf840d0822121c07289b90cbf16a42db87eb23c1121e23c84871fa50d162068413036a06ec2808a650ee2173213cc7991369090e04a8a60843b12247e9419f903602563e9840d081e104420993b7012a067c22980312316463c33f828f043a454c16485ef19fa13641a0901a843b0cbc04a419f812a067c01d83351de1067e04a819f04be4bea0cfc40f1ea2025420693b70826067c13c8871060a264c219898e833f10447aa84131eb2103c7a88095043a0d1420693b70fa6100c789820f048617f440a88130f8621d446c867f051e173c318847b0ff2108c32f868b256a0b240cf4095868a103c20693b70fa64bac40888370f9a20ec2298f130486203c4018095058a212241dc837081a103c41d92ea906f2044206840f25d64edc3e985a90822104c64e870b0cfe0a3c162883708a6462c67e85ee906f10442098f591eaa2d9c7b14345881e10349db87d3082221f4975834508a609b441b918a868b1034207887d25d6175c408883f068a4edc00e85b11e7221fc13e825a90ff104c7ac80fd0d2610447aa840f1ea208343e985b708061f34789923900ba200c3d6880f1072027404980cf061a3c8476c82db070a517243ec40f081a4edc14192fa90e300742d8827904b520fe206840f107e0c74975483f882220fc2298f550826103c20693b70fa60c6c190831f1e7e2e1c1608e3d08f6212633f828e907f103c20693b70fa610447a8918b063a4bac136883690771f4c2078f512176099c208918b081a4edc41bc67f232a0b14318847b1d2d206e19a83370e864acc5324811806200f478247d39e5e10342078b07102241643e98337224d1f4e3e9825f081e443c02c8413223e103488285d309ae36fa408c40d220a175c797840f160e1f4c12f8c13221d1f4e00e85a90b62262c3e9905916aa09c4850912304b60d9496c47d3881a104c19b8335224e4bcc2828a648f9b40e413088c88eff175c11147739fc611f48d347718822104c23c84d123311d5636986d91f6229d2121c5fd04851d0e20684130e7f4bcc8c0902f09b246ca2fdca1f060a2a72248c73f12be29042488a5d04ee27b401185b7081a00542088413054e26cc2fd8a510e5a1a642b88a2314962914064828d082e02e47cb45fb84ee27b45248a550e7e257c0fc8025003a008c00a854f0b2622dc44585fa8e7f29242488a5d04ee1cfc34d8a228e7f09dc4f68411092229743658a5114aa009400e8023002a24dc39dc54b1e291a6e01185b7054e3eb2319c411082633d22fdcf25126d12462488a450cb626ca248ca450922257c13b89ed0bf614cc528869b116e222c7928a488bf71cd431985290af22914248895f0d3604ac2fd469b827a29522fdca550ac61e642fd840d082622e446e93b30e8918ce52a8a450ac612444af85fb0822104c528872d0ae6288c525863325360edc4d9463394aa158c3cc85fb03e607f44998a410b2222e444388dd29961d24059849112be05f41d68123037917ee20884130e2e) (ReplayFast.packedGroup 6 0x139a21bc40f0826284c1828a828623159c3cc81f9262622e49308afb03a30f04002413184c6002c012801d0046005449a89390ace1e640fc93131172237493088b71152222c4278411082608844a0872d125e03e49b286370516120c9bd931d1255002e01e800b06222482005c03d026225bc095800a826304c43f388bb26cd04c6131803d081e104c0988305062225a409b834b27d104c60fe87990b0a133c201840d081e104c21c85070a8e4c4c45d88b711e20d2c454843f02ba255c48e812f039e074409b81310ae6285c5088a190a4e1c54995929f0da6200423384370dfa1c042f884b10d5a502a21cc1130256056409a8956886f1a3c35586fc862304ac959426392922ab4188803d0e3207f43ce8547262622ec3f3826302ae0d2e03a8094862300f41884263881e104c09b81350bf500f601e8aad12921aa41a588f704c50d2e45f936684c71e7420784130dfa245c08ec6db0bf500f601e826302390c7e20784130db21b6c35842b78cde372a131c6a90a8e001405f80c1056e07fc1de826319fe4b2419382c520cd0ade2d480230b6e09dc153866704cf001405f819e84c707fc1de906919fe0b14964411d8826044c2068500807b1aa4267811d007a14cc09582b7063e099c809833d04c5099e2998266863f14cc3cc86a9063e1534550894103fa103c20994730696108e54c830514310c7e01185b720260f3419e83d305523fc42488ffb055a4b2215bc5330f321aa401185b7056e0edc1de827709220a9c265817b146a24bc38a854d03fa3fec98982bd06132ad445c42b78a661aa419b826284cf15342b18a7684c71e642dd85a90b6e10342d88411195627340fe87150a9a4c4c80c90211fe222e471e88dd08f61d1208ec0230b6e13ec00280bf01823fbc806832720220ef415a8277054e3fe201ec4110826001401e811d065a0cfc8a091310ace19841db872d12b5090e1eb84908447049c111423387be0f9413b8a04844f16ec2d485b70b622f22111c6cd256508862309270841b066c82c419f96462df482c419b83363e7416190c683370ab415b8fae82d707943c940c1866605ac01ec0bf081a1044209819f041a00f48409087211214ac72a863e807b0ce40cf840d0826140408e8967066603040cd803d2295030600280c122c108360cf840d0826062c19c8501066613d2060c2c1224100f601e85d70822104c8af80c122ad067e19c840d082604742e684d509be45e20b5c0bf02d6416405f9069000a16a42db82c90d7642320b5c0050b5216dc0b582c1059e1aec892416b800a16a42db90fb058a1aec8b2411d881a104420990170a02407c81390290a56134431f40c1a2c211e40b584fc817f025414092fa80171d0c9598a94800b001497d800505020252003c17b0745001604c8005000e0254143800a800f001c005c095081a103c0738cba800f025400a801d0b9e0232002c0050132025400e85a9081a16c400a840f0822104c0039081001611f4143808d0c5a058c3858309256629ca003c095003a005405f808d050e001a05fc099000a02fc22884110182173c8d140c1800a00dc23e8486817f001401b840f0822462c23e8093017a0014207907b0bae104c8c78411231600dc04a801d002a1f5c3ea8877101639a43bf901b04be33b201cc0e70129001e04a801501320074046825f000a103420784110016175c01e822310161f5400384512346039c65d819f04c5001e002840f0132002c01e8095081a10448c580e7000e32ea005d07b08a2422a003c47d04c5001604c8403081a103c208841322da45c48bc90710072047400284a70952001c7e28035012602fc113800b1016119c4c140bf881a090a005c035041a099c113843d27f9001e08e830d017d001608e80bf081a41c401c84cf082645e42089171081e45b40128015044208cc1868fc5006a002c2cc859d0b3e089c401880b000a22543ea84b5000e111423180c1031603f653a85e70259002e2069071017e00e408e830d1f8a00d4110820d082645e42089171081e45b404c8403001603f42559133065a46042ea822710061ebc3fe843508dd0c360118015246d08ce05f811d044210348388039041a104c8bc841122e2103c8b68099080610e4219843b094a128c119846f0f7e1fbc121c5d506724602110c40d082245c4011801501260882119c40d082245c40118403002a16641338221a46e3f1208ec0bf081a00e43a1811d22fe1d6c663400b841a088421b843300161eb444d880304650886106846f04422214440843b101a225c119c23309690886005888508dd047601c8743081a41c449884cf082245c42dd85a90ba218c4113880711b2047436887350cb9047604c840d082245c4209917920e200e44988743080617dc08e82210d26090a08ec40d081e45b421a8439150500e6206803923020c7c83880990672104c206917901fa083404a801d002a24c480b830d0fb2200c08e940f02a6097c046430d882610348bc80fd0d2610448b8840f22da008c2db84031072225418684b1070a10ec3d6809d0552436a01cc413081a45e418f80fd20e210448b8840f22da026420185d50072405c206841122e2103c8b68095080638e485b805d04ce039c7e24267841a099a18fc40d08060264207916d082245c4209917920e244cc190918100720c7c80b4267806a)) (q (ReplayFast.packedGroup 6 0xe60e886990a8e18cc0f081d502ce104c77a83e1019a002c206841112da258c4b3879d0b22090445d88c3129a21ec4b28961082e00e4076933f00ea248422c81fd00c6125c8b842418f3a0c7c2c888bb11e2258430e870080c71614207841300c61fb435842338bfa0902111c40d0822104c8b9919b09b240820c6c0cd0016103c209818c83a3033400581d115222a7c0028a770f3a08fc2ae896b070a008c2db82a907ae4c742488a01075e0be496441d184460744005826725ee22dc45482d31e3e08ca169c00b04ce48f41d789bc84cf152429c4233a47a0ebc4e04223801610342088a9314f22a1ca4c8a6a83671284a56418d8db21b6c27b4127881e104c36c86db084503360938aa700162a5453d855d0822104c0668aa10e5a3bd451d8aad0f3204f445c88dd031a12fca088491075a4dda0c6c127082603345508ef5155a29ec2dd85a90b6e16c432d8c14819b2a9c53d8a89024e002c54a855d081a10442948461019a15e41eb849125ee22dc45c88a9110e3c7c51d83d113ba29b420b848d091e0b4c8a440cd951229ec00580cd1529049e53d800b152a049c2bd8aa1151203360668a6c824f1044209872d1476049c553896f03f2002c54a8a7b0aba25541d692852589049e4b78a7b0172001208ec41108261514422853c819b1034208855108c2105c8b9400b819a2a9c0058a0904ee49dc0668aa70016282413b85bb0b5216dc2d8811d1829002e06685bb0b5216dc2d88c15019a049c4a281fd001612443d08ab7023a0be4963400ba7b2002a0abc03f0d090476066800b077604744b740cd831a033411181570bce0dac4c981b318be0bf44e4418d819a088c0ab85e714ce285c36d80950116264c30e844313fa296413b415782ae002c3d2840f082608cc1828223031a25043ce8025003a008c00a8939126a099c2a584610c26164445b88b91116221c792892b04ee4c2c1c9923d0ca61b2449341578466103c2098521025e088c00586cd02ad099e3ce8025003a008c00a8941125a24d42a58591117623c490c426383fa4a42119c223019a002c0c68a99012a01d42db85b10b5216ec49e801d002a4d9c9f088b7142e222c0468005017e039c07191e1150629d433d8f25020a27f2111c0cd0016103c2098a9b060a179c50d8943044607d40fd824312d9088e5438135031a2a7c2c382330446210c9f8822f25de281406987c702de05cc4b6869b1471088e3f1834b02b9072e2068411122629e2066c0cd024f088c00540cf87760c02066c00b031a009400e8023002a049c06789411242072c44588a91286153c0fc81931172498444389351272246c2dd85a90b6e100c2d880cd1955072e005818d128222dc4a181938f3a24fa067c00b031a033c366813702ae2a7a067c34b0396002c13181370db2162439a84cf08060f7c3cf81fb02ba51e40c992090fc61f9c2e385f3113e21949ff83fd095a2dcc47088e3119a203c3d982670c3a1144067891f0b41033e00e840d002a104438d88c50c6a19ac7a280cf011a09ec85a4267a8ea0bf40024263801607469ec84908397002c366813702af07f42068413012a4acc27f80750226151c0ab930f0b2906362b88698824f002c08ec577081a104c366863a81f3103c20986d90239030609b8e708017002c060808b0129030607c8a6f01f22ab400580c1133a18742f38a9d0db21e7400283730e02124447c82fd0c3d03e6060800b0bce1e6407c8311024e26644ca87150a9a063445b8590831b262c4c9889f131e144c0e581cf1a9a2632093c3110016049c550854d0b7616a42db85b106e6124491e83bd1829049e005818d0c3a049c206841306e6124420283bd00090636005818d03fe06ca0c6c00b0bce299c0058799024e1b6420684130d6614142a386a9031903e6060800b01f225844a6896f0bce25a40d9861d03fe0da207cc1d10182002c093856703f2008c2db840d082614143548cff0ca6099c153949d04ed030600581270b5210342d88413154e2aa407c896d012a001428283c10182022c4cb862d14d618748a1832722c503e600586b301f206ce1b9849081f3151c1888a9f14f22aa42dd85a90b6e16c45e4865b150e11845648263079a28e2005c00b01f225b40d98a9f062315cc29941b381f2002c4b6812b15522a9c2948a79068a16fc0d9426394f22aa42dd85a90b6e16c42088bc90cce196c1de915a83671c540d987970dfa23bc46e87450cb600120d9c40f08261b6436d86c082630f349d840f9801629e40c585a90b6e1034208866726de087201ec41108261bda005c40d0822104c01e82630016062c09880f90e5a15f42838113062210f207cc4390262098c005803d01f2527424840f98ace1e640fc93131172498445d884701f2044c21d81b281f30fbc13b85670f3207e498988b911ba22dc445818b081a104c283857d01f20eb422286f9135626844da863709064dec4e0444583f21e642088413266602e438893d7136903e62b3879903f24c4c45c88dd24c222ec42380f9036728ec1f7827713d20d7c1b88a0f130a08c49f840f9877203e431b8653036510e6131800b0ace1e640fc9313116e213c01e8411082610e4a4e827713ea29dc3968a2b0cf226f221ec5670f3207e498988bb0fce103c20981591dae04d4211443b87724b9221cc18b081a104c29483110226) (ReplayFast.packedGroup 6 0xe4066800b004a007401185b7002a28ac53c80bf126a29841f48fad02f6099c53886b71176228c15380d911a229d401e87550866143204cc033137900f6019800b007a29ca031c03314f1001606780cd013200cc53c80cf019a1e74031855f000a1adc45c88dd193602fa002c005017f00cc01c8411082628ac3968a76800b0334067855f0d6e22e446e879d0b7616a400586d10e2a1d1c00280bf059e423a01ec03d23b1033e019800b14e502663578063806629fa01ec03300721044209872d145500ce031800b019e00f40318039019a002c2dd85a9081a104420980330da202642bc85810e5a28fc357828f233e45dc96784d9036e4092019c03900c600f40198099000a1034208841301f245bc8bb84db202a0c347e180b9023645241e783d912b5046e2068411058e440a07cc411082603e48cf84e3203a0c347e88489233a1d8488982c722a903e6206841109ae1364812830d1fb209043b0911d058e457204cc40d0822104c8b9919b09ae46aa019c03d00c600e42068411082600cc8b9919b0446106420d832d06820cfc89c908322b20a54160911680671aa439a803d00c600e4066840d0822104c3ad875f013245bc8ba914901f204747e182270d6e22ec44e84e901ee065c01983c510b2217442d88390fba202408d9221039641bc691832b0021047601e80cd0b7616a42db85b10166123c44488bd0d6e2f2207cc40d08220b2488140998ebe1d6c01e8411082603e48aa919d01320b24889409980c6105c04c40f980c6105c3af875b007a104426c8339201e408c04c84110592400a01ec063001600f4067c547030a1a6407c403d80c600e42088413007a14a43968a39019e047420b86e0823b104c208872d00723bd44ad81f90c66059c39280cd0f3a164445c888724c2104c208872d12b60074206801513564a9c9b780b91f2e124c15e81a2819f033401c8413082200f43968063001616ec2d486d1147e1abc08e403d807a018c01c80cd001607443ce85911176228c0938a2d150a033c2bd813d0af1063636d86fc827b1c9c7d6820102f60fa401185b7054e4f9c50986db036603644688a82819f03343ce8063001616ec2d4840d019e1b4454686af0e2a04f48c240cf807228b41b983cf09222704067896502f6148a093c0cd0f3a164445d88f1108e00f401c8461024e28d40c6820504861c9c3d283cf0ece1aa437e4243819a049c3ce8591117623c403193831549081650c8039146a0334093879d001615ec2bc935704860c0c90c834d072609a41bb8994831b11842078413060a00e451a800b04ee06342bc820484ef002c2bd820580c600e4206840f0dc2105c2d7916c807b00e4102893908c200f2102c0cd03a21e742c888bb11e2018c0e5820508c24fd421b420583fa03343ce8063081e104c50c830513622a620e8ca9f08c22a1a0e5c0cd06964f8207cc1cb0ad203e44b9418d8e4e4f9a0c2c55d0aa22a7a031c0cd03a21e7c0058413082200e4518872d15222714031896702de15641dd80b9030a2a4a031c00b138a07440318a97007228c40c680230b6e05ec1e88fad26ae081415383030a8e19d454992f71176211c1c982fd132203441178245069a2852110c16f0ab20eec14841d18016018c54b8039146212441e5928480c7002c01c8a31019a1cd420984110e5a2a442ab8a930af2018c0c988b7115208845404063801600e45188967079a13d201cc0390016074406680630f2e2a4c2b182d3056e09dc24889fb06e60d7c1b8893b142a2644118884c85a7196c4e242b7897e4a5c97b428f8822331c8d6413d8ac611ec184813c84833fa4967917709063f2a08ec11d0bd500e60e880630ad216ec2d4800b00721b442f581d100c6033435785bb0b52002c01c86d1023b160408e828e83a3002c066806314e629e4120849106e6018c066800b14e61abc53c8025003a008c00a81d11269090638b81ff08d907463a58004823b06dc3a140f98a8e14cc298406380722aa401c806312e6002c54b80f90af2171207cc0cd0f3a16140e8803900c625cc08e80f907c214cc2a38a8d0b2222dc400866f141a09dc1d7800483a300e40318973023a033407c83e103a214cc55485470b0a1e745468591116e230c40088690cde0adc50641d180722aa401c8aa502e6018c4b9811d019a002c54b8549134e2a740e888b71186213c1ca824110d20ade43582768483283414689e083a316540fe85e71291047620884130e221c7440f8aa481fb162c15b4063831616ec2d4800b00721b440668025081a005420981cb023a15fc0e883b900c629dc5398c9109d603f2031c1d107721c5c01c818b001604742bf81cb0b7616a436880cd048207441dc80cd0f2e1c5c0b6800b152607e436789b50ca602cc03142418f2e103420884130d5e46ac8da91850e8e11f426c87f51211074601c818b001604742bf81cb0b7616a400586d10bd62a5a0e5c1cb0ade15ac54b41cb94fe15b4539411d831600e40058023081a00542088581023a14fc388877703aa07440e58cc70192244a0f0ce6f22b6453c23c916883a30eb41d884010921072e066800b14f229fc53981f91595018e005803903161604066840d0822072c297891303f229fc1dc8aca807307442098ef500460054064803903a21c9434c8385003a00542098005017e197c1da92a717bd))) (q (q (ReplayFast.packedGroup 6 0x27444df847513761b2c07c4103935227444df89bb01f31cec4e540999f260ad47bf4025a6ce03e445d4007800e086c10c800325b6046c10b812d027a26a44a789d102da07e40818099213e0e4417182e1024e268c0129289135d049e08d82e105c616141f28231034625dc3d08126820716144a781f90436086400192db135205b408d83e5042a06141c3838d135e0dcc1ba892513b21e741af89a30db603e408182e5118900962c2811b07ca086c10b87a12786219c43081d3004a200209ec0070436086400192db02360a344ac813d07764f64510413d95fa04f2096c007025a0abc15681ca825b086c10c800325b6253c4e89289135e06141e489ba824f0dc44d7400780064a24003821b0432000c96d89af030a4352003c21b0432000c96d8007025a049c51040078432085400383b5207e064c57e81588327086400383b5218104b69448002800f086c10c800325b6046c942800712b9049e10d821900064b6c08d800785f2061486040038236000c093828d000e0864690812d21b1049e0938003250a046c10a821914420be46908b1a825b086410a8003000e046c146903f058a194c58d4127824e086c10c83a302f62bf2093c007027a000a003c12700064a1410d8219077a0f04096800712b9049e00192850436086452d8127075e0eec51e800712e1049e001811b250a296c17c82190326266c0938231143a06bc9c08a3c824f000c08d928514b60be40934193a50a296c10a836106ee0de40db4003a50a086c10c81b313be000c0c983bf074605ec4a7400393be06cc00185bd0b5616e42d981d106ee32aa0e8c36103f62414432837913b21e6c10a80f91345072e08d8215042e0864828903f05ba40d20dbca1d128e2aac0fd879f121603e443241b3a50a26ba04cc11b0436085c10c90cf21da0b748544003a50a26bc08d897705f6000c94285bd043616ac2dc82170b6608644ef89a903261e6c84f8e49218208c417189a307ee02dc4338861138e0264a0c81fb0db232ac1b78c148327064c4d7409982360f9410d82170432427c86090ed04620b8c170838f134650640e980258da61ed2001d2850236086c10c8025074a0e8c0d7871102ce05ec04c8a5b13362874551897105f608c400181b30a6a156453e41b3823622bc4168c971515000e04c899b035e28741c2811b04624a1452d82fb0436085410b8219213e40cc84a909d253218f404e8235103a20647fa883d10060ce400190a68133086c10c83a302f602644a7400380061f6a04cd28501320efc4d74099823606cc04c823112ed06ce0d789a28133085c10a90350436086484b83a302f60e943888025070a4a1408d8987135e272c4a7855b03ee353c04c8617006a17546628dc6835f086c10b8219074a0e8c3c0948e83470e441a383492501065e1ec852283270ecc4d44185830a253c1d889a8830b0ebc1dd8958825b26bc52d83b71441047638e81732501046e4468a03025a27cc08d811d13d600842dc92c90aca158c2a5818512a504b60c989f3025a267c10a82191efa34843b08a03032e254c05c85651f3e0ab47c44197933e085410c81931efa04b41ec8d208327046c08e89eb140648f457e8a0313e600842dc85630a96061650589ff08ea1b2a096c11b133e085410c813d025a2c6c0c282ad035d061610a82190e0641aa09ec215043204f40ac8f81056240fa0acc2ad05863e5209ec21504324f2208dc99f023a27ac1d783bd13ce046c505412d823a27ac10d80210b7204b44a989f31a422bac4f38a0313ee11d43d081ff0d9627fc0b9871d1a9904b60c58afc823b0dd408e9284824f085c84f411d86e624a408e83d507a6282c0938952823b04744f3899f076e0ed450583d712a5049e093856f13e5049e093837112f9049e093835f13c5049e08e89e7140e1e5c0fa899f025a049c954412d8e2e05b43f187e5109e498446e936503460afc3a4412780fa27ba08ec21b04320f1c1d181d50d4a0e92012c1870049046e10d8219079e4b6a08cc79b05fa0fda07cc6db026a1f9c42388f102b2522c37e811327f5033e1d383a30c9a38aa066c67b0d021a5205fcd751706156c6b940998f3635841fb40959666142c4108bf280c70014395872f199900e659a8666804b086c10c87310755008e1c1801d865e4a1200ac5d30841001600a83790009005601c834b00c60094002801d0b62096c20992ef002a124417d89f113ca27e450281ff0f42165c9a988bb0046228c674934313f90096031834b0072009400e85b104b64bbc04a803d1435025604c82310129026601e8a04812b00f45028005081e104c5438c9710561f9c42393d3153633a43738527128604bc0fd815c804b124400ac005003a00541bf802480c7007401c85b104b62604977897f003a00544c58025131e19bc002841319d243844c9403d8f422bca01cc039012a001400e801506da023201cc36f000900ce59b867f276d009604680948047248c17d892a80174afc2cb4005804a00cc4b18033001629cc01c800526ae0c0c0118063019a00f401c80050e4e00cc9f38a10807b07f43ce86db026a0d3a01cc033007228aa012c033007228ac012800b0046054c00a818b025a018c019841108261cb4539857b0231008e0028033019a008c53c80bf12c6064c461886901324f6424883bb10d5008e10180050066) (ReplayFast.packedGroup 6 0x2e3c6a081f70b1a361438e83e10276362c2c68d851aee163c6c0858306f60de458f8c05026e0bf40e083f4827707dc2c68d850e3a242c430884f26720e54670828b2639046603c807f01f20eb4095849f0b1a36146bb8c830b1e36042c183891b1a0f4c1e687151a8234ac3cd817303a62c7c1bd8d8b0db20ddc1b18c051a26046409d886510ce2184451885f2832145424a853683a70f7c2c68d850e2a35dc2c78d810b0604dc0fd89050383219443388a310be074c28784970a6d03e6060854703ba079407c8de7071103e63c2877d10ad030607c80c1076904ae2a387850efa04ac0e087670d9a030407c41c1866204ac2a383d901f21b34281412b8a8e07740f28389076a04ac0e083330a0505be0b78173171e0f44695407980f208ea060c54703ba07940f540798a8e07740f28079018207ae1d18300818301fc2a381dd03ca16341da83c502561b1c0df877d0f1614248fe870e80f301fc2a381dd03ca1634060807906e201fc2a381dd03ca16340958ddf03820e340cbc3ad24ed01e603c807f0a8e16346ef834480f3151c0f28079032e04ac265419780fe151c0ee81e50b1a030203cc07f0a8e07740f2858d00f203061c88341060101e62a3807f032e07ac0ff879d031607740f2858d025604c46ef81bf1896360c108838f0166302c43586d905fa01e4432886310aa1f9c45188f11046186c13880c127fe245c16c873d115907ae03f85470b1a34fc1c685491bbe34f20cbc07f0a8e07942c6823b032e08ec2a381e5264a07ac0738ec8878b4fe46c7438d9a7e15346a24345980e15346014197832e0e4211dc23b00fe151c07c83890f0a0e341c480f90a8e1e143be9277075a215a11dc07f0b1a153c640823b1a7e0eec93b423b8b1a01fc0c580f904760d121dac07f0b1a0e446c28d8d0aa635ea1a0c90300fe151c3c2877d0b1a3aac1a087631d8a1edc2698ddd1d3d0d064818eab00fe16343f883411d0a38842688e9f18fa1f04429926b15dd0e8e2a387850efa16341ec812b0ed2240c3db8e171d0a3aac7108e9e87230e442af85491b110e466be854d1af10e3e4378b1c871b0d245b7438980fe16341c48d8d1b0a156c5c74389868a2e442a68b8c868b153c2b38d8884771e142a38348842332042a68c8681f301fc2c680f9042215845854211971a15245c4408180ae016471f407f80fe163404080a588e23a7a03fc58d010211c423f847900fe19fc1c491fd1d1501fe23c84810102151c3c7877d0d0a3aec6d08dd501ce36c40528e130f763c0c2f280492586393c139840903ca199c1b8823b1c6a1f44108809d1aae00b42c793d5089639f402c845500fe2c243e48e6d0f5a0c8c07a8e628477064405183450191029672780e71b6209cc0dc85cb005e029471a93c7199e39f402c8bd0814b00bc15688b1014a200c11d8e3e870f172ca30430187b20702040c3010c863a7c2408de306023684040423b901e08ea040c479060219fc75d81ef0c8a4b742d685b50b7208dc3178e351c9e084423c84090372163c2248e7d01ce36c422a8273070e0b740408e8f0b8e51d446787fd0d161a347408e2d1cc50e1e66c856319b50c063be838707120c041c68ea508f23a2a1c6c48508fe39fa180c5a50b7216d48fe830087130e246f584811d490e26245847f1bb50e1e2c6926b1d82122c6f140f98b1a03e45ca8b8f0aa22e7207cc58d1c1a03e46bd437f8ac60e4a1b6c1fb25ce2abc09a822f0c264134a1e433d867a33e21b5c56324790d3e2b192c8869b12dc290434b80de3a6a1a4c7a70d9a0f543b34347878e4a12057c0af0c9e0a9a1a2c17b07a2355219fc3d902fa15d429142018402077c0de80c5018e04fa196c5b30b5618b2193c04703410ba633782e8834302840d0431f8e2a153440088b726d10c5630282170bb61c2438286950c9a0812188c60713110016002840a861b0014212429b800a0a6a184c00509d90c160028728860300143d84181800a060206ec00501b90b96002938885c700149c242e1800a3062169c005184d0af600286e282bf00140af42b7800a2b6a14ac00516090a46002894a851f00149c54279800a24520bcc00502f109de002940284cf00149274243800a3f92120c005062908de00292fe846b001496a4227800a49ea111c00524cd086e0028720828f00140a3413f800a04fa109c00523e1009e0028026840b00142e041f983f6305a0e8c6211c4e07c20b5c1e302d506160fc8184839707e413c4119877a04620dbc7a1156d06ce6d48d52820b19d408241af930e046a0d1c0a31941064e2c383fa830b1e64367415983fa08da09ec213085904b61e68950824f19241c441038f32270a07cc56b17b100ce1388c28800f40ec5bc400382360864019810301f20a34860811b020603e40038003004216e417c83d714a6290c23a8a470d96049a081c21b0432000c96d8a290066001c08d80210b720f5c51b84751352288436582f91466152c9644033800e04f410d821900064b6c08d80210b72039c1eb84750d96040c4ea85ab002647cc08d82150432472c0968a21144a0be4019413d81f2001c10d821900064b6c08d82150b5600842dc801307ae47cc23a8b4d0d9604b45108a29144a0be420b850b0aee28ba096c11b075e290c5298a47024f1cec52740f9800e086c10c800325b6046c01085b91352)) (q (ReplayFast.packedGroup 6 0xc1c3866501f618340028173158d0e1e1dd838716d90eee1de83bb17090b0607482c0848303641f680c702f64d5c0b7824100d2084c09f83c887f7017c1fd906888331154469441783ba103e0b983428583011c13f81a100d1017e16282c122ca19fc1e184111c2a4bbc160805f229504962f080cd0ccd017e16083c301ce1084160840f0786039c20c86810322104433a864507da000c20b8667019a03ec39387670c1a08140b9812526ae061c02f857a882f178420783c30146064420b839d02f6107c0644417878603a420885e1081e0bac16080e708320fb4034827f082d0c5e6a58236819b19943d280cd0e9a0c5a211c5e30ccd108679f845722c5107e0238342883309bc1368f40844f04fc1134417a74606621e0ce05078200da208c41705921064208908c880b09740e083c182f64f521c3c3c11a7102fe1c380be87230e44202441d80ae17d413980310b923a2220dc60d01f5106620b82af082210649e39044883310442614417882241a21c3c38719b60be469c4415a69e0964209c16f27a910461e1840f278e0b141609164881f0ab416090d4881b015c2fa8e88881734bc17c8cd0880b2dc45f2440381f20972200c72701f208da18bc0f9040908d6001878301e208d418b8e4287f70b2484643f782de03221e1d4a307850f8659682f9164d0f46182853c8793041c0a843c5858a0acc82343b5965244421d1d05b21920ae489443958baa3cf21c8c2fd05ee330a1c7c3a105510e361828542871344948f08faf222a448482c9127006a3892031c3e900c601e21c3c5670a9a2e021c0c18302fe009a1bed3d90fa22c221a5c51d27390d260ce93d4868b08ac3334341961e3c32195c3eb0286014218cc6d30ef24d6ca004315a97e10fa189c20701b20142188c5e3000900b603c802d1d5901a6036806900a10c062eb9306809f010c027401589c622d4947801485cf1e7490c9207087d07de33a87ab07ce082c94280d925de07dc02881eb269e22ac2d185ad01f21d4433341f7a63a4a1433a87ab07ce0e6405581f70df60aa4985870719710b66830912f04e23cd213fc0e9027500b6016834a84d300b418a4267805a0c42066c02d01990986016846a847700b41c04227805a126a108c02d088107de016831881ff00b407f41f1805a0c4a0f7c02d112107ae0168ca2813f00b404f41e5805a1a720eec02d0d29074e01686b8838300b466441bd805a337a0dcc02d1ced06760168e90832700b477040fb805a03ea0b9c02d0d3d05be01693d0827700b4133410d805a0432092c02d26f101860168060823300b439140f9805a4ada07bc02d1e9d02f6016870c814b00b41134081805a1c1203fc02d249501e6016879280a300b40f84037805a0d2c226402d8b1e00b408c87750102105403c8eb71d2a03e44838ebb01ee3b1403f8051006d01fe016828500fd00de04080f71d8a174c07c8de3006e02940928e9f012611f474c88770fae02f2092c119010210542c7802d0eea3a544838ebb050e1634239837b274d029608c8081082a163c01687751d2a241c75d828701f2378c01b858d197219fc76085ef014903de70e80791d6e0df4755808101f2378c26c80f7066e386c2eb8dc1066639d208cc081005a03e408c8de31c02049419a8e391c36389c33f8e591d8209840b94119810200ec01680750b1a365409d816f1d8a138c00a886d10ee21cc41c87df119a06747558e2d0232399c34681931eea21449f08d72833b0204271803b0226105403c8eb70b1a127c90d8b730a0a195a0b7c08100f23adc1be83371d56386c26c807f17b904ee04085d70ba6386c19b8ec48233020403c8eb706fa38b4762823d1ccd03e6073802c81df019413f9330818308c417340819d0a00b40228edf1a09017e267819880b31fcc2e5945e80a3135c2718eab09e63802016c05f1b7600b470d80811d7603e474a805900a23a142eb8b0d04da3962040c1b904e20e1a02fcdbb0b1e017c6808eba80bf0464028c1ef03ba47f4076402d866e03bc12f82830f7609d4713802d1cb23aec2e4803b082a06e40f7878f05ea0cd40288dbb010205bc27180c11c0e04ec2628cb7099a16d47158ea700be3912028c0ef050609d4713802d1cb23aec2e481b9099e05bc6dd402d805a014407782831a0902766a48204805b03bc1418ebb037209d471387bb04be0cd43c7878503ca16340168db11c9e0204197831d1cc60e9c07a8e0f0f6e39fc02f80a71c69017e204820f013a017a077d28d1d0a074c75d85c901de4b0c19a832f251a378c2c687b7005a1eec73a8dbb1d3e115c23e8093083e21dc3eb819d1cb103be197833701de077419a81e5037a0702077c32f066e1e143be876500f23adc2c685790afa4a3419a858f0b1a03bc474832b0a0903be0c584cf0b1a49ac94681d30f763aec7338dbb1d0a3b0474f80f508ae11ec07741d383de077493780ec838301e475b87850efa16346c3411981f2046474a416f84d205ba0b9c2d109122be20b7c4572882243a09dc0570b92115c5c588fb08fa13c2095c00d04b100b6016803b0062368a016cdf9005a36c208ccdbb08a63a1207cc58f1bd103be01d841c8183163c2c680ef01ee131c759407f9bc6386c1618e5880f301fc2a3878503ca163403c8c831b0a04ac24f8e2d018203e41d681190266377c1a4816f1a56) (q (ReplayFast.packedGroup 6 0x66e000833306f20cc41448245049219d41f68e15034606441e782dd1ba2169c28485050afa1a0425b819a85bb00040c883cf1c2a0dc41bb833306f20cc4144858105ba333c9db42dd848a00041d682dd162e34c46b7836d1a190b7612f8ccf044b0ffc96b89310b96089440287b328ea465c16e901a87f71d6403c434b87320d2a1e1c10d08b90d2e0d683da85bb138c270917a8593099c22642c78de21bb410242b39e0e0ab47914181860a06042a142af8caa274a155d02d058a3fba14cc04b27ed09de155909320fe3c2c21c907683330b148bf82990331090e27184e12305089e16d811b05d60a74113423599760b0c119d08b20e2114483d420f84660b0c782908b08ae41c20e8c0790dce090a0cdc6f500f101c682482b11f15017e0cd8f8705624112016c39901561bea000c05f00020744038802d0bbe49cc936800f0d8a4e3c15382a30c9a32e41f480bc805b0744212807103a2017c000928d24da078407888ab005a3f520f0ce2b0b4a49b2038c05f000201c42ef926d041e177c0f04071a5de01c40e8805f00024a3411a930b0f5609dc3628459090e47dc2168bf305fa34ba13bc05f0002000c0f4423587da010c9768e2f045a0364128817106261694078881701560aa40bf80dc83d303a41fd4071a5de000402f807100864bb41b18e2e80e3074498587a50f5601c4000805f00060e1c06c8f7704060fea038c0d907da074402f8001251a000c11a93b7009249b4016807123da16940518e37028e009c0bf80e900a1074633f81d083c34b641b292e883a3017c00092ad001e037c961928d04ee07a49e281e1055e0b1c0e842a18bca0f743334277800207a49428fd483d3017c000831d0cea4ab400780df258617941ee81e90ccd08d616482c71f923b7422b8fe683d34c8c8e392af0df500b60f480e7005907a615782c921d6437422b80e71e4d06861f6813f06250006000828300bd04c634180e101d201e406486f5042605ba090c0030436104204ec1df052207c2000c05f050200041e1805f04520dc40d0809d024204c424484588263017c16482c71dba0acc7f341218d8a02bc02f815f070e33ac216840a813b00048e383c300be08a46578131024202740f0c40903c2115c0f4409da78a1914152809d063a10ea090c1310002017c1148caf055e0b1c09081d19da23e5c22b8fa0824300048e383c300be19ec09041318002017c1148caf0342471c1e1825f026219ec090840903c207a420e8031087a183c0e841e99f6e0ac486841e19f7e0ac486b41d19f720ac48694121845608d405386450242199a0d0d1c700063ddc02e9064826300041b891c700be0e1c5848121863a04ca000c0e7000100b623484670902115c0904001800209dc02f822b158500061b8800104ee0f0c02f82290456097c001815f241603a401680a10342069c064813124d20b8c0be82a303c201546b2846908ce34bc6928d671ad6150427c402d80be08ac905800104ee0f0c12f805f04ea0cd419b831d08824e8c2348467088a015c68f8dbe8003385413b80e70d7e039c1b883c3278e385413b805f0452000405081a101920ddc0c5802c807734c417c8cd4805b0f0c02f8275066e0c7423f82a105ba32fc66c92b115d9000607380e9078651b4340867b01c24f1c70a827700be08a412f800304ea0cd419b831d27460744016840722a6452c01d8f3f22c6347400088d2805b07a407493c71c2a01bc1a5848b1d5e00dc01680c50a3236ac39285050422358c6b68cd508ee1b520e8c05108e60742237c48b00a109de16482af0786017c114822b04ee11bc073920b063a518c05182a3088205ec064446f84ee0abc1e18e15278e039c237448b84263aba237cf2121ca115c86d446b80060a441d4427786e209dc1e1805f0456122c0af80e724160e1c23580c5063a11ba246c17b0881122e13b82af078638549e380e71e42439484c841d21b500c601885c911a50f0e1e1827701a11226675848789020b2c7df84571f6d12068b58457229d0ace22b8ceb1f9109de13a805e84874bf49db42339fbe14b47e2420f8006036417a80f1048608b400780430cee471c6a441218566435a02ec12104ed00ee80890af229643548989153041e00ec16e80f500ba08ca150d0d705423c6a23fcf11215a42a47fb8015216511ee13082110ccd11ce7418dad083a39e2238d1c720c911be220817b05450a8620e90d0813b0a8404e446d82da072a235c2af0592426c8758f27083a4372234cf4305663c6a233d0d10566453a22ccf4305963b4a222d097056642c2220c0a3019e0a8a21fd2db02020d1221ed09705623e4221dc1331b55102678d82b11da5101e203840922a110e6288890e886f183439b415f80061e940af8684846b4f1432282a5002e02ac33382350cc64f141528017015603eca49860d04b9109621282c9058e3f82216cfc105963eea212cfbd0596459200ac03100291086117862100a2051c0e044118d861e8c3b243fb80920364117862124da168c2d280f11db64c8c06482a9077601b40b743c386f2045204ec003045602721ddc25b05c6051c028405f87f6104497783c30cfe039c02f90690786104402f86751db61a0470a83ed0006036498e928507ba03a466782c1032204944d683bb018e05ec0b78069042604fc0a3841f87920d0a1ddc67507da) (ReplayFast.packedGroup 6 0x6ce32681b2852b09843994277989e08d20c1c3230756060c0bf8294813f027c0644267805a0fc40d9805106b201e2121cceb23e60a2400684028477099c22786eb046d06ce1cd82a482070eac1ed405580aa080c0618001079a040ca2a81b30d0e07c40e5c32f1ef906ce081805500020f3406180c505460cbc0cf410380aa00041ec94b10406040c8e38f771b5601ac1978dab0186000403881b31fa9040e000832f000201541ec8dab036a06b405994b10406030c0388e151faa02fe0048037276d01c6158822f06c218840e04055800201c43f0807100aa030c9ea81031faa02fc946842d24d9055e3d28156820722ac1ba8114817f4f5402a80c31faa02fc22685ad1c562c8a05fccb505324eda038c001065e01c2050c2c908b61132038c0bf1b5e1a0433d80550186000405083d5079e1d4433181af1faa0a9403c80710c160c5c0e940a1817e36bc8e38055018600046d580a104160f1c1af8037038206cc4108bd717fe2cbc5de810317f506ce038819b276d028600083db07d202fc6d5805501862fc4340867b0ca60c6c0d982fd05ee20845ac8257014210420d9cdab00aa030c5f8800107b62f1c8e38653075a0f8460680a10ace3da41d5923d17d602bc9e2819b268a005c22781ca817f01540618001075a02cc96193c7017e0f9c9ec83c706be038470a93d51b560bcc2268821276e2f5c5ff8b2f08da2fea05fc0c3278e015496180b300020eb49ea823b079e1d843a880bf178e3854a3681e30c4206cc7418e1911aa00242a183e1055a044c5ed8da71c82132402b8d3a84774f5406180552586194c00083db1b562fc41f4825910420f8405080bf81861a047ea8e1505924eda050c0c300020eb43888499178d015600080c306620ac4117821700aa188477983d50f4a00fc34287610eba1d44332866301f201e410282c703ca0974006801700324f546578d99238e101c2838543047600ea02ac0010142471c3f08001079e0ac40618dab087200041e78dab0562183c1e383e9042e0cc418d825f0186003402a8017195e4f146cc93b70756102c397873105d60d14092857d017e170c6658409056641cc6588dbe81430004158860f06c2000406193d508762ddc1e383cf05620cc418d825f04ba390c2d185ad0d0a482c7158777276e0eac0508187052a15f405f82af04ee0ccc121443b879e0ac46d5843986c20972216c5a3084f11349db441d80d209520c4c2db013e0622203c19901860a24a1d93b687f703e40e043c58ea60fea16dc0e901c20142161cd9b238e3ddc10183f10b5a0702158c32f051101c620382c3056201c41e284551df5030e061931c853b0b1c03c41a1818e0eea0cbd3d502a1030e17780c282871fdc16582c50539030e061819702371f8400040c3832e4c2c3d283ed00020d2c21380e70186050c18940c3884e00040cb930b0f4a0d2c05180b326161e943d4879501860b6c08d83ed00020eb406c92ef199e03a420e81a1045e234402593b704120bf46998d351a0634dc5b68d390db2159c2fc420997c22ffc1048bfa884f00040cb930b0f4a0d2c21383ed01b24bbc074835500a1109e0cb80c326161ea41c1441d85b6046c0d680c703410bd63d181bc85af0fb49778207037109b616d811b07da01e417a82c70c1a096a0e8c67505b6046c1f687a9057a01e20cbc0010c8a030c0cb83cf0eae1d4437d801705b6046c1f686750cca1074178419785de36ac000802d01860fb4977819702e20c4a0cbc0d9018600040cb83cd04061bec0c881a5a74e03b20cbc68125de036433a8001033636ac01686530516030c1f683db0cd20e5c1cd807904da065c17e83570706074469a8d2f1a722db405c81a484db4ae4075835b00a1065e0618ccf0336065c9db8bfa832f030c667819b0396065c00041cba76e2f820d2c001075a159c92c81cb19fe22ec45c81cf0fce498441181a505ae09bc1368f4b27d208f479d442581f2096a20ec07901f20b1c12d429d853a3e0a208c35700f1102615682c31f363e7c23c8f96878b3e1415890428187030c98e4277878a09dc15690e88487090c27084df23120b1483c4243878a090c8e144079f320ab403893ed1d9d0f0e18d83aa85d7190416ec72b04090a767c284511f15030e06180d9020a4bbc1248e508477133c11d873e8187030c0ccc32f0001030e14482eb048e19d400083310666030c1e68199041f0b6c08d83ed1eee080c0638edb037638dc01385a5078506660cc800101860f34199837706e20cc48f08e370b4a482c00091e10376097c1d68ccf276e089458b8d31256235b20cdc5e31ba1066614482eb0002030c1e681911eed0606353810d09720542061c00105120bac0c0930b0f4a47dc779829f0732478498587a50eee1de4667800106660ddc1bc837106360cc41448247048a092433a825f05b6046c1f680e903da2ddc028804b02a217b49db9345040a15f435384b90332030c2aa418180020ccc1bb837906e20c6c198828905d6091c12282490cea0b6c08d83ed03361a1c3408cad0302178c18884271be607942814181800200b433a82db02360fb4029818102220f6c11b876103ca141a088c2db02360fb414e839b004e01e408884bb09821bd20c0c2db0236000410783ff07b619943b0818105b90ffe16d811b053a0e6c1e780270b021fec16ec0e50aa9))))) (q (q (q (ReplayFast.packedGroup 6 0x100c9a883fa808f0cbc02340d19aca33446b38d2f16023492023c1a5037e0a2410b80d1008e4c7400080e101d2064c70a86810cf651b40c08dab037a4f5421d8ef2830308bc31082170ec21d443318665030203e410281e507a22bd20e3c001165506fe023867f033d06f606281ad018e10820d2c0e701a1064e023819e81a30cbc06840b981723eba0c0c2170eba1d843a886630cca01e407c82c7046e090c0f284fe8223000471493cb1b9903c6117862104ba116c20140d1808e01c6000820c80a700048639125057e3eba023c3ad00020a2c0238653285600b402980b3278e068c16a92ef048a20944138847117e039c13e83771c2a19d406c868105b6333c03c812f276e337457f8d0f26ce3442029c0470c8a00b403880f10d0e19ec33f868123ee060406c92ef199e09241228247038e3ddc1978331063603442118ef3276e014c08883fe81a31a0433f802d2856086400087610cca0f3c11b838d0df6003c6578b6501ca03442aa41818d0219fca1593c50366005c1b08403056103c6023807104f64bbc04280f08263342c58a8d2f021b04d40fc40f18c8a02bc9e2801f03664d8ca15821900021a0433d80eb189e01e40df826702a21bac377851b040a08dc2f0872d06620f34282857d15e901c60458207267e1a1c06c81be808f0ddc023867525de09f48fb83ed00e2091c06c827f01d2333c13a80e70346028c124821900020ccc07881bb018e0f3499680271c6e083c08685a5085e2bd2078c1050cea22ac18d833307da1a143d2834b00a250240d1821900023bcc0f68b77053e012c0a893b70bda4d14102857d03022ce42aa8d6d08ee4482038c04725de09d48f04047808e1f84715942701ce03a42d6839900e1011e3f09427073238ac2da9391014650b405781b304321894000868323fa0b6c03c83590dea04c428d80c7008e0ccc1e785450a0a03c457a40119f4e004487941438406064a078c6250c5216042be80d1268a03c208ac0ab25a502c615482f10c0a036a02ac3050a8a145c03c403b87860f6a000c03b0cfe00ec08a92ef0c0a03640588055034a000499e836f257100060d287a90076045497786050cea4c7402a800102864ae49d38ca10379050e08a81a500aa00ec0fb87a90c4e19d444680d907da02c40008f7702850696058811500764bbc3028055287218b208ac03b0cfe02c408a8001039602c401d81a50002080c05886871b5e064e1e681f0822b00ec33f8115007602c4000867d03260f9c19780bd03663df20c9c03b016219f40c981a5850a47820c9c1150f52015401d81af0c4e02c40008daf02871c1c05241158162015401d8001022a050c1038cb91aba1a0c0d2828501c63df40d982a507320fa403c819311a20cac37a41a5840e02c400080ed07e2072a0a1c0b100aa00ec00086831972050c105832f1efa0a9c1f881a48287045401d861300020eb455f9359178e1db47ea839126ce4ac43ce88bb114623c4a4a92190286077411282f700fa33045ac93db017215940e7422587c22f8c5e6823f0de603ec5ea41dda6ce22ec4519495028600ec309879d11e2486400083ad25622fc41ed83e903ba0bdc03e8cc116b24f6c2b180b9039f073c17f41dd97c62f3499986f30e2201e20ccc13f05b502c6000805503320fb406c888d25de4c74051803b0c0a220c05881c9840606b4063819d077502c6000805503320fb401d8675263a068c97793d5086e02c20ccc03b0cfe066401d805524de067a0ccc055007600040d1942d1c564e4405e8cb88287050c17e82de814b188c03180a507b5050e5e282f917d1046e02d807880ab0dc402a40f5a4d61942078c2050dea046402f8ef280ab0ddc02a40d183ba079428240c38732234437a407f8c06149202fc3e900f201fc16e4055807619fc01d8055033218ac08a805f04fa0344a13819e80bf0fa41c2803b00aa0664315811504be00041e783cd16ee4f5413e836106360ccc19880d11646068c1a580af00be15f49a2815105b502c6341807880bf0aac02f91c1211a45141ca80f50391017e1629067211e422407a868d123221e411c4055807619fc08d403b8076039c02a403b8076017c8f0403b80aa050c043803b045a03c4946805f00ce030c45580b11fa9050e02a803b274e030c02f81991efa0a9c2d2938f00ce22ac7ea941d0285017e02f80c3007608941b98fd4844b00ec02a80df00ce09da0dfd3c5005a50ac06a805080bf00ec02a80df01864e9c9e2805e83070af43874169847601e201dc05501ce0de408a80550112021401d87a50d0a32bc0b480010ea21d84061805b00be0b240579363046a03941e5840a807700ec8f0816985020152058ccbb059651ac8de403b8d0200040df8ef307d20de408a805501120214045825f018603ac0718caf1a4202841488051030608d414c82130162178402f80af03664d1403c857d0a3613fc0b4822506e200ea14cc379022a0154042808b01860a6400041839b5634842f28dd105d6060a0dfc68100b6080c02a8d21051e02240718085018600040df82230162179402f83cd26c502c63338dd10c8602c20dfc05506f2045407182031a420a3c02880850116030c00081bf0533017c0d993c500f2007c1ac8150837f080c690828f00a236ac044833b0bca06fc3338dd108f616d432180b1028e1bd20dfc28f037d) (ReplayFast.packedGroup 6 0xcd4011815f02c905fe87e8f2b08ae43d20afc01f0052056c19a8049024e0554630914d02ae4a3410a8053000208046498209008e43f4795826b213d056e09381530051049e0aa94550052085400f812724da012407480e1014607842d185a50552032498592ef02f647541dd412782aa014c00f868702b607dc45592850416049a0adc15b00a61a1c0aa9409003e00a4946800102ae0cbc18e833506ba11c430793b70449056e0298687238e0554a2a8c6100520cbc0ad820706263dec0f8415b803e008a0aac029003e177c65c927324de4b6400792ef054e054e197814182aa000455c92a4827f031406381ad0331029e30286971f1a104a014c029033d01565f08bf317fe0dac5fd404b80022da2014c0a700aa478405a80a728aa055c029801f0002056c014804a816b028c10c80e101d2333c11a82a7001a16b4226404b814603840748001009602d40b78222816b028c07080e91dce0b040b2404b81460864000813f0096031c9db83870412414487e82711e5500a60a980a304320384074834b05b623440a0813f1d5e09fc014804b018e4edc1ed8209070a0e5c1998b7b05b2057c0bf82711fda02d4827417fa21243c411e900882bf3bf47968ee306023ca20adc0a728aa055c630940923c2014c00f80010706057c16d834b02fe333c307815b033905fe051800102fe4f9c111c0c900964edc1c38033a0a243f4795803321ed05fe0008e370b4a482c9db814921f5057e0a5814f0896416479791230066443a053d1e1014e067a0a6d05f214a2d247994143829e1bcc0ad40dd800238a472d82b91c1102be30086f4814f007c65c80e101d250b47158e3725de4b6416085db011b02341a1839d03d5023608a81ea80ab0d1c02a40598d0e36bc7bb80d90285014e00f80e301d650cc1428043045a169402c806101ce014a030c0ab05520a9c0bf867501b90166a2a806100a205840464055803e07dc45988aa808f057c0a4401f803e33ac023928500b2000402a80af0cfe088c66780a7278e0c7419b8335087e053467580011925029e02a867f015e007c67580011926029a111c01f00aa179433d867f015e33ac0239285042a01649db80a7009203a40f6800119d64edc18e8337066a10fc0a6cb090292062c39a8b7b200a449c882814d21dd07b60c88645278e028c33381ed04824bba053c0af00aa19ec34080a7238e011c942801f00b20c7419a843f20ca2c22053c01f0bca191433391c7003e011c11180a7063a4aba111cdaf238e01640239285000604c40de811f8496077202ac047003e02bc11180550092047c6308003199e03840748235229a33ac02c92850002057c6498148846b028ca13848b07ed01566678059003e011c34391c71b5e055402a8c611ef6067615282a30b5a487a02ac05902aa47dc3078ccf003e33ac02392850006000431486250cfa1a0c702806b0892005c0ce80551dce0a9c02f864d0a2e0cf41d38765065215f45bd850512262ee2111c0af003e33ac02c8047250a047c63093b702be0e1c0a4817b1ef505260a48d39076e3452107c48d1dcd05463d2876482930ef41d78d28823f0a0c00f40af8502007a04cc001166501660238057800243ea018c001056a3c5c01990c480570004018401f8056015c02c8e150132007c144804704be000430793b7023e00c65ad8031056a02ba08fc01f00ae00ac02c8e150512183c9db868101d2038433d8099045e18840239285000619140c893c705820d840928247023e0924001840f046d047e051822f0c42000c1c380c7044605bc113841e815f00049db8b5b1e3a431478b85cb11a5026612f8047003e015c14480010c1e026202cc01f051200ac023800304be000458d80e101d2183c05182ed0d0a026402c920b009616940648e2b1c6e091c0b791d7020e009a02cc001276e016482e80319dfa4154018905280b300049db82cf1e6644b402c91108133414487e8f2b185243da02bc67f04fa4bbc0238001163602bc0159427285a189400f825f01d247f41e08099213e43fc79590f521f243dc02b864681334494167905880570d8400f80470132047c33f8289037a000412f8047003e047c33f82890c1e00ac00180990c8a36bc09286810cf6471c9428131276e178c2158423195e0d0c0078173278a092411b413180062c241c38d49080100ae8288fa921fa43dc79585cb00561062088c0011c520ad4704409980022f7c04c82cd057640f204cc001013102760008faf059a416200fc04701ce047c0458361003d022ea158110803f011c942827b25de039c08f867f041e08d403880e7023e190433385e11b5640ac3c08c4f01c603ac042808b0006027405793c526c6014400f8731073e05441a180e7011601d40008b330a3e052427782390a160e1c098423584f6011c073811f0cf61c9c0538070841f011c942827b25de039c08f8c4f0d0219ec33f80eb010a01e4164820f046a01c211cc0eb01ce000c14793dc846b00049b1812d166608961c390fa841f011c13d92ef01ce047c07180eb00e2083633180850116000c04e936300a2352457583c90dde08da0eec6630cca086c14e411f8002047c8288fa905a243fa0e7c7510c82199a0e5c75d0ec2198c0d28021166606fe6cc850b14bd06f67bc82c2834b1ea43328182808f0de40234193853648a20c0c22f0c42)) (q (ReplayFast.packedGroup 6 0xbc0888039029a095c01b8821005500be0bf90511e5600cc2e5802f0d22050484f405981ce015e04e80558012015a029c003070e0524101906502de04a402e404f8006070c0e2804105c5004e06280c7002500e60a68149061e033a016c0011f5a19b4597822117f10086193834280270fac0a3802700a2042c1ae400980260dd4004401380120dec0098021005a00240a98015066638540008c93002a38543d483ad00021c3c678878d0dd20cc45bd804f0072142428282db037604240cb404f9ac635b46b8836b1a6100b60738021802a0084103802d0bc650742158c0e805b008400a80131b56054c1d6801f0002022c016933d01ae03640358259276e0372016c2071a42021c07180a702c20142010c015002600840cd80708043005400480210026080c1b281db03e600b433d8dab0f52054c1d6801f0002013c9db8053018620841178e8d263a0f7435081990a1601e42a386d300aa02e45b6405587ea4b244328d0f1632211c9b9404f866600240a98126804300b400a802101d900e62848505036214ec2be402d802a004c00487a902a6022c0168261007100b600a801f274e00243d487810dd203dc0cf4013805a004c05980150cca00243a8866303a21ea40a9801f0cf603a470a82f5030220840278d1b00f1013e37286e7057a1124417402d81ce004e01680130106005462780090f52054c000808b0142072a016c02d002700543a880090cf60bd4332866303a21ea40a9801f1b5e01e437286e7057a095c2248013104232bc417402d802a198c3ae800902a6007c00d81a48013013c1b9804f06c60022010c0d901aa05e2004c015001236ac690804f040e00840a9801f0002016470a802d012a1e1c01b813f05b64edc0b88821018500b600a80591c2a00246d5802102a60eb400f802d035a4c749ea8257089a20849db8054812b005402c8e1501661a040048dab009e081c0108153075a007c16b8257278e208408180bf00a9016600a80091b56013c103802102a60eb400f8daf267a471c343803701b210744108055276e178c02c4009809e0dcc004405988560592004c0150ea2199433187a50042054c1d6867b00120fac03c82c70026085c657882101e1002600a86650cc61e9402782070042054c00f80090856385460740098ea21d84000805901660f6419893d5001210940508821276e030a02cc2070002022c99e91c701ae02a40dc82c90129013e00a804f0bc6073c04c867b002a178c8f980131c2a0fac3408079058e1914038404f809e0d7c04c404f803e054c010804f013220841aa835707d60054340867b00f21d440aa931d03460e6c02c83da82ab073c2d1825903660034038930305b5013e0108153003e0eb40008c93009d03c61f58015003e000433d804f00f24edc4ea82c6813300840a98099002a03c400f82ef06660d1c9b1800102aa385403841559b56095c5e08c931e5e41645a490a081e30f5404cc01f0705008607380150cf60082014d2ef2789008600a808b003e1a0407180eb02aa020c01085a30b4e0d8c12d92ef005201c2010c0150116055404380eb01c600843338d211ba2190c15b805106e6029a010c01501161a0462780e302aa020c05081cf00f2026400f80010cc61d841368021058e03c40b14021804206fa0b1c01f002a055433184bd0ec21d74627800102c614245bd83cf17ee343466a8d2704620a3484c415581d6038c00a86810116007c9d381550b4616940da8071002a04549e28ca100a24bbc1ad8078836b005400f93a72572067e9778179a78a01c204cc1530131055600a801f00361a0404581cf00f205e40aa419d9ad22c546b393e11a1505e633182c707aa0e0a0aacdd100e1054e33f8014820706d4081406f80de05142274023987e008a0a6c38702f605220a0c26b0819040e1928102814f020c0bc838107b5012e7b68154802b00541b2804a809f2f845788bfa8097013c00a87a9003e012c936926f0bd20672025c04f002a0dd407387a9003e000402580a726161a140ab93910c122c8406ec82117e62f845fd834f17fd029e025804f002a0dd4073801f0cfa47f4053931d255603740008b1b06621c2c3838bc116f605340e380a503760e8c28484851ac5029631387a915fa0292053c0150cfa013c07080e9003e50b40538015009e19f4a1681531c55012e02780e901ce00543d480010282515498586850ce64e440258b31163611541da8ead26a200da0a0c04f0282067a053d2ef014e38dc0a9c64d0179050605a91fd01ce000458340c188c20302027d1e102a60cbc18e8141009e00543d4801f238e318498583a702a9013e00a87a9003e013c0ced2290d09054e8f0815323c2007c97492ef0cfa085400a87a902aa1c1c03141278f521c3c3c681268333328406d81b2824f1ea43878cf1024d02de18e80b682bf1124225815b8b46367a0aac2a505461694007822c824f1e040e940c397c22fcc5fd8b2f0aca0e4a014c1b300f2030c01440539ace35ac5bf8567008f359c9648d2e80530a940f885b5028a1bd200ac01f0002014c014928d02aa3184a2a812702b649b402480e90bd200740af832f229a0c7419a81990c1e0d549db809f008e062c79590f51ffe440400a90ec83335024000835d016e3abc9db804721f5057e093931d003e00a40ad926d0b46095c0748053065e) (ReplayFast.packedGroup 6 0x108c1a193b702262b5463c8c7518d631c42b18ed6808b183c01cc3ad005a00e430e803b84be4edc5b28f5f251a48c2009c0110086001c12f800125de208410a928d008a3184a0488ab187e077c0eb81e70d0e052c0a781e10026057c01d93b7063a0e9c03e404584be4a341f58681255a17946d5800d009a199c2268261016e1b4c9db8ad518ee31e463a8c6b18e207f409c8159032a4e6c63740438022001c12f800101ce4e9c0538e2f0c1e011402180b9266a16b423a80b48173029c021825f1c5e0114307801101ce001c000931d23ee02d610e8c8518d61874772821d232631ec2198c7e8087097c71780410086006c07180eb000e0fac6d58e47266a4c741ee830d06aa014408a8bd2814f097c0088007014e502413280a980364e9c02181470045029e12f82968143320c0548c5a813b080c10b83eb002e035c0a581c901d901f6584802c80a7080c001802901c20762014c0ed00a2031c171401f81ae005c0068e4700d203b4064817d00a500569db80a118b100461b28007800e097c03e801f002a0004008928503ee0cbc95587cd0002097c03e8015002207dc94283d50052001c03a80b51dbe4e9c65c867f01ce11d410e819d190a110c61b4029994a2b846208ca718ea34b4615401f800201f4014834705de082c94283d5013a0f4c1d680a5014e007c05a8443186e2cf462280c11871029e03e8001000e00a494283d505de0d1c04e80a507a60eb43098075014e02d405c8c37167a3114060cc310ac62c441a084830309029e6468ad905ce30e200fc00115c62d446218ca901963152003c07d002a097c000800700224a140fb832f07aa02cc419401184be2b4c6198c5918ce319400f861d05cd001e12f807d0002029c94281f7075a0cbc1ea834707a60c6c0598821000e4e9c04e80e7014a02d405c8acf188630dc59e89a5188a30c436f861d0f3a534c06080110ac64f8c08b8ae705261aac09e40c1989e36645a540b988862b8c41a8ca8816b30bc3cc80c0813b31dc61a8c6d184231e404e8c488167182412b8dab1155029e12f8382814b32946208ca7191630ac629809d8db61e5c06982310e2e20c203ec3750053005412f800115a630cc62c8c65026a007c76393550fc61dbc4218351045e08c49778c1e802b02d400a87a507de097c01f86c30052189c311867f0e0e0064090805b05a623041ec83c5065e02940d783888053005412f83ef0d861e940ab86650cc600a40d7818280c71e8493b805d27ca098a014c0150cc61994361803f0f4a00041f7825f013a00f40fd89d1188231d415e813500fa03ec0fc815d075a17fc3f187e725e2210c432802907fa4bbc3b7934680331c1c01f811a802b00041f7801900c601ac33480a7002a165c93b88bb00aa02cca5580b1986e2cf452b8c44814f018c00c800100e202e2031c01900020fbc00a80a7199e018c02340a9968a52746434063a63a0fb412f81af00020c1c3d480a90e0e018c05880bc81534bbc06c8001060e097c3428dab1c8e0c4495c93b6808f0fbc023802c814f0bec1f7825f17e21e6c060401587de027405480a7007a01f400a4019803202d612f83ef070502662d185a501b63e340b782a880331ea405a83ad0006080c000825f01320c1c1f982fb01820fb498e80d925de030c184930b04b64ae47c692e904d200640348f7702de07bc0d48342818736ac05f40c19856306c5668c2100fa4d4a05fc203263a036497780db1f1a05bc37d4099813200f405081fb1882329c03e8135269902e60008ae1194a3104973822f04624bbc61540b5800249dc5708c41194e04d43cd88f500fa31d2058c64d0161025604a923c81672d441df8ca8806f31d46108c3518da4944118803681030b4c0a8805b010102a663a8b4318d6159461d40a7807a01c2005cacd15c22b5c56c8adf0f4207fc00540a198ea31e41bf8c6a813b00f4570409995c20e4c04acae50ac62b5a045cae507662b42038d49f194d01ae3cf879b195101765748ab080b33224a038c8c80af0ecc624405595ca0efc558405383c605ac0bd8294808f31e41df8b428073319c93b8ca4806f499464b403383be0f2407f83428063318c39d8c5a805b316493b8c74805700f46198c5918ce2e942218c1e8053320c6158bb31882322c0608c9e803f2b4c03e8ba4802b0434620400989ca51f2000c001003e0054004928d01be19fc6498015003e002494692c301be4ab4006867f00560eb4942802d009a11c434091c71b5e003c1be8131005100b61d691c70d0e36ac213805280570054004801f255a003c6cc867f009a037c961928d00020cbc18e8337250a3ea487a8fff02fe43e4876910108fa23cc0234009802a19fc02a8059002a00ac33286630f4a015c00492850006007c33d80e901c251b4016931d1c6e07b4393800d04d900b633d8e150cca1e940018001278e2d6c0888033005a2084348803120a6415c01b860d01f203ec23d872501a211e482d40378f4a077412b4033800200cc15a90c308ae3c5a019d05308ae3bf2017c0e916ee0622016cbe117f62fcc1d787a1005a2f5a015c0150cfe015c00492850006005400f80591c2a00aca1593c701460364977802f01d202d46d593b7070e053403481a0805f4bbc00480010c1e00ca015c057002a385402c8009250a007c000931d01d236ac649800116b6))) (q (q (ReplayFast.packedGroup 6 0x39c0448085050201d40c582e3006b016c028812f008232ec1198035043e202c3ea80bb011e024c04893c51b32437a020cad518ee4f6c63a403b80b6004a01cc9a3124a2744a5089ae806f2d0c63c8c75293a316200fc00b15a5006e6328ca51882008c1b6401786f2004603a800700022af45d0813517522ecc0fe86df28f64fa45db8ba50fce0f5c45d8b250aca164a007c00700022eac0008007157a2e8409a83e5176a0e0c36d834727b252c45d18bb7164a1c5c3cb81f502da03f2003c01b001e0044003820704be00dc11786050c42005c1ab92d91aba32e42ec85db0d0619f403c801f263a03640f58b9b01460e3a00fc22f0c421814103933101ae01a499e841527aa007c18540178036003c0088007040e097c34b92ab001a005c06b931d267a032404c92d8806f006c00382070022097c01b926f066a303a01bc011008900be6158c2d1566306a011c07118c9006e011800700360d8c12f8011000e081c017931d0cea036499e926d1db6012401b402f84ae056c12a401b800e0d8c01180070022097c00091ed00364c7406c933d03ee00740ab803b005d00de04c80c8805f31640168c79008e0ecc06382271891007633a931d003a36ac20d81908037008c12f91ed045e188400382070022000412b841d04aa168c8e3800d24164c0c94293b70035008e0038363004500ae63a803d18b1008e12f80111042008c00083070ce21e0c977800f000e00fc1978373063a00ac02583a48047008c1b180068047097c0088821066a4a3497780070002008c455801b005e49b42d180368057097c01580a4806f081c0b2806f276d00be0088c11000d008e12f801110420cd400382072586303a00ec25b017e4f5200dcc2118b20bec01b4013857a060c3a680788023001c008816106c6097ca0d8007010e020c12d82550b5a4c7403083128023004c33e800706e6001c007801325de00441b1801a80230004003825f040e016c0b08cb9065a3b7c03f85d901ce004200dc001000e097c02d8161065a357476f92ef015e1a0c07380e30cfe010c03c82790c960872009c00700b60dcc0038161001e4bbc043820704be00041328215251a037c11680e70b4a0046071804300a209e4056821c801f0dec003c013007e0044009800707d6097c007801d01d2006c33f8cb925b218142ed801f04b24c7471b835701f5007e0068069034e4c0c3b5401b803a0384074800f042e006c00987a5000e0fac34286650cc6077416380f904a603ec1aa8725005200ba00ec00f0022006c00987a5000e000400e86130cfe030430783eb06ae01e4392864b043a32146418ad718f631ac3ce88cb28a5007600d8687001e183c10b80130f4a001c1f5825f00021a14332866303ba0b1c23d80f904a603ec3a8928500a601f49db928d0075003e00d80130f4a097c007801d24de011200ec25f0d0a4b0c410400f8036003c942832f0089003e008801b0d0e007400780c10cfe4bbc000821d0085007600d80130f4a0044003825f0d0a20843328663042a0b1c011401b81ce006c1af80068037004c01f80010022097c0038013274e1e9400e80651576006c3428613197203bc23a931d003e008607d82a88037097c0328abb00364e9c3d283eb0cca07743318d99058e094410880e500850076000801104be001c009801b274e4bbc02180151dbe19fc65c80b4802b1e941f586850cca077462786631b320b1c308821100ce142a009c041002619d4339800704be19f40268015250a007441080a71795005602680130cfa01040088001060e001c12f808d288a005401c8057251a0082046c25f10424a3405b815f00290136003835f00821a1c009867b0cfa1e24003804d187e2082020c01104be001c00987890cea2ff4054867d04c9004e0208013000e097c046928503ee0cbc05080450c0a4cc4053c09d27a90286009808d250a0cbc12f81f70416010407680d7014d023612f8013002232e4020800707d60284070926f01d2011496c85db01724c741278e3704fe023205cc0130022097c0038041014249bc02292d90bb60fac998800d02960d24193930317a5028612f8013002232e433f80410002030405c80d90d423ddc10e80a08183097c94685dd25b2011205cc0010022010c020801304be19fc05c821d001f097c65c8475001e49cc02240b999724cc400b80b588ea0872053d3310089009e06280c7004d01163e68b5c8083004c3098011000e0fac12f80011dbe0114077931d0d0619fc07381f723ee4e9c65c8e2f003e0874154804100f202841d0839b20c9011612f801300223b7c003800125de19fc07393a7197211d410e835f008732146418c5b18460bec62f401f8da608746428c8314b2316a009c011000e097c00080430026085c307801f18c222ac026803900ae0084946926d009200542d281e91c5645349db804480430fac1a9835500420b6a02bc6a9281a3b949db8ad518ee31d463881fd15b90136630860f0022001c12f8001238e0134946832f276e02d402291f7075101368e3800118c2183c003835300720e9c022803b96ca00ec139826f1e09011663c8c5900ae00b201cc011000200e200fc0130022010c00383eb04be00043408dab014e0d5c0228dab041607dc00f8258808b183c022804c814f0a8409592ac809b3b94340821707d60d4c1ab8261024a) (ReplayFast.packedGroup 6 0x3c9431c868917621ffc19f94870e3d002e001837300064bbc0038001001600661b1837717422e7c5db8ba5176a2eac5d48ba717660f8c36d879703fe162c069866f093a158c21493cd063e2ebc2188bad176205141a6400b86f6000a004c00700020dac5d4400380124bbc000800b27b20064141836106f219fc0088003004a00542ff8ae1003e3102012c7a5079e1c9c0a8876906421b3409981870af5000e3148625050e00fc3d283d924b6000c17081510d7a0ce4190820508e24d5ca1380f480334f6401f87a50c26001c0008b9f157a2e9400783eb06ca2ed45d58ba917664d9c52c88b70da6222c03c8f250e4a2ec2007c001000e25dc3d2838305a60062005c00b0012184c9778001001e0a0c1bc86250c520dc4341867d006a062c0128ae1185631046538ca518ca322c1f286db0f2e0db490c81fb0b16034c33783ad076623b447c87ed18a6210c400816729161c4475f40258022010c0fe802d03fa01ac0179277036e0eb445d800311e2011ca0080250dfe1b4c622874100be0102023c1b7116e222c45d87e700d60f7c0fe858513ae276c6218c8d190a32a409a935301a64dec79285630716098c3e38af700ee1194079817480872b3c5698ab315c500460088c74806b19a4022801b004600b6619941718cd008e0359277036e12bc1d688c3004a21a459e944f1889007e652836d18c9005e65483b318a9004656a8c77186a00b40fe879d075a0092007c0070002005a004c009001e1e941f592ef000e00041b28157007e0d845da86650cc62e7c4bb8bab17522ecc3ce82c70cde524403c8ba30e4a07345d8400f8012002e977800700020d941af8361176a2e945cf8abd176e2eac3cb81fb17522ecc2b1842907164b340a18ba28013002c00492ef0022003c1448ceb00020ac41bc815727b20c743318aeb00fa008c00ac015003e30cc60f8c5b18ce2d0462e8c4707c604d42b2879d1879007e3d081b724ee22ec45b803916d61f9c478888b07622cf45a3803516750056569805d24ed003e0038001173e2af45d08b25001e04d45d483e50002001c55e8375174a2eac5d987a124ee034c2b28263031e4852008c00b00124bbc008828907ae1e9400082b106f2055c18e8337066a198c57592f108e2007c0708015185631046458c65194a314c64f83e501a619bc09a858b03f61e7c36d811c802b0cdc978801f06f200549b381b718cd0056062833725e20cd41158379045233ac10a88bb116e228c44580150086077c0d382e302ee1d9c039821b0862111c02c8509098e1dec39f8c248087080c02d846f276d00566368c2118d63c94639401187ae1e940038001173e2af45d98bab07062e943d086c307b22ea49b092f1116e4df45d84009a5de001c000801706e2002c000800725de005c144800906f20114334822905620c7400a945518c200dc1d38011185631046538b4f191631946528c5307ca04d40b6806b0db61c5c07e403783aa077c04f91c68023010c0088c5b0aca2d0200ac31d006e33ac32983450c8a040400a80238bfe1afa004c001000e4bbc00b837100020024620800b000e4bbc00b828906f2329436d8ca70f2e30ac63a8c8b1a2e3264337858b15c2080c10a8c6504520ac419a81fb08e20384062821302de314c1d987ca8013000400392ef002e0dc4977800b0002001c00b8289004633ac11482b1063a0cdc19a847101c20314107804718c24534004404799d600040038017087e002602480430a8e1424004404383fa164c45d88b70fce23c44458041185e31e46228c691952323c3bd806b062901060fe8593116e222c45d88f10fce1e6401c838b1866307c62c8c67006a317201cc8b7111622ec47887e718aa30c460e8c49189a00d618a877a804700040038379002f2e7c4ba8979157a2e845db8bb317562ea45d383e5026a1e642c281fd26c2034c3378d170ac61b7c13188b711722ebc214807700f6222c3e3888708a610d4792937b02ce03cc5d8845f0136118c3de87ad0f721f3c00b818b02da4d143988ba2802f1f1405d941909261b7432c87ee802b00446348b41188e0ee40c2401180222d4c62b83b125610046a4e8713167d002e07592ef001600441b080e7000e00044bb8ba9274e00fc00a401180ea001c0008361173e2af45db8ba917562ecc3cc80d30cde1b7c0fe8563026e3b54a4b8bae80174bbc00880e701c6005c00587830f2200fc044808500ea00041b88023007204b4023804900d6010a005c01101c60a0402087a50d0a00d403a800127b200e4334800b0086012c1f4804c80974f6403a800100960a44026c04d194a31042ff836c809b1e8493b93532905012e028812f02ba51ec3f18ca51882210ca1e948b0bfe0c0c099400ba7b200045698ae1001649dc39283ad00ba0fa4235820d01f500d600880410f4a1a1462780e301ce0224042828100ea001c000818b07ae00e41ec82e3009e1d3c02d81690069010600880e301ce0224042807500020104a2a8c610d0a22ac3ca80390046011e171812d00a204bc024804718ca314c65383b311e901265698ae101160252020c011000e00040204047a7b61b7c654404180ea0dc402080238cd201140118135188202c4619404595a62b8402a8094804705743f388650046010e6198c6727c23192011c06b28f6008c1fc40419b5640ac6908c4f01c6)) (q (ReplayFast.packedGroup 5 0x2b846528c65003631046538203005206f401392e70766041c1d691d718a5002e0068009000e03640828003045e000400e8003045e1884003800d048e000413a800901b20414005931d04f603b409d86751db6004413e860f042e07fc93b81b7075a22ec4238017004600a417281df0066025c9db4017801a00240018007048e0364082827b045e188410b8001008a2b8c56780290db62b02007c003000e09f413d860f07ba108c9db400d800e0d840048003000e09f413a827b0c1e08bc0008011001a003c3ca801715c230ac6528c651916310465383e50b1619bc97386db27e2210c42388ed118a1ce40c640178002000c307800704f609f4004827500220034007879518c208bc00580190b5a005c00ecad318665214633401783fe005c0118044802f06dc45b882924ee0eb400e8017025a38ac9e74017836e005c01c401d959a2b64024939705d10066001825d01ae0004307800704f609f40048275002200340078795045e188407681c1080a4f540be804926c200e400b8c5d0062307a00bd277002e0ecca428c44801f043c5b2400b83e6080c022802300165214619400d8012000c003827b000209d4008827d0c1e36ac12e800d195e4eda004c379000f000c1178621001e001c3d5928506ce07dc3048257255602cc342875101f1001e00782070002001c5d98003045e188410b8ba503fe002400f931d0cea036400c81eb0cfe02ac00e8bb519720c64010401d85a602f200cc001000e003c004801f0cea1e945d28bb3000608bc3108217261606dc45d88a3006a0f7498e800f0002001c5d38bab00062e8400e934317362ebc0b09204801300040038ba5001e2ecc001822f0c42085c5db800907660efc1bd83ad17462c9400c817b02460804189400f800608bc31080250c0a003c942820b03ee4cc407792ab001a01a404e8036801f000c012867f0cfa184c000800717662af40fe860f042e2e9401692b1001e0eb40408bb506d22292012c02527b207dc001835f01650096000800717662af45d48bab000608bc3108217174a00f495881b7060e22dc414888b004a2e7c01687a50d0a0f740178383006b09440ee402f8cca1e9401d402d800e0004001822f17562ea45d98ba5157a4ac40db88b71052222c0128b9f01b2085c5db949d07662c945d1820302de0d549a7838301861ea41844025875a0ba49bd8f250516117c5d8866d17460ecc1d88bb70d962c92005c4af18cd000e00183730016000c97780070002007e1bd873506c60ddc5d08b9f12ea25e45d28bb517562e9c5d48bb307c61b6c3d0858b0cde49dc52c81b70c2a186445d88b711e2222c400818d26f6) (q (ReplayFast.packedGroup 3 0x322c620879f240207ec09a93f110961fa4449815d08aa1dea007c7a5045e188410b811e801b002c001822f00020074000800b0006001c13a80110cf6002413d822f0c42085c93b83ad001a1834126821101f60054101805309ba009c8ee400da4ee0eb400182170012198c1178621019a199433d87a5000e09d4000825d046e086c06b806d02e6105c03c8d4b0ece2bac08981ab00c5002e001800704fa00243d2822f0c42085c00594090d460c2408c81928017000c003827d00121e941178621042e19ec332866300250026001800704fa09d413d822f0c42085c000800d263a0364082824700120044007930b0016) (ReplayFast.packedGroup 2 0x38377000e0dc4001800704fa09d413d860f045e188410b800100121e9400580130cf6199433180cd001a003c06c8249002200140f293b7265e10ac2818761082d004e00487a50006001c13e827b0c1e00040878b650055003600580090006001c13a822f000219ec0078011001a2b846158ca518ca)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33466 : (runProg 6 (evenMask 217) (s33466,get4 s33466 0) p33466).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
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
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h44 h72 h86 h88 h90 h92 h102 h104 h108 h120
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u28 := (R u92 Z1394 92)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u120 (R u104 (R u72 Z2066 72) 104) 120)
  have u100 := (R u120 (R u104 (R u72 Z2075 72) 104) 120)
  have u112 := (R u120 (R u104 (R u72 Z2076 72) 104) 120)
  have u49 := Z2507
  have u113 := Z2508
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33466 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3467,(R Z7085 u88 88),(R u1 Z4 1)⟩,⟨(R u79 Z785 79),Z4352,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z1656 u88 88),(R (R Z5277 u102 102) u103 103),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2622 113),(R (R Z6152 u44 44) u108 108),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨Z165,Z3666,(R (R Z7267 u44 44) u108 108),Z165⟩,⟨(R u92 Z1010 92),(R Z4624 u103 103),(R u92 Z1010 92),(R u92 Z1010 92)⟩,⟨Z1933,(R (R Z5385 u86 86) u102 102),Z1933,Z1933⟩,⟨(R u120 (R u104 Z2899 104) 120),Z6548,(R u120 (R u104 Z2899 104) 120),(R u120 (R u104 Z2899 104) 120)⟩⟩,⟨⟨(R u65 Z437 65),Z3873,(R Z7521 u88 88),(R u65 Z437 65)⟩,⟨(R (R Z1208 u8 8) u56 56),Z4991,(R (R Z1208 u8 8) u56 56),(R (R Z1208 u8 8) u56 56)⟩,⟨(R Z2184 u108 108),Z5591,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R (R Z3096 u28 28) u44 44),Z6755,(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩⟩,⟨⟨(R u79 Z657 79),Z4204,(R (R Z7762 u44 44) u108 108),(R u79 Z657 79)⟩,⟨(R u92 Z1440 92),(R Z5152 u100 100),(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R (R Z2400 u102 102) u112 112),(R (R Z5803 u102 102) u112 112),(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨(R u127 Z3253 127),Z6906,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3525,Z7148,(R u65 Z29 65)⟩,⟨(R Z886 u26 26),Z4470,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨Z1736,(R (R Z5317 u86 86) u100 100),Z1736,Z1736⟩,⟨Z2671,Z6232,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z225 65),Z3718,(R (R (R Z7315 u44 44) u88 88) u108 108),(R u65 Z225 65)⟩,⟨Z1069,Z4704,Z1069,Z1069⟩,⟨Z2084,(R Z5410 u86 86),Z2084,Z2084⟩,⟨(R u113 Z2955 113),Z6616,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u90 Z491 90),Z4052,(R (R (R Z7557 u44 44) u88 88) u108 108),(R u90 Z491 90)⟩,⟨(R u92 (R u90 Z1318 90) 92),(R Z5028 u102 102),(R u92 (R u90 Z1318 90) 92),(R u92 (R u90 Z1318 90) 92)⟩,⟨(R Z2237 u108 108),Z5661,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3151 127),(R (R Z6788 u44 44) u108 108),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z694,(R Z4256 u86 86),(R (R Z7808 u44 44) u108 108),Z694⟩,⟨Z1493,(R Z5195 u86 86),Z1493,Z1493⟩,⟨(R u49 Z2524 49),Z5959,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3274 63),Z6943,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3561,Z7192,(R u65 Z63 65)⟩,⟨Z940,(R Z4516 u100 100),Z940,Z940⟩,⟨Z1783,(R (R Z5348 u86 86) u112 112),Z1783,Z1783⟩,⟨(R u113 Z2731 113),Z6338,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z272,Z3763,(R Z7400 u88 88),Z272⟩,⟨Z1087,Z4925,Z1087,Z1087⟩,⟨Z2119,(R Z5455 u102 102),Z2119,Z2119⟩,⟨Z3002,(R (R Z6684 u44 44) u108 108),Z3002,Z3002⟩⟩,⟨⟨(R u79 Z543 79),Z4104,(R (R Z7623 u44 44) u108 108),(R u79 Z543 79)⟩,⟨(R u90 Z1334 90),(R Z5077 u86 86),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2344,(R (R Z5721 u102 102) u112 112),Z2344,Z2344⟩,⟨Z3196,Z6836,Z3196,Z3196⟩⟩,⟨⟨Z720,(R (R Z4284 u86 86) u103 103),(R (R Z7848 u44 44) u108 108),Z720⟩,⟨Z1520,(R Z5214 u103 103),Z1520,Z1520⟩,⟨(R u113 Z2540 113),Z6022,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3327,Z6990,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3614,(R Z7214 u88 88),(R u65 Z115 65)⟩,⟨Z971,(R (R Z4556 u100 100) u102 102),Z971,Z971⟩,⟨Z1873,(R Z5367 u86 86),Z1873,Z1873⟩,⟨Z2778,Z6408,Z2778,Z2778⟩⟩,⟨⟨(R u104 (R u72 Z383 72) 104),Z3842,Z7466,(R u104 (R u72 Z383 72) 104)⟩,⟨Z1141,(R (R Z4948 u86 86) u112 112),Z1141,Z1141⟩,⟨Z2155,(R (R Z5477 u102 102) u112 112),Z2155,Z2155⟩,⟨(R u63 Z3037 63),Z6733,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u92 Z599 92),(R Z4152 u100 100),(R (R Z7723 u44 44) u108 108),(R u92 Z599 92)⟩,⟨(R u92 (R u90 Z1422 90) 92),Z5116,(R u92 (R u90 Z1422 90) 92),(R u92 (R u90 Z1422 90) 92)⟩,⟨Z2361,(R (R (R Z5753 u100 100) u102 102) u103 103),Z2361,Z2361⟩,⟨Z3223,(R (R Z6876 u44 44) u108 108),Z3223,Z3223⟩⟩,⟨⟨(R u79 Z748 79),(R Z4312 u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5258 u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2572 113),(R (R Z6082 u44 44) u108 108),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3427,(R (R Z7029 u44 44) u108 108),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3493,(R Z7092 u88 88),(R u1 Z12 1)⟩,⟨(R u79 Z790 79),Z4364,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5285 u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2633 113),(R Z6178 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u72 Z179 72),Z3675,(R (R Z7283 u44 44) u108 108),(R u72 Z179 72)⟩,⟨(R Z1019 u88 88),(R Z4644 u103 103),(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z1943,(R (R Z5391 u86 86) u103 103),Z1943,Z1943⟩,⟨(R u49 Z2917 49),Z6558,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3878,(R Z7528 u88 88),(R u65 Z447 65)⟩,⟨(R Z1257 u26 26),Z5005,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R Z2188 u108 108),Z5607,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3108,Z6761,Z3108,Z3108⟩⟩,⟨⟨Z669,(R Z4214 u100 100),Z7768,Z669⟩,⟨Z1453,(R Z5158 u102 102),Z1453,Z1453⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5810 u102 102),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3257 127),Z6913,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨Z35,Z3536,(R (R Z7163 u44 44) u108 108),Z35⟩,⟨(R u90 Z904 90),(R Z4478 u102 102),(R u90 Z904 90),(R u90 Z904 90)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5322 u86 86),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u120 Z2686 120),(R Z6294 u88 88),(R u120 Z2686 120),(R u120 Z2686 120)⟩⟩,⟨⟨(R u65 Z233 65),Z3733,Z7321,(R u65 Z233 65)⟩,⟨(R Z1074 u86 86),(R Z4720 u112 112),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2090,(R Z5417 u86 86),Z2090,Z2090⟩,⟨Z2965,(R (R Z6654 u44 44) u108 108),Z2965,Z2965⟩⟩,⟨⟨(R u90 Z502 90),Z4062,(R Z7562 u88 88),(R u90 Z502 90)⟩,⟨(R u90 Z1322 90),Z5060,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2295,(R Z5671 u100 100),Z2295,Z2295⟩,⟨(R u127 Z3162 127),(R Z6793 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z702,(R Z4266 u86 86),Z7813,Z702⟩,⟨Z1497,(R (R Z5199 u86 86) u102 102),Z1497,Z1497⟩,⟨(R u113 Z2528 113),(R Z5974 u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 (R u120 Z3295 120) 127),(R Z6948 u88 88),(R u127 (R u120 Z3295 120) 127),(R u127 (R u120 Z3295 120) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3577,Z7199,(R u65 Z67 65)⟩,⟨Z950,(R Z4524 u103 103),Z950,Z950⟩,⟨(R (R Z1812 u100 100) u103 103),(R (R Z5353 u86 86) u100 100),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u113 Z2739 113),(R Z6359 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3771,(R Z7407 u88 88),(R (R Z298 u86 86) u102 102)⟩,⟨Z1091,Z4935,Z1091,Z1091⟩,⟨Z2133,Z5459,Z2133,Z2133⟩,⟨Z3008,Z6700,Z3008,Z3008⟩⟩,⟨⟨(R u79 Z551 79),Z4120,Z7689,(R u79 Z551 79)⟩,⟨Z1356,(R Z5081 u86 86),Z1356,Z1356⟩,⟨Z2349,(R Z5730 u103 103),Z2349,Z2349⟩,⟨Z3201,(R (R Z6843 u44 44) u108 108),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z726 15),(R Z4292 u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1529,Z5220,Z1529,Z1529⟩,⟨(R u49 Z2544 49),Z6034,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3351,Z6999,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3619,(R (R Z7243 u44 44) u108 108),(R u65 Z126 65)⟩,⟨Z977,(R Z4572 u100 100),Z977,Z977⟩,⟨Z1891,(R Z5372 u86 86),Z1891,Z1891⟩,⟨Z2806,Z6444,Z2806,Z2806⟩⟩,⟨⟨(R u104 (R u72 Z394 72) 104),Z3849,Z7484,(R u104 (R u72 Z394 72) 104)⟩,⟨Z1155,Z4954,Z1155,Z1155⟩,⟨(R Z2162 u44 44),(R Z5490 u112 112),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u127 Z3051 127),Z6738,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z619 15),Z4168,Z7728,(R u15 Z619 15)⟩,⟨(R u92 Z1427 92),(R Z5134 u112 112),(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨Z2365,(R (R Z5759 u100 100) u102 102),Z2365,Z2365⟩,⟨Z3227,Z6884,Z3227,Z3227⟩⟩,⟨⟨(R u79 Z752 79),Z4324,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5262,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2576 113),Z6094,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3437,Z7036,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3500,(R (R Z7123 u44 44) u108 108),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4436 u102 102),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5297,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2645,Z6194,Z2645,Z2645⟩⟩,⟨⟨(R u1 Z200 1),Z3684,Z7288,(R u1 Z200 1)⟩,⟨Z1032,Z4656,Z1032,Z1032⟩,⟨(R Z1948 u40 40),(R Z5397 u86 86),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u49 Z2930 49),Z6578,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z455,Z3882,(R Z7537 u88 88),Z455⟩,⟨(R u90 Z1265 90),Z5010,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R Z2212 u44 44),(R Z5615 u100 100),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3124,Z6768,Z3124,Z3124⟩⟩,⟨⟨Z682,Z4228,(R (R Z7787 u44 44) u108 108),Z682⟩,⟨Z1465,(R Z5164 u102 102),Z1465,Z1465⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z5843 u112 112),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u127 Z3261 127),Z6921,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3543,Z7169,(R u1 Z39 1)⟩,⟨Z922,Z4488,Z922,Z922⟩,⟨Z1765,(R Z5340 u86 86),Z1765,Z1765⟩,⟨(R u49 Z2706 49),Z6308,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z244,Z3739,Z7351,Z244⟩,⟨Z1079,(R Z4905 u86 86),Z1079,Z1079⟩,⟨Z2107,Z5442,Z2107,Z2107⟩,⟨(R Z2987 u26 26),Z6670,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u15 Z513 15),Z4078,(R (R Z7583 u44 44) u108 108),(R u15 Z513 15)⟩,⟨(R u92 (R u90 Z1326 90) 92),Z5066,(R u92 (R u90 Z1326 90) 92),(R u92 (R u90 Z1326 90) 92)⟩,⟨Z2317,(R Z5710 u100 100),Z2317,Z2317⟩,⟨(R u127 Z3166 127),(R Z6803 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z707,(R Z4271 u86 86),(R (R Z7834 u44 44) u108 108),Z707⟩,⟨Z1503,(R Z5203 u86 86),Z1503,Z1503⟩,⟨(R u113 Z2532 113),Z5992,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3319,(R Z6955 u88 88),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3591,(R Z7204 u88 88),(R u65 Z71 65)⟩,⟨Z961,Z4536,Z961,Z961⟩,⟨Z1821,(R Z5357 u86 86),Z1821,Z1821⟩,⟨Z2750,(R Z6372 u88 88),Z2750,Z2750⟩⟩,⟨⟨(R u15 Z318 15),Z3794,Z7434,(R u15 Z318 15)⟩,⟨Z1095,(R Z4940 u86 86),Z1095,Z1095⟩,⟨Z2141,(R (R Z5464 u100 100) u102 102),Z2141,Z2141⟩,⟨Z3012,Z6716,Z3012,Z3012⟩⟩,⟨⟨Z562,(R Z4128 u86 86),Z7697,Z562⟩,⟨(R Z1366 u28 28),(R Z5086 u86 86),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2353,Z5738,Z2353,Z2353⟩,⟨Z3212,(R (R Z6851 u44 44) u108 108),Z3212,Z3212⟩⟩,⟨⟨(R u15 Z736 15),(R (R Z4298 u86 86) u112 112),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨Z1536,Z5245,Z1536,Z1536⟩,⟨(R u49 Z2548 49),Z6058,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3375,Z7010,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3635,(R (R Z7252 u44 44) u108 108),(R u65 Z130 65)⟩,⟨Z986,(R (R Z4592 u102 102) u103 103),Z986,Z986⟩,⟨(R (R Z1918 u102 102) u103 103),(R (R Z5376 u86 86) u100 100),(R (R Z1918 u102 102) u103 103),(R (R Z1918 u102 102) u103 103)⟩,⟨(R u127 (R u120 Z2834 120) 127),Z6512,(R u127 (R u120 Z2834 120) 127),(R u127 (R u120 Z2834 120) 127)⟩⟩,⟨⟨(R u1 Z408 1),Z3860,(R Z7498 u88 88),(R u1 Z408 1)⟩,⟨(R Z1177 u88 88),(R Z4958 u103 103),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2170,(R Z5495 u112 112),Z2170,Z2170⟩,⟨(R u127 Z3062 127),(R (R Z6743 u44 44) u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z631 15),Z4186,(R (R Z7743 u44 44) u108 108),(R u15 Z631 15)⟩,⟨(R u92 (R u90 Z1431 90) 92),(R Z5140 u103 103),(R u92 (R u90 Z1431 90) 92),(R u92 (R u90 Z1431 90) 92)⟩,⟨Z2380,(R Z5773 u100 100),Z2380,Z2380⟩,⟨(R u63 Z3237 63),Z6890,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4332 u100 100),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1620,Z5267,Z1620,Z1620⟩,⟨(R u49 Z2595 49),Z6110,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3452,Z7049,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3517,Z7133,(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4452,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1729,Z5312,Z1729,Z1729⟩,⟨Z2661,(R (R Z6214 u44 44) u108 108),Z2661,Z2661⟩⟩,⟨⟨(R u1 Z211 1),Z3704,(R (R Z7302 u44 44) u108 108),(R u1 Z211 1)⟩,⟨Z1046,Z4676,Z1046,Z1046⟩,⟨(R Z1998 u40 40),(R (R Z5404 u86 86) u112 112),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u113 Z2946 113),Z6598,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z472,Z3886,(R Z7543 u88 88),Z472⟩,⟨Z1287,(R (R Z5017 u100 100) u112 112),Z1287,Z1287⟩,⟨Z2230,(R Z5655 u103 103),Z2230,Z2230⟩,⟨(R u63 Z3136 63),Z6780,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z689,Z4248,(R (R Z7803 u44 44) u108 108),Z689⟩,⟨Z1481,Z5178,Z1481,Z1481⟩,⟨(R u49 Z2510 49),Z5951,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3267 63),Z6937,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3553,(R (R Z7183 u44 44) u108 108),(R u1 Z43 1)⟩,⟨Z934,(R Z4500 u112 112),Z934,Z934⟩,⟨Z1773,(R (R Z5344 u86 86) u103 103),Z1773,Z1773⟩,⟨(R u49 Z2717 49),Z6328,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨Z267,Z3759,Z7359,Z267⟩,⟨Z1083,(R Z4917 u112 112),Z1083,Z1083⟩,⟨Z2112,(R Z5450 u112 112),Z2112,Z2112⟩,⟨Z2994,(R (R Z6678 u44 44) u108 108),Z2994,Z2994⟩⟩,⟨⟨(R u15 Z530 15),(R Z4092 u103 103),Z7608,(R u15 Z530 15)⟩,⟨(R u92 (R u90 Z1330 90) 92),Z5072,(R u92 (R u90 Z1330 90) 92),(R u92 (R u90 Z1330 90) 92)⟩,⟨Z2326,(R Z5716 u100 100),Z2326,Z2326⟩,⟨Z3184,(R (R Z6813 u44 44) u108 108),Z3184,Z3184⟩⟩,⟨⟨Z716,(R (R Z4276 u86 86) u100 100),(R (R Z7844 u44 44) u108 108),Z716⟩,⟨Z1510,Z5210,Z1510,Z1510⟩,⟨(R u113 Z2536 113),(R (R Z6010 u44 44) u108 108),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3323,Z6983,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3598,(R (R (R Z7210 u44 44) u88 88) u108 108),(R u1 Z92 1)⟩,⟨Z966,Z4548,Z966,Z966⟩,⟨(R (R Z1840 u40 40) u44 44),(R (R Z5363 u86 86) u100 100),(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨Z2770,(R (R (R Z6384 u44 44) u88 88) u108 108),Z2770,Z2770⟩⟩,⟨⟨(R u79 (R u72 Z334 72) 79),Z3813,Z7442,(R u79 (R u72 Z334 72) 79)⟩,⟨Z1102,(R (R Z4944 u86 86) u103 103),Z1102,Z1102⟩,⟨Z2145,(R (R Z5469 u100 100) u112 112),Z2145,Z2145⟩,⟨(R u63 Z3024 63),(R (R Z6726 u44 44) u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4142,Z7708,(R (R Z588 u28 28) u44 44)⟩,⟨(R u92 Z1377 92),Z5091,(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨Z2357,Z5746,Z2357,Z2357⟩,⟨Z3219,(R (R Z6869 u44 44) u108 108),Z3219,Z3219⟩⟩,⟨⟨(R u79 Z744 79),(R Z4306 u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u90 Z1545 90),Z5251,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2568 113),Z6070,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3412,Z7015,Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z155,Z3642,Z7256,Z155⟩,⟨Z1000,(R (R Z4608 u102 102) u112 112),Z1000,Z1000⟩,⟨Z1929,(R (R Z5381 u86 86) u100 100),Z1929,Z1929⟩,⟨(R u127 Z2850 127),Z6522,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z423 1),Z3864,(R Z7514 u88 88),(R u1 Z423 1)⟩,⟨Z1184,(R Z4962 u112 112),Z1184,Z1184⟩,⟨Z2180,(R Z5504 u112 112),Z2180,Z2180⟩,⟨Z3073,Z6748,Z3073,Z3073⟩⟩,⟨⟨(R u79 Z646 79),(R Z4191 u86 86),(R (R Z7754 u44 44) u108 108),(R u79 Z646 79)⟩,⟨(R u92 (R u90 Z1435 90) 92),(R Z5144 u112 112),(R u92 (R u90 Z1435 90) 92),(R u92 (R u90 Z1435 90) 92)⟩,⟨(R (R Z2395 u102 102) u112 112),(R Z5797 u102 102),(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨(R u127 Z3249 127),Z6899,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4340 u103 103),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1629 u28 28),(R Z5272 u100 100),(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R u49 Z2608 49),Z6132,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3460,(R (R Z7077 u44 44) u108 108),Z3460,Z3460⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3488,(R Z7087 u88 88),(R u1 Z5 1)⟩,⟨(R u79 (R u72 Z786 72) 79),(R Z4354 u112 112),(R u79 (R u72 Z786 72) 79),(R u79 (R u72 Z786 72) 79)⟩,⟨Z1659,(R Z5280 u102 102),Z1659,Z1659⟩,⟨(R u113 Z2623 113),Z6162,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u72 Z172 72),Z3668,Z7268,(R u72 Z172 72)⟩,⟨(R u92 Z1011 92),(R Z4628 u103 103),(R u92 Z1011 92),(R u92 Z1011 92)⟩,⟨Z1934,(R (R (R Z5386 u86 86) u102 102) u112 112),Z1934,Z1934⟩,⟨(R u120 (R u104 Z2902 104) 120),(R (R Z6550 u44 44) u108 108),(R u120 (R u104 Z2902 104) 120),(R u120 (R u104 Z2902 104) 120)⟩⟩,⟨⟨(R u65 Z440 65),Z3874,(R Z7523 u88 88),(R u65 Z440 65)⟩,⟨Z1235,(R Z5002 u100 100),Z1235,Z1235⟩,⟨(R Z2185 u108 108),(R Z5598 u100 100),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R (R Z3097 u28 28) u44 44),Z6756,(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩⟩,⟨⟨(R u79 Z658 79),Z4206,Z7764,(R u79 Z658 79)⟩,⟨(R u92 Z1445 92),(R (R Z5153 u100 100) u112 112),(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨Z2401,(R Z5806 u102 102),Z2401,Z2401⟩,⟨(R u127 Z3254 127),Z6907,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3528,Z7150,(R u65 Z30 65)⟩,⟨Z887,Z4472,Z887,Z887⟩,⟨Z1737,(R (R Z5318 u86 86) u102 102),Z1737,Z1737⟩,⟨(R u120 Z2678 120),Z6256,(R u120 Z2678 120),(R u120 Z2678 120)⟩⟩,⟨⟨(R u65 Z226 65),Z3719,(R Z7317 u88 88),(R u65 Z226 65)⟩,⟨(R Z1070 u86 86),Z4706,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2086,(R Z5411 u86 86),Z2086,Z2086⟩,⟨(R u113 Z2956 113),Z6622,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u90 Z497 90),Z4056,(R (R (R Z7558 u44 44) u88 88) u108 108),(R u90 Z497 90)⟩,⟨(R u90 Z1319 90),(R Z5052 u112 112),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R Z2238 u108 108),Z5662,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3152 127),Z6789,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z695,(R Z4262 u86 86),(R (R Z7809 u44 44) u108 108),Z695⟩,⟨Z1494,(R Z5196 u86 86),Z1494,Z1494⟩,⟨(R u113 Z2525 113),Z5960,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3291 127),Z6944,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3572,Z7193,(R u65 Z64 65)⟩,⟨Z941,(R Z4518 u102 102),Z941,Z941⟩,⟨Z1785,(R Z5350 u86 86),Z1785,Z1785⟩,⟨(R u113 Z2732 113),Z6346,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R Z273 u8 8),Z3764,(R Z7401 u88 88),(R Z273 u8 8)⟩,⟨Z1088,Z4926,Z1088,Z1088⟩,⟨Z2121,(R Z5456 u103 103),Z2121,Z2121⟩,⟨(R u90 Z3004 90),(R (R Z6686 u44 44) u108 108),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4108 u112 112),(R (R Z7624 u44 44) u108 108),(R u79 Z544 79)⟩,⟨(R u90 Z1339 90),(R (R Z5078 u86 86) u100 100),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2345,(R Z5723 u102 102),Z2345,Z2345⟩,⟨Z3197,Z6837,Z3197,Z3197⟩⟩,⟨⟨Z721,(R Z4286 u86 86),Z7851,Z721⟩,⟨(R Z1522 u26 26),Z5215,(R Z1522 u26 26),(R Z1522 u26 26)⟩,⟨Z2541,Z6026,Z2541,Z2541⟩,⟨Z3328,Z6993,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3615,Z7218,(R u65 Z116 65)⟩,⟨Z973,(R (R Z4560 u100 100) u103 103),Z973,Z973⟩,⟨Z1874,(R Z5368 u86 86),Z1874,Z1874⟩,⟨(R u120 Z2781 120),Z6412,(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨(R u104 (R u72 Z386 72) 104),Z3843,(R (R Z7479 u44 44) u108 108),(R u104 (R u72 Z386 72) 104)⟩,⟨Z1142,(R Z4950 u86 86),Z1142,Z1142⟩,⟨Z2156,(R Z5479 u102 102),Z2156,Z2156⟩,⟨(R u127 Z3045 127),(R Z6734 u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u92 Z605 92),(R Z4156 u102 102),(R (R Z7724 u44 44) u108 108),(R u92 Z605 92)⟩,⟨(R u92 (R u90 Z1423 90) 92),Z5126,(R u92 (R u90 Z1423 90) 92),(R u92 (R u90 Z1423 90) 92)⟩,⟨Z2362,(R (R Z5754 u100 100) u102 102),Z2362,Z2362⟩,⟨Z3224,(R (R Z6877 u44 44) u108 108),Z3224,Z3224⟩⟩,⟨⟨(R u79 Z749 79),Z4318,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5259 u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2573 113),(R (R Z6084 u44 44) u108 108),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3432,(R (R Z7030 u44 44) u108 108),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3495,(R Z7094 u88 88),(R u1 Z18 1)⟩,⟨(R u79 (R u72 Z792 72) 79),Z4366,(R u79 (R u72 Z792 72) 79),(R u79 (R u72 Z792 72) 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5288 u103 103) u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2634 113),(R Z6180 u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u72 Z184 72),Z3680,(R (R Z7284 u44 44) u108 108),(R u72 Z184 72)⟩,⟨Z1023,(R Z4646 u103 103),Z1023,Z1023⟩,⟨Z1944,(R (R (R Z5393 u86 86) u103 103) u112 112),Z1944,Z1944⟩,⟨(R u49 Z2920 49),Z6564,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3879,(R Z7529 u88 88),(R u65 Z449 65)⟩,⟨(R Z1259 u26 26),Z5006,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2189,(R (R Z5608 u100 100) u102 102),Z2189,Z2189⟩,⟨(R u92 Z3112 92),Z6762,(R u92 Z3112 92),(R u92 Z3112 92)⟩⟩,⟨⟨Z671,(R Z4216 u100 100),(R (R Z7771 u44 44) u108 108),Z671⟩,⟨Z1454,(R Z5159 u102 102),Z1454,Z1454⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z5812 u102 102) u112 112),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3258 127),Z6914,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3539,(R (R Z7164 u44 44) u108 108),(R u1 Z36 1)⟩,⟨(R u90 Z905 90),(R Z4480 u102 102),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z5323 u86 86) u112 112),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u120 Z2691 120),(R Z6296 u88 88),(R u120 Z2691 120),(R u120 Z2691 120)⟩⟩,⟨⟨(R u65 Z237 65),Z3735,(R (R Z7327 u44 44) u108 108),(R u65 Z237 65)⟩,⟨Z1075,Z4730,Z1075,Z1075⟩,⟨Z2093,Z5432,Z2093,Z2093⟩,⟨Z2966,(R (R Z6656 u44 44) u108 108),Z2966,Z2966⟩⟩,⟨⟨(R u90 Z504 90),Z4064,(R Z7563 u88 88),(R u90 Z504 90)⟩,⟨(R u90 Z1323 90),Z5061,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2300,(R (R Z5676 u102 102) u112 112),Z2300,Z2300⟩,⟨(R u127 Z3163 127),(R Z6795 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z704,(R Z4268 u86 86),Z7814,Z704⟩,⟨Z1499,(R (R Z5200 u86 86) u103 103),Z1499,Z1499⟩,⟨(R u113 Z2529 113),Z5978,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 (R u120 Z3299 120) 127),(R Z6949 u88 88),(R u127 (R u120 Z3299 120) 127),(R u127 (R u120 Z3299 120) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3578,Z7200,(R u65 Z68 65)⟩,⟨Z952,Z4528,Z952,Z952⟩,⟨(R (R Z1813 u100 100) u103 103),(R (R Z5354 u86 86) u102 102),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u113 Z2743 113),(R Z6360 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z300,Z3773,(R Z7408 u88 88),Z300⟩,⟨Z1092,Z4936,Z1092,Z1092⟩,⟨Z2134,(R Z5460 u112 112),Z2134,Z2134⟩,⟨(R u90 Z3009 90),Z6710,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u79 Z555 79),Z4122,(R (R Z7692 u44 44) u108 108),(R u79 Z555 79)⟩,⟨(R Z1362 u28 28),(R Z5082 u86 86),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2350,(R Z5731 u103 103),Z2350,Z2350⟩,⟨Z3203,Z6845,Z3203,Z3203⟩⟩,⟨⟨(R u15 Z727 15),(R Z4294 u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1530,Z5221,Z1530,Z1530⟩,⟨(R u49 Z2545 49),Z6042,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3352,Z7000,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3620,Z7246,(R u65 Z127 65)⟩,⟨Z980,(R (R Z4576 u100 100) u112 112),Z980,Z980⟩,⟨Z1894,(R (R (R Z5373 u86 86) u100 100) u102 102),Z1894,Z1894⟩,⟨(R u63 Z2821 63),Z6494,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u104 (R u72 Z397 72) 104),Z3854,Z7486,(R u104 (R u72 Z397 72) 104)⟩,⟨Z1167,Z4955,Z1167,Z1167⟩,⟨Z2167,Z5492,Z2167,Z2167⟩,⟨(R u127 Z3056 127),Z6739,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z620 15),Z4172,Z7730,(R u15 Z620 15)⟩,⟨(R u92 Z1428 92),Z5136,(R u92 Z1428 92),(R u92 Z1428 92)⟩,⟨Z2366,(R (R Z5760 u100 100) u102 102),Z2366,Z2366⟩,⟨Z3229,Z6886,Z3229,Z3229⟩⟩,⟨⟨(R u79 Z753 79),Z4326,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5263,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2577 113),Z6096,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3439,Z7038,Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3501,Z7124,(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4440 u103 103),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5306,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2647,Z6196,Z2647,Z2647⟩⟩,⟨⟨(R u1 Z201 1),Z3686,Z7290,(R u1 Z201 1)⟩,⟨Z1037,(R Z4660 u112 112),Z1037,Z1037⟩,⟨(R Z1950 u40 40),(R (R Z5399 u86 86) u112 112),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u49 Z2932 49),(R (R Z6582 u44 44) u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z459,Z3883,(R Z7540 u88 88),Z459⟩,⟨(R u90 Z1268 90),Z5011,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R Z2214 u44 44),(R (R Z5621 u102 102) u112 112),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3126 63),(R (R Z6774 u44 44) u108 108),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z685,Z4232,(R (R Z7788 u44 44) u108 108),Z685⟩,⟨Z1470,Z5173,Z1470,Z1470⟩,⟨(R (R Z2476 u40 40) u44 44),(R Z5899 u88 88),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u127 Z3263 127),(R Z6932 u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3545,(R Z7174 u88 88),(R u1 Z40 1)⟩,⟨Z925,Z4494,Z925,Z925⟩,⟨Z1770,(R Z5341 u86 86),Z1770,Z1770⟩,⟨(R u49 Z2707 49),Z6310,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z247,Z3741,Z7352,Z247⟩,⟨Z1080,Z4906,Z1080,Z1080⟩,⟨Z2108,Z5443,Z2108,Z2108⟩,⟨(R Z2989 u26 26),Z6672,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u15 Z517 15),Z4080,(R (R Z7592 u44 44) u108 108),(R u15 Z517 15)⟩,⟨(R u92 (R u90 Z1327 90) 92),Z5067,(R u92 (R u90 Z1327 90) 92),(R u92 (R u90 Z1327 90) 92)⟩,⟨Z2318,(R Z5711 u100 100),Z2318,Z2318⟩,⟨Z3175,(R Z6804 u88 88),Z3175,Z3175⟩⟩,⟨⟨Z710,(R Z4272 u86 86),(R (R Z7836 u44 44) u108 108),Z710⟩,⟨Z1504,(R (R Z5204 u86 86) u112 112),Z1504,Z1504⟩,⟨(R u113 Z2533 113),Z5994,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3320,(R Z6956 u88 88),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z87,Z3593,(R Z7205 u88 88),Z87⟩,⟨Z963,(R Z4538 u112 112),Z963,Z963⟩,⟨Z1822,(R (R Z5359 u86 86) u112 112),Z1822,Z1822⟩,⟨Z2753,(R Z6378 u88 88),Z2753,Z2753⟩⟩,⟨⟨(R u15 Z320 15),Z3799,Z7435,(R u15 Z320 15)⟩,⟨Z1096,(R Z4941 u86 86),Z1096,Z1096⟩,⟨Z2142,(R (R Z5465 u100 100) u103 103),Z2142,Z2142⟩,⟨Z3018,Z6720,Z3018,Z3018⟩⟩,⟨⟨Z565,Z4130,(R (R Z7700 u44 44) u108 108),Z565⟩,⟨(R u92 Z1369 92),(R Z5087 u86 86),(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨Z2354,Z5741,Z2354,Z2354⟩,⟨Z3213,Z6854,Z3213,Z3213⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4299 u86 86) u112 112),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u90 Z1538 90),Z5246,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u49 Z2549 49),Z6062,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3376,(R (R Z7011 u44 44) u108 108),Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z139,Z3637,Z7253,Z139⟩,⟨Z989,(R Z4596 u102 102),Z989,Z989⟩,⟨(R (R Z1919 u102 102) u103 103),(R (R Z5377 u86 86) u100 100),(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨(R u127 (R u120 Z2837 120) 127),(R (R Z6514 u44 44) u108 108),(R u127 (R u120 Z2837 120) 127),(R u127 (R u120 Z2837 120) 127)⟩⟩,⟨⟨(R u1 Z411 1),Z3861,(R Z7499 u88 88),(R u1 Z411 1)⟩,⟨(R Z1179 u88 88),Z4959,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2171,(R Z5499 u112 112),Z2171,Z2171⟩,⟨(R u127 Z3063 127),Z6744,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4188,Z7744,(R u15 Z634 15)⟩,⟨(R u92 (R u90 Z1432 90) 92),Z5141,(R u92 (R u90 Z1432 90) 92),(R u92 (R u90 Z1432 90) 92)⟩,⟨Z2381,(R (R Z5779 u100 100) u112 112),Z2381,Z2381⟩,⟨(R u63 Z3238 63),Z6892,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z758,(R Z4334 u102 102),Z758,Z758⟩,⟨Z1621,(R (R Z5268 u100 100) u102 102),Z1621,Z1621⟩,⟨(R u49 Z2597 49),(R Z6114 u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3454,Z7051,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3521,(R (R Z7140 u44 44) u108 108),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4456 u112 112),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1730,(R Z5314 u86 86),Z1730,Z1730⟩,⟨Z2662,(R (R Z6216 u44 44) u108 108),Z2662,Z2662⟩⟩,⟨⟨(R u1 Z212 1),Z3706,Z7305,(R u1 Z212 1)⟩,⟨Z1048,(R Z4680 u112 112),Z1048,Z1048⟩,⟨(R Z2001 u40 40),(R Z5406 u86 86),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2947 113),Z6608,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z480 u26 26),Z3898,(R Z7544 u88 88),(R Z480 u26 26)⟩,⟨(R u92 (R u90 Z1315 90) 92),(R Z5020 u100 100),(R u92 (R u90 Z1315 90) 92),(R u92 (R u90 Z1315 90) 92)⟩,⟨Z2231,Z5656,Z2231,Z2231⟩,⟨(R u63 Z3138 63),Z6782,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z690,Z4250,Z7804,Z690⟩,⟨Z1482,(R Z5179 u112 112),Z1482,Z1482⟩,⟨(R u49 Z2511 49),Z5954,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3268 63),Z6938,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3557,Z7185,(R u1 Z44 1)⟩,⟨Z935,Z4508,Z935,Z935⟩,⟨Z1774,(R Z5345 u86 86),Z1774,Z1774⟩,⟨(R u49 Z2718 49),(R (R Z6330 u44 44) u108 108),(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R Z268 u8 8),Z3760,(R (R Z7365 u44 44) u108 108),(R Z268 u8 8)⟩,⟨Z1084,Z4920,Z1084,Z1084⟩,⟨Z2113,Z5452,Z2113,Z2113⟩,⟨Z2997,(R (R Z6680 u44 44) u108 108),Z2997,Z2997⟩⟩,⟨⟨(R u15 Z531 15),Z4096,Z7611,(R u15 Z531 15)⟩,⟨(R u90 Z1331 90),(R Z5073 u86 86),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2328,(R (R Z5717 u102 102) u103 103),Z2328,Z2328⟩,⟨Z3188,Z6815,Z3188,Z3188⟩⟩,⟨⟨Z717,(R (R Z4278 u86 86) u102 102),(R (R Z7845 u44 44) u108 108),Z717⟩,⟨Z1514,Z5211,Z1514,Z1514⟩,⟨(R u113 Z2537 113),(R (R Z6012 u44 44) u108 108),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3324,Z6984,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3602,(R Z7211 u88 88),(R u1 Z100 1)⟩,⟨Z967,Z4550,Z967,Z967⟩,⟨(R (R Z1843 u40 40) u44 44),(R (R Z5364 u86 86) u102 102),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨Z2773,(R Z6394 u88 88),Z2773,Z2773⟩⟩,⟨⟨(R u79 Z340 79),Z3817,(R (R Z7448 u44 44) u108 108),(R u79 Z340 79)⟩,⟨Z1129,(R Z4945 u86 86),Z1129,Z1129⟩,⟨Z2146,(R Z5472 u100 100),Z2146,Z2146⟩,⟨(R u63 Z3025 63),Z6727,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4144,Z7710,(R (R Z589 u28 28) u44 44)⟩,⟨Z1387,(R Z5098 u112 112),Z1387,Z1387⟩,⟨Z2358,(R Z5748 u112 112),Z2358,Z2358⟩,⟨Z3220,Z6873,Z3220,Z3220⟩⟩,⟨⟨(R u79 Z745 79),(R Z4307 u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1550 u86 86),Z5253,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2569 113),Z6072,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3417,(R (R Z7022 u44 44) u108 108),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z156,Z3654,(R (R Z7260 u44 44) u108 108),Z156⟩,⟨(R u92 Z1004 92),(R Z4616 u102 102),(R u92 Z1004 92),(R u92 Z1004 92)⟩,⟨Z1930,(R (R (R Z5382 u86 86) u102 102) u103 103),Z1930,Z1930⟩,⟨(R u120 (R u104 Z2888 104) 120),Z6534,(R u120 (R u104 Z2888 104) 120),(R u120 (R u104 Z2888 104) 120)⟩⟩,⟨⟨(R u1 Z424 1),Z3866,(R (R (R Z7517 u44 44) u88 88) u108 108),(R u1 Z424 1)⟩,⟨Z1187,Z4964,Z1187,Z1187⟩,⟨Z2181,(R Z5505 u112 112),Z2181,Z2181⟩,⟨Z3082,Z6749,Z3082,Z3082⟩⟩,⟨⟨(R u79 Z647 79),(R Z4192 u86 86),(R (R Z7759 u44 44) u108 108),(R u79 Z647 79)⟩,⟨(R u92 (R u90 Z1436 90) 92),Z5146,(R u92 (R u90 Z1436 90) 92),(R u92 (R u90 Z1436 90) 92)⟩,⟨(R (R Z2396 u102 102) u112 112),(R (R Z5798 u102 102) u112 112),(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨(R u127 Z3250 127),Z6900,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z764 15),Z4344,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1630,(R (R Z5273 u100 100) u112 112),Z1630,Z1630⟩,⟨(R u49 Z2609 49),Z6134,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3462,Z7078,Z3462,Z3462⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3489,(R (R (R Z7090 u44 44) u88 88) u108 108),(R u1 Z6 1)⟩,⟨(R u79 Z787 79),(R Z4356 u112 112),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5281 u102 102) u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2624 113),Z6166,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u72 Z173 72),Z3670,Z7270,(R u72 Z173 72)⟩,⟨Z1012,(R Z4632 u103 103),Z1012,Z1012⟩,⟨Z1941,(R (R Z5388 u86 86) u102 102),Z1941,Z1941⟩,⟨(R u120 (R Z2907 u88 88) 120),(R (R Z6552 u44 44) u108 108),(R u120 (R Z2907 u88 88) 120),(R u120 (R Z2907 u88 88) 120)⟩⟩,⟨⟨(R u65 Z441 65),Z3875,(R (R (R Z7526 u44 44) u88 88) u108 108),(R u65 Z441 65)⟩,⟨Z1247,(R Z5003 u102 102),Z1247,Z1247⟩,⟨(R Z2186 u108 108),Z5601,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3099,(R (R Z6759 u44 44) u108 108),Z3099,Z3099⟩⟩,⟨⟨(R u79 Z659 79),Z4208,Z7765,(R u79 Z659 79)⟩,⟨Z1447,(R Z5156 u100 100),Z1447,Z1447⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z5807 u102 102) u112 112),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3255 127),Z6908,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3530,Z7151,(R u65 Z32 65)⟩,⟨(R Z888 u26 26),(R Z4474 u100 100),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1758,(R Z5320 u86 86),Z1758,Z1758⟩,⟨(R u120 Z2680 120),(R (R Z6274 u44 44) u108 108),(R u120 Z2680 120),(R u120 Z2680 120)⟩⟩,⟨⟨(R u65 Z227 65),Z3721,(R Z7318 u88 88),(R u65 Z227 65)⟩,⟨(R Z1071 u86 86),Z4708,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2087,(R (R Z5413 u86 86) u112 112),Z2087,Z2087⟩,⟨(R u113 Z2958 113),Z6624,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z498,(R Z4058 u86 86),(R (R (R Z7559 u44 44) u88 88) u108 108),Z498⟩,⟨(R u90 Z1320 90),(R Z5057 u86 86),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R Z2240 u108 108),(R (R Z5663 u100 100) u102 102),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3153 127),Z6790,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z696,(R Z4263 u86 86),(R (R Z7810 u44 44) u108 108),Z696⟩,⟨Z1495,(R Z5197 u86 86),Z1495,Z1495⟩,⟨(R u113 Z2526 113),Z5962,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 (R u120 Z3292 120) 127),Z6945,(R u127 (R u120 Z3292 120) 127),(R u127 (R u120 Z3292 120) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3574,(R (R Z7197 u44 44) u108 108),(R u65 Z65 65)⟩,⟨Z948,(R Z4520 u102 102),Z948,Z948⟩,⟨Z1791,(R Z5351 u86 86),Z1791,Z1791⟩,⟨(R u113 Z2733 113),Z6348,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u72 Z275 72),Z3765,(R Z7402 u88 88),(R u72 Z275 72)⟩,⟨Z1089,(R Z4927 u100 100),Z1089,Z1089⟩,⟨Z2130,Z5457,Z2130,Z2130⟩,⟨Z3005,(R (R Z6688 u44 44) u108 108),Z3005,Z3005⟩⟩,⟨⟨(R u79 Z545 79),Z4116,(R (R Z7625 u44 44) u108 108),(R u79 Z545 79)⟩,⟨Z1341,(R (R Z5079 u86 86) u102 102),Z1341,Z1341⟩,⟨Z2347,(R Z5724 u102 102),Z2347,Z2347⟩,⟨Z3198,Z6840,Z3198,Z3198⟩⟩,⟨⟨Z722,(R Z4288 u86 86),Z7852,Z722⟩,⟨(R Z1525 u26 26),Z5216,(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u49 Z2542 49),Z6028,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3342,(R (R Z6996 u44 44) u108 108),Z3342,Z3342⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3616,Z7219,(R u65 Z117 65)⟩,⟨Z974,(R Z4564 u100 100),Z974,Z974⟩,⟨Z1875,(R (R Z5369 u86 86) u112 112),Z1875,Z1875⟩,⟨(R u120 Z2790 120),(R (R Z6430 u44 44) u108 108),(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨(R u72 Z390 72),Z3847,(R (R Z7480 u44 44) u108 108),(R u72 Z390 72)⟩,⟨Z1145,(R Z4951 u86 86),Z1145,Z1145⟩,⟨(R Z2158 u44 44),(R (R Z5484 u103 103) u112 112),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u127 Z3049 127),Z6735,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z613 u108 108),(R Z4160 u103 103),(R (R Z7725 u44 44) u108 108),(R Z613 u108 108)⟩,⟨(R u92 (R u90 Z1424 90) 92),Z5127,(R u92 (R u90 Z1424 90) 92),(R u92 (R u90 Z1424 90) 92)⟩,⟨Z2363,(R (R Z5756 u100 100) u102 102),Z2363,Z2363⟩,⟨Z3225,Z6879,Z3225,Z3225⟩⟩,⟨⟨(R u79 Z750 79),Z4320,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5260 u103 103),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2574 113),Z6086,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3433,Z7032,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3496,(R (R Z7102 u44 44) u108 108),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4368,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5290 u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2635 113),Z6184,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R Z191 u100 100),Z3682,(R (R Z7285 u44 44) u108 108),(R Z191 u100 100)⟩,⟨Z1025,(R Z4648 u103 103),Z1025,Z1025⟩,⟨(R Z1945 u40 40),(R (R Z5395 u86 86) u103 103),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u49 Z2921 49),Z6566,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z450 65),Z3880,(R Z7530 u88 88),(R u65 Z450 65)⟩,⟨(R Z1260 u26 26),Z5007,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R Z2210 u44 44),(R Z5610 u100 100),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u92 Z3115 92),Z6764,(R u92 Z3115 92),(R u92 Z3115 92)⟩⟩,⟨⟨Z676,(R Z4220 u102 102),Z7774,Z676⟩,⟨Z1456,(R Z5160 u102 102),Z1456,Z1456⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z5813 u102 102) u112 112),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3259 127),Z6915,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3540,(R (R Z7165 u44 44) u108 108),(R u1 Z37 1)⟩,⟨(R Z913 u86 86),(R Z4484 u103 103),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R Z1762 u100 100),(R Z5325 u86 86),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2697 u100 100),Z6298,(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R u65 Z238 65),Z3737,Z7343,(R u65 Z238 65)⟩,⟨Z1077,Z4732,Z1077,Z1077⟩,⟨Z2095,Z5436,Z2095,Z2095⟩,⟨Z2976,Z6660,Z2976,Z2976⟩⟩,⟨⟨Z507,Z4072,(R Z7564 u88 88),Z507⟩,⟨(R u90 Z1324 90),Z5062,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2304,(R Z5679 u102 102),Z2304,Z2304⟩,⟨(R u127 Z3164 127),(R Z6796 u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z705,(R Z4269 u86 86),Z7817,Z705⟩,⟨Z1500,(R Z5201 u86 86),Z1500,Z1500⟩,⟨(R u113 Z2530 113),Z5986,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3317,(R Z6951 u88 88),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3579,Z7201,(R u65 Z69 65)⟩,⟨Z953,Z4531,Z953,Z953⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R Z5355 u86 86) u103 103),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u113 Z2744 113),(R Z6362 u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3774,(R Z7409 u88 88),(R u15 Z315 15)⟩,⟨Z1093,(R Z4937 u86 86),Z1093,Z1093⟩,⟨Z2135,Z5462,Z2135,Z2135⟩,⟨(R u90 Z3010 90),Z6713,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u79 Z556 79),Z4124,Z7693,(R u79 Z556 79)⟩,⟨(R Z1363 u28 28),(R Z5083 u86 86),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2351,(R Z5734 u112 112),Z2351,Z2351⟩,⟨Z3208,Z6847,Z3208,Z3208⟩⟩,⟨⟨(R u15 Z728 15),(R Z4296 u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u90 Z1532 90),Z5236,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2546 49),(R Z6046 u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3357,(R (R Z7004 u44 44) u108 108),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3632,Z7248,(R u65 Z128 65)⟩,⟨Z982,(R Z4584 u100 100),Z982,Z982⟩,⟨Z1896,(R (R (R Z5374 u86 86) u100 100) u103 103),Z1896,Z1896⟩,⟨(R u63 Z2824 63),Z6496,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R (R u72 Z400 72) u88 88),Z3858,(R Z7490 u88 88),(R (R u72 Z400 72) u88 88)⟩,⟨Z1168,(R Z4956 u100 100),Z1168,Z1168⟩,⟨Z2168,Z5493,Z2168,Z2168⟩,⟨(R u127 Z3057 127),Z6740,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4176 u112 112),(R (R Z7736 u44 44) u108 108),(R u15 Z621 15)⟩,⟨(R u92 Z1429 92),(R Z5138 u100 100),(R u92 Z1429 92),(R u92 Z1429 92)⟩,⟨Z2367,(R (R Z5770 u100 100) u112 112),Z2367,Z2367⟩,⟨(R u63 Z3232 63),(R Z6887 u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z754 79),Z4328,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5264 u112 112),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2593,Z6098,Z2593,Z2593⟩,⟨Z3445,(R Z7039 u88 88),Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3505,Z7129,(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4444,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1712,(R Z5308 u112 112),Z1712,Z1712⟩,⟨Z2655,Z6204,Z2655,Z2655⟩⟩,⟨⟨(R u1 Z206 1),Z3697,(R Z7293 u88 88),(R u1 Z206 1)⟩,⟨Z1044,Z4668,Z1044,Z1044⟩,⟨Z1989,(R Z5401 u86 86),Z1989,Z1989⟩,⟨(R u113 Z2940 113),(R (R Z6584 u44 44) u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z463,Z3884,(R (R (R Z7541 u44 44) u88 88) u108 108),Z463⟩,⟨Z1273,(R (R Z5012 u100 100) u102 102),Z1273,Z1273⟩,⟨Z2215,(R Z5653 u100 100),Z2215,Z2215⟩,⟨(R u63 Z3127 63),Z6776,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z686,Z4236,(R (R Z7789 u44 44) u108 108),Z686⟩,⟨Z1471,(R Z5174 u112 112),Z1471,Z1471⟩,⟨(R Z2477 u44 44),(R (R Z5934 u44 44) u108 108),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3264,Z6935,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3547,Z7177,(R u1 Z41 1)⟩,⟨Z926,Z4496,Z926,Z926⟩,⟨Z1771,(R (R Z5342 u86 86) u100 100),Z1771,Z1771⟩,⟨(R u49 Z2712 49),Z6312,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨Z255,Z3756,Z7354,Z255⟩,⟨Z1081,Z4910,Z1081,Z1081⟩,⟨Z2109,(R Z5444 u100 100),Z2109,Z2109⟩,⟨(R Z2990 u26 26),(R (R Z6674 u44 44) u108 108),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4086 u102 102),(R (R Z7600 u44 44) u108 108),(R u15 Z518 15)⟩,⟨(R u92 (R u90 Z1328 90) 92),(R Z5069 u112 112),(R u92 (R u90 Z1328 90) 92),(R u92 (R u90 Z1328 90) 92)⟩,⟨Z2319,(R (R Z5713 u100 100) u112 112),Z2319,Z2319⟩,⟨Z3177,(R Z6805 u88 88),Z3177,Z3177⟩⟩,⟨⟨Z714,(R (R Z4273 u86 86) u100 100),Z7839,Z714⟩,⟨Z1508,(R Z5206 u86 86),Z1508,Z1508⟩,⟨(R u113 Z2534 113),Z5998,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3321,(R Z6957 u88 88),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z88,Z3595,(R Z7206 u88 88),Z88⟩,⟨Z964,(R Z4540 u112 112),Z964,Z964⟩,⟨Z1828,(R Z5361 u86 86),Z1828,Z1828⟩,⟨Z2761,(R Z6380 u88 88),Z2761,Z2761⟩⟩,⟨⟨(R u79 (R u72 Z328 72) 79),Z3800,(R (R Z7439 u44 44) u108 108),(R u79 (R u72 Z328 72) 79)⟩,⟨Z1100,(R (R Z4942 u86 86) u100 100),Z1100,Z1100⟩,⟨Z2143,(R Z5466 u100 100),Z2143,Z2143⟩,⟨(R u63 Z3019 63),Z6722,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z567,Z4132,Z7706,Z567⟩,⟨(R u92 Z1375 92),Z5089,(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨Z2355,Z5742,Z2355,Z2355⟩,⟨Z3217,(R (R Z6858 u44 44) u108 108),Z3217,Z3217⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4300 u86 86) u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u90 Z1539 90),Z5247,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u49 Z2550 49),Z6064,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3378,Z7012,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z141,Z3639,Z7254,Z141⟩,⟨(R u92 Z998 92),(R Z4600 u102 102),(R u92 Z998 92),(R u92 Z998 92)⟩,⟨(R (R Z1920 u102 102) u103 103),(R (R (R Z5378 u86 86) u100 100) u112 112),(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R u127 (R u120 Z2841 120) 127),(R (R Z6516 u44 44) u108 108),(R u127 (R u120 Z2841 120) 127),(R u127 (R u120 Z2841 120) 127)⟩⟩,⟨⟨(R u1 Z414 1),Z3862,(R Z7512 u88 88),(R u1 Z414 1)⟩,⟨(R Z1180 u88 88),Z4960,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2172,Z5501,Z2172,Z2172⟩,⟨Z3068,Z6746,Z3068,Z3068⟩⟩,⟨⟨Z643,(R Z4189 u86 86),Z7746,Z643⟩,⟨(R u92 (R u90 Z1433 90) 92),Z5142,(R u92 (R u90 Z1433 90) 92),(R u92 (R u90 Z1433 90) 92)⟩,⟨Z2384,(R (R Z5785 u100 100) u112 112),Z2384,Z2384⟩,⟨(R u63 Z3247 63),Z6893,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z759 15),(R Z4336 u102 102),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1627 u28 28),(R (R Z5269 u100 100) u103 103),(R Z1627 u28 28),(R Z1627 u28 28)⟩,⟨(R u49 Z2598 49),Z6118,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3456,(R Z7054 u88 88),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3522,Z7146,(R u65 Z27 65)⟩,⟨Z864,Z4466,Z864,Z864⟩,⟨Z1734,(R Z5315 u86 86),Z1734,Z1734⟩,⟨Z2667,Z6220,Z2667,Z2667⟩⟩,⟨⟨(R u1 Z213 1),Z3710,(R Z7307 u88 88),(R u1 Z213 1)⟩,⟨Z1063,Z4692,Z1063,Z1063⟩,⟨(R Z2002 u40 40),(R Z5407 u86 86),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2952 113),(R (R Z6610 u44 44) u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z483 u26 26),Z3922,(R Z7545 u88 88),(R Z483 u26 26)⟩,⟨(R u92 (R u90 Z1316 90) 92),(R Z5024 u102 102),(R u92 (R u90 Z1316 90) 92),(R u92 (R u90 Z1316 90) 92)⟩,⟨Z2235,Z5657,Z2235,Z2235⟩,⟨(R u63 Z3140 63),Z6783,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z691,Z4252,Z7806,Z691⟩,⟨Z1490,(R Z5183 u112 112),Z1490,Z1490⟩,⟨(R u49 Z2514 49),Z5957,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3270 63),(R (R Z6941 u44 44) u108 108),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3559,(R Z7188 u88 88),(R u1 Z45 1)⟩,⟨Z936,Z4510,Z936,Z936⟩,⟨Z1775,(R Z5346 u86 86),Z1775,Z1775⟩,⟨(R u49 Z2719 49),(R (R Z6332 u44 44) u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R Z270 u8 8),Z3761,(R (R Z7388 u44 44) u108 108),(R Z270 u8 8)⟩,⟨Z1085,(R Z4921 u86 86),Z1085,Z1085⟩,⟨Z2115,Z5453,Z2115,Z2115⟩,⟨(R u90 Z2998 90),(R (R Z6682 u44 44) u108 108),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z536,Z4098,(R (R Z7618 u44 44) u108 108),Z536⟩,⟨(R u90 Z1332 90),(R Z5075 u86 86),(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨Z2342,(R Z5718 u102 102),Z2342,Z2342⟩,⟨Z3194,Z6831,Z3194,Z3194⟩⟩,⟨⟨Z718,(R (R Z4280 u86 86) u102 102),(R (R Z7846 u44 44) u108 108),Z718⟩,⟨Z1515,(R Z5212 u100 100),Z1515,Z1515⟩,⟨(R u113 Z2538 113),Z6014,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3325,(R (R Z6987 u44 44) u108 108),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3603,(R Z7212 u88 88),(R u1 Z104 1)⟩,⟨Z969,Z4552,Z969,Z969⟩,⟨(R (R Z1844 u40 40) u44 44),(R (R Z5365 u86 86) u103 103),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R Z2775 u56 56),(R Z6396 u88 88),(R Z2775 u56 56),(R Z2775 u56 56)⟩⟩,⟨⟨(R u79 Z343 79),Z3823,Z7451,(R u79 Z343 79)⟩,⟨Z1130,(R Z4946 u86 86),Z1130,Z1130⟩,⟨Z2153,(R Z5474 u102 102),Z2153,Z2153⟩,⟨(R u63 Z3031 63),Z6729,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4146,Z7711,(R (R Z590 u28 28) u44 44)⟩,⟨Z1393,Z5100,Z1393,Z1393⟩,⟨Z2359,(R Z5749 u112 112),Z2359,Z2359⟩,⟨Z3221,(R (R Z6874 u44 44) u108 108),Z3221,Z3221⟩⟩,⟨⟨(R u79 Z746 79),(R Z4308 u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1553,(R Z5254 u112 112),Z1553,Z1553⟩,⟨(R u113 Z2570 113),Z6078,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3418,(R (R Z7027 u44 44) u108 108),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z161,Z3656,Z7262,Z161⟩,⟨(R u92 Z1005 92),(R Z4618 u102 102),(R u92 Z1005 92),(R u92 Z1005 92)⟩,⟨Z1931,(R (R Z5383 u86 86) u102 102),Z1931,Z1931⟩,⟨(R u120 (R u104 Z2891 104) 120),Z6536,(R u120 (R u104 Z2891 104) 120),(R u120 (R u104 Z2891 104) 120)⟩⟩,⟨⟨(R u1 Z426 1),Z3868,(R Z7519 u88 88),(R u1 Z426 1)⟩,⟨Z1193,Z4965,Z1193,Z1193⟩,⟨Z2182,Z5508,Z2182,Z2182⟩,⟨(R (R Z3094 u28 28) u44 44),(R Z6750 u88 88),(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩⟩,⟨⟨(R u79 Z648 79),Z4194,(R (R Z7760 u44 44) u108 108),(R u79 Z648 79)⟩,⟨(R u92 Z1437 92),Z5147,(R u92 Z1437 92),(R u92 Z1437 92)⟩,⟨(R (R Z2398 u102 102) u112 112),(R Z5801 u102 102),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u127 Z3251 127),Z6902,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z765 15),Z4348,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1631 u28 28),(R Z5275 u100 100),(R Z1631 u28 28),(R Z1631 u28 28)⟩,⟨(R u49 Z2610 49),Z6138,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3463,Z7080,Z3463,Z3463⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3491,(R Z7091 u88 88),(R u1 Z9 1)⟩,⟨(R u79 (R u72 Z789 72) 79),Z4362,(R u79 (R u72 Z789 72) 79),(R u79 (R u72 Z789 72) 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5284 u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2632 113),Z6168,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u72 Z178 72),Z3672,(R (R Z7278 u44 44) u108 108),(R u72 Z178 72)⟩,⟨(R u92 Z1016 92),(R (R Z4636 u103 103) u112 112),(R u92 Z1016 92),(R u92 Z1016 92)⟩,⟨Z1942,(R (R Z5389 u86 86) u102 102),Z1942,Z1942⟩,⟨Z2912,Z6556,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z446 65),Z3876,(R Z7527 u88 88),(R u65 Z446 65)⟩,⟨Z1248,(R Z5004 u103 103),Z1248,Z1248⟩,⟨Z2187,Z5603,Z2187,Z2187⟩,⟨(R u92 Z3106 92),Z6760,(R u92 Z3106 92),(R u92 Z3106 92)⟩⟩,⟨⟨(R u79 Z660 79),Z4210,Z7766,(R u79 Z660 79)⟩,⟨Z1452,(R (R Z5157 u102 102) u103 103),Z1452,Z1452⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5809 u102 102),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3256 127),(R (R Z6912 u44 44) u108 108),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3533,(R (R Z7158 u44 44) u108 108),(R u65 Z34 65)⟩,⟨(R Z889 u26 26),(R Z4476 u100 100),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5321 u86 86),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u120 Z2684 120),(R (R Z6276 u44 44) u108 108),(R u120 Z2684 120),(R u120 Z2684 120)⟩⟩,⟨⟨(R u65 Z232 65),Z3722,(R Z7319 u88 88),(R u65 Z232 65)⟩,⟨(R Z1072 u86 86),(R Z4716 u112 112),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2089,(R (R Z5414 u86 86) u112 112),Z2089,Z2089⟩,⟨Z2961,Z6628,Z2961,Z2961⟩⟩,⟨⟨(R u90 Z501 90),(R Z4060 u86 86),(R (R (R Z7560 u44 44) u88 88) u108 108),(R u90 Z501 90)⟩,⟨(R u90 Z1321 90),Z5058,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2241,(R Z5665 u100 100),Z2241,Z2241⟩,⟨(R u127 Z3154 127),Z6791,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z697,(R Z4264 u86 86),(R (R Z7811 u44 44) u108 108),Z697⟩,⟨Z1496,(R (R Z5198 u86 86) u100 100),Z1496,Z1496⟩,⟨(R u113 Z2527 113),Z5970,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3294 127),(R Z6946 u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3575,Z7198,(R u65 Z66 65)⟩,⟨Z949,(R Z4522 u103 103),Z949,Z949⟩,⟨Z1811,(R Z5352 u86 86),Z1811,Z1811⟩,⟨(R u113 Z2738 113),(R Z6358 u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u72 Z284 72),Z3769,(R (R (R Z7406 u44 44) u88 88) u108 108),(R u72 Z284 72)⟩,⟨Z1090,(R Z4933 u112 112),Z1090,Z1090⟩,⟨Z2131,Z5458,Z2131,Z2131⟩,⟨(R u90 Z3007 90),Z6696,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u79 Z550 79),Z4118,(R (R Z7626 u44 44) u108 108),(R u79 Z550 79)⟩,⟨Z1355,(R (R Z5080 u86 86) u103 103),Z1355,Z1355⟩,⟨Z2348,(R (R Z5728 u103 103) u112 112),Z2348,Z2348⟩,⟨Z3200,Z6842,Z3200,Z3200⟩⟩,⟨⟨Z723,(R Z4290 u86 86),Z723,Z723⟩,⟨(R u90 Z1527 90),(R Z5218 u112 112),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u49 Z2543 49),Z6030,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3345,Z6997,Z3345,Z3345⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3618,(R (R Z7222 u44 44) u108 108),(R u65 Z118 65)⟩,⟨Z976,(R Z4568 u100 100),Z976,Z976⟩,⟨Z1879,(R Z5371 u86 86),Z1879,Z1879⟩,⟨(R (R Z2804 u86 86) u102 102),(R (R Z6432 u44 44) u108 108),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u104 (R u72 Z392 72) 104),Z3848,(R (R Z7481 u44 44) u108 108),(R u104 (R u72 Z392 72) 104)⟩,⟨Z1154,Z4953,Z1154,Z1154⟩,⟨(R Z2159 u44 44),(R Z5486 u103 103),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u127 Z3050 127),Z6737,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z618,Z4164,(R (R Z7726 u44 44) u108 108),Z618⟩,⟨(R u92 Z1426 92),(R Z5128 u100 100),(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨Z2364,(R (R (R Z5757 u100 100) u102 102) u112 112),Z2364,Z2364⟩,⟨Z3226,Z6881,Z3226,Z3226⟩⟩,⟨⟨(R u79 Z751 79),Z4322,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5261,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2575 113),Z6090,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3434,Z7034,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3498,Z7120,(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4424,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5291 u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2636 113),Z6192,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z194,Z3683,(R (R Z7286 u44 44) u108 108),Z194⟩,⟨Z1031,Z4652,Z1031,Z1031⟩,⟨(R Z1946 u40 40),(R (R Z5396 u86 86) u103 103),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u49 Z2926 49),Z6568,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3881,(R (R (R Z7534 u44 44) u88 88) u108 108),(R u65 Z452 65)⟩,⟨(R u90 Z1262 90),(R Z5008 u112 112),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R Z2211 u44 44),(R (R Z5613 u100 100) u112 112),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R Z3118 u108 108),(R Z6765 u88 88),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z677,(R Z4224 u103 103),(R (R Z7782 u44 44) u108 108),Z677⟩,⟨Z1464,(R (R Z5161 u102 102) u112 112),Z1464,Z1464⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5816 u102 102),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3260 127),Z6916,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3542,(R (R Z7166 u44 44) u108 108),(R u1 Z38 1)⟩,⟨Z917,Z4486,Z917,Z917⟩,⟨(R Z1763 u102 102),(R Z5326 u86 86),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2700,Z6300,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z239 65),Z3738,(R (R Z7348 u44 44) u108 108),(R u65 Z239 65)⟩,⟨Z1078,Z4904,Z1078,Z1078⟩,⟨Z2096,(R Z5439 u112 112),Z2096,Z2096⟩,⟨Z2977,Z6668,Z2977,Z2977⟩⟩,⟨⟨Z512,Z4076,(R Z7565 u88 88),Z512⟩,⟨(R u92 (R u90 Z1325 90) 92),(R Z5063 u100 100),(R u92 (R u90 Z1325 90) 92),(R u92 (R u90 Z1325 90) 92)⟩,⟨Z2312,(R (R Z5708 u100 100) u102 102),Z2312,Z2312⟩,⟨(R u127 Z3165 127),(R (R (R Z6801 u44 44) u88 88) u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z706,(R Z4270 u86 86),(R (R Z7833 u44 44) u108 108),Z706⟩,⟨Z1502,(R Z5202 u86 86),Z1502,Z1502⟩,⟨(R u113 Z2531 113),Z5990,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3318,(R (R (R Z6954 u44 44) u88 88) u108 108),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3589,(R Z7202 u88 88),(R u65 Z70 65)⟩,⟨Z960,Z4534,Z960,Z960⟩,⟨(R Z1817 u103 103),(R Z5356 u86 86),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2745 113),(R Z6364 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u15 Z317 15),Z3793,Z7412,(R u15 Z317 15)⟩,⟨Z1094,(R Z4939 u86 86),Z1094,Z1094⟩,⟨Z2136,Z5463,Z2136,Z2136⟩,⟨(R u90 Z3011 90),Z6714,(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4126 u86 86),Z7695,(R u79 Z557 79)⟩,⟨(R Z1364 u28 28),(R (R Z5084 u86 86) u112 112),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2352,Z5736,Z2352,Z2352⟩,⟨Z3211,Z6848,Z3211,Z3211⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4297 u86 86) u112 112),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u90 Z1533 90),(R Z5243 u112 112),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2547 49),Z6050,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3372,Z7007,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3633,Z7249,(R u65 Z129 65)⟩,⟨Z983,(R Z4588 u100 100),Z983,Z983⟩,⟨Z1897,(R (R Z5375 u86 86) u100 100),Z1897,Z1897⟩,⟨(R u63 Z2826 63),Z6504,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z406,Z3859,(R (R (R Z7496 u44 44) u88 88) u108 108),Z406⟩,⟨(R Z1176 u88 88),(R Z4957 u102 102),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2169,Z5494,Z2169,Z2169⟩,⟨(R u127 Z3061 127),Z6742,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4184,Z7742,(R u15 Z622 15)⟩,⟨(R u92 Z1430 92),(R Z5139 u102 102),(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨Z2368,(R Z5772 u100 100),Z2368,Z2368⟩,⟨(R u63 Z3233 63),Z6888,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4330 u100 100),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1606,Z5266,Z1606,Z1606⟩,⟨Z2594,Z6100,Z2594,Z2594⟩,⟨Z3446,(R (R Z7048 u44 44) u108 108),Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3506,(R (R Z7132 u44 44) u108 108),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4448,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1723,(R Z5309 u112 112),Z1723,Z1723⟩,⟨Z2656,Z6212,Z2656,Z2656⟩⟩,⟨⟨(R u1 Z207 1),Z3703,Z7296,(R u1 Z207 1)⟩,⟨Z1045,Z4672,Z1045,Z1045⟩,⟨Z1990,(R Z5402 u86 86),Z1990,Z1990⟩,⟨(R u113 Z2943 113),Z6586,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z470,Z3885,(R Z7542 u88 88),Z470⟩,⟨Z1274,(R Z5014 u100 100),Z1274,Z1274⟩,⟨Z2229,(R Z5654 u102 102),Z2229,Z2229⟩,⟨(R u63 Z3128 63),(R Z6779 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z688,(R Z4240 u112 112),(R (R Z7790 u44 44) u108 108),Z688⟩,⟨Z1478,Z5177,Z1478,Z1478⟩,⟨(R (R Z2479 u40 40) u44 44),(R (R Z5935 u44 44) u108 108),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u63 Z3265 63),Z6936,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3550,Z7178,(R u1 Z42 1)⟩,⟨Z927,(R Z4498 u112 112),Z927,Z927⟩,⟨Z1772,(R (R Z5343 u86 86) u102 102),Z1772,Z1772⟩,⟨(R u49 Z2713 49),Z6320,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨Z256,Z3758,(R (R Z7357 u44 44) u108 108),Z256⟩,⟨Z1082,(R Z4912 u102 102),Z1082,Z1082⟩,⟨Z2110,Z5447,Z2110,Z2110⟩,⟨Z2992,(R (R Z6676 u44 44) u108 108),Z2992,Z2992⟩⟩,⟨⟨(R u15 Z519 15),(R Z4088 u102 102),(R (R Z7607 u44 44) u108 108),(R u15 Z519 15)⟩,⟨(R u92 (R u90 Z1329 90) 92),Z5071,(R u92 (R u90 Z1329 90) 92),(R u92 (R u90 Z1329 90) 92)⟩,⟨Z2321,(R Z5715 u100 100),Z2321,Z2321⟩,⟨Z3182,Z6810,Z3182,Z3182⟩⟩,⟨⟨Z715,(R (R Z4274 u86 86) u100 100),(R (R Z7843 u44 44) u108 108),Z715⟩,⟨Z1509,(R Z5207 u86 86),Z1509,Z1509⟩,⟨(R u113 Z2535 113),Z6008,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3322,Z6982,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3596,(R Z7207 u88 88),(R u1 Z91 1)⟩,⟨Z965,Z4546,Z965,Z965⟩,⟨Z1834,(R Z5362 u86 86),Z1834,Z1834⟩,⟨Z2762,(R (R (R Z6382 u44 44) u88 88) u108 108),Z2762,Z2762⟩⟩,⟨⟨(R u79 (R u72 Z331 72) 79),Z3810,Z7441,(R u79 (R u72 Z331 72) 79)⟩,⟨Z1101,(R (R Z4943 u86 86) u102 102),Z1101,Z1101⟩,⟨Z2144,(R Z5468 u100 100),Z2144,Z2144⟩,⟨(R u63 Z3023 63),Z6723,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R Z587 u44 44),Z4140,(R (R Z7707 u44 44) u108 108),(R Z587 u44 44)⟩,⟨(R u92 Z1376 92),Z5090,(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨Z2356,(R Z5743 u112 112),Z2356,Z2356⟩,⟨Z3218,Z6861,Z3218,Z3218⟩⟩,⟨⟨(R u79 Z743 79),(R Z4305 u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1542,(R Z5248 u100 100),Z1542,Z1542⟩,⟨(R u49 Z2551 49),Z6066,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3380,Z7014,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z150,Z3641,Z7255,Z150⟩,⟨Z999,(R Z4604 u102 102),Z999,Z999⟩,⟨(R Z1922 u102 102),(R (R Z5380 u86 86) u100 100),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2847 127),Z6520,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z415 1),Z3863,(R Z7513 u88 88),(R u1 Z415 1)⟩,⟨Z1183,Z4961,Z1183,Z1183⟩,⟨Z2179,Z5502,Z2179,Z2179⟩,⟨Z3071,Z6747,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z645 79),(R Z4190 u86 86),Z7747,(R u79 Z645 79)⟩,⟨(R u92 (R u90 Z1434 90) 92),Z5143,(R u92 (R u90 Z1434 90) 92),(R u92 (R u90 Z1434 90) 92)⟩,⟨Z2393,(R (R (R Z5792 u102 102) u103 103) u112 112),Z2393,Z2393⟩,⟨(R u127 Z3248 127),(R (R Z6896 u44 44) u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4338 u103 103),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1628 u28 28),(R Z5270 u100 100),(R Z1628 u28 28),(R Z1628 u28 28)⟩,⟨(R u49 Z2607 49),Z6130,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3458,Z7057,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3524,(R (R Z7147 u44 44) u108 108),(R u65 Z28 65)⟩,⟨(R Z885 u26 26),Z4468,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1735,(R Z5316 u86 86),Z1735,Z1735⟩,⟨(R Z2670 u56 56),Z6222,(R Z2670 u56 56),(R Z2670 u56 56)⟩⟩,⟨⟨(R u65 Z221 65),Z3716,(R Z7309 u88 88),(R u65 Z221 65)⟩,⟨Z1064,(R Z4696 u112 112),Z1064,Z1064⟩,⟨Z2083,(R (R Z5408 u86 86) u112 112),Z2083,Z2083⟩,⟨(R u113 Z2953 113),(R (R Z6612 u44 44) u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z484 u26 26),(R Z3958 u112 112),(R (R (R Z7552 u44 44) u88 88) u108 108),(R Z484 u26 26)⟩,⟨(R u92 (R u90 Z1317 90) 92),(R (R Z5025 u102 102) u112 112),(R u92 (R u90 Z1317 90) 92),(R u92 (R u90 Z1317 90) 92)⟩,⟨(R Z2236 u108 108),(R Z5659 u112 112),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3149,Z6785,Z3149,Z3149⟩⟩,⟨⟨Z693,(R Z4254 u86 86),Z7807,Z693⟩,⟨Z1491,(R Z5193 u86 86),Z1491,Z1491⟩,⟨(R u49 Z2518 49),Z5958,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3271 63),Z6942,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3560,Z7191,(R u65 Z62 65)⟩,⟨Z937,Z4512,Z937,Z937⟩,⟨Z1782,(R Z5347 u86 86),Z1782,Z1782⟩,⟨(R u113 Z2727 113),Z6336,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R Z271 u8 8),Z3762,(R (R Z7389 u44 44) u108 108),(R Z271 u8 8)⟩,⟨Z1086,Z4922,Z1086,Z1086⟩,⟨Z2116,(R Z5454 u100 100),Z2116,Z2116⟩,⟨(R u90 Z3001 90),(R (R Z6683 u44 44) u108 108),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u79 Z539 79),Z4100,Z7620,(R u79 Z539 79)⟩,⟨(R u90 Z1333 90),(R Z5076 u86 86),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2343,(R Z5720 u102 102),Z2343,Z2343⟩,⟨Z3195,(R (R Z6834 u44 44) u108 108),Z3195,Z3195⟩⟩,⟨⟨Z719,(R (R Z4282 u86 86) u103 103),(R (R Z7847 u44 44) u108 108),Z719⟩,⟨Z1516,(R Z5213 u102 102),Z1516,Z1516⟩,⟨(R u113 Z2539 113),Z6018,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3326,Z6989,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z113,Z3613,(R Z7213 u88 88),Z113⟩,⟨Z970,(R (R Z4554 u100 100) u102 102),Z970,Z970⟩,⟨Z1871,(R Z5366 u86 86),Z1871,Z1871⟩,⟨(R Z2776 u56 56),(R Z6398 u88 88),(R Z2776 u56 56),(R Z2776 u56 56)⟩⟩,⟨⟨(R u72 Z380 72),Z3830,(R (R Z7463 u44 44) u108 108),(R u72 Z380 72)⟩,⟨Z1135,(R Z4947 u86 86),Z1135,Z1135⟩,⟨Z2154,(R Z5476 u102 102),Z2154,Z2154⟩,⟨(R u63 Z3035 63),Z6731,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4148,(R (R Z7718 u44 44) u108 108),(R (R Z591 u28 28) u44 44)⟩,⟨(R u92 (R u90 Z1421 90) 92),Z5101,(R u92 (R u90 Z1421 90) 92),(R u92 (R u90 Z1421 90) 92)⟩,⟨Z2360,Z5752,Z2360,Z2360⟩,⟨Z3222,(R (R Z6875 u44 44) u108 108),Z3222,Z3222⟩⟩,⟨⟨(R u79 Z747 79),(R Z4310 u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5256,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2571 113),Z6080,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3420,(R (R Z7028 u44 44) u108 108),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3661,Z7263,(R Z164 u8 8)⟩,⟨Z1006,(R Z4620 u102 102),Z1006,Z1006⟩,⟨Z1932,(R (R Z5384 u86 86) u102 102),Z1932,Z1932⟩,⟨(R u120 (R u104 Z2897 104) 120),Z6540,(R u120 (R u104 Z2897 104) 120),(R u120 (R u104 Z2897 104) 120)⟩⟩,⟨⟨(R u65 Z434 65),Z3869,(R Z7520 u88 88),(R u65 Z434 65)⟩,⟨(R (R Z1205 u8 8) u56 56),(R Z4981 u100 100),(R (R Z1205 u8 8) u56 56),(R (R Z1205 u8 8) u56 56)⟩,⟨(R Z2183 u108 108),Z5587,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R (R Z3095 u28 28) u44 44),Z6754,(R (R Z3095 u28 28) u44 44),(R (R Z3095 u28 28) u44 44)⟩⟩,⟨⟨(R u79 Z656 79),Z4196,(R (R Z7761 u44 44) u108 108),(R u79 Z656 79)⟩,⟨(R u92 Z1439 92),(R (R Z5148 u100 100) u102 102),(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨(R Z2399 u102 102),(R Z5802 u102 102),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u127 Z3252 127),(R Z6903 u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z768 15),Z4350,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u92 Z1645 92),(R Z5276 u100 100),(R u92 Z1645 92),(R u92 Z1645 92)⟩,⟨(R u113 Z2621 113),(R (R Z6150 u44 44) u108 108),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3465,(R Z7084 u88 88),Z3465,Z3465⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33466 ok33466)
