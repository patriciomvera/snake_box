import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s28445 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195173) (lf 8117513262709334491216) (lf 57349)) (node (lf 103914654638221) (lf 117657408552976) (lf 103914654638221) (lf 103914654638221)) (node (lf 11806492703664705601568) (lf 882810539720867852) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16577781959) (lf 8560036924712169029644) (lf 16577781959) (lf 16577781959))) (node (node (lf 9739988966106397196292) (lf 3277139) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 10773348923200854310916) (lf 117658213859356) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 131405666967755) (lf 12819333180) (lf 131405666967755) (lf 131405666967755)) (node (lf 132507192074449) (lf 120956211920916) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 44531361898509) (lf 13087408144) (lf 44531361898509) (lf 44531361898509)) (node (lf 12282388627) (lf 12885426220) (lf 12282388627) (lf 12282388627)) (node (lf 16443416725) (lf 990900776048754758) (lf 16443416725) (lf 16443416725)) (node (lf 16712130805) (lf 9002956954059747770404) (lf 16712130805) (lf 16712130805))) (node (node (lf 12282175639) (lf 1080971124630487086) (lf 12282175639) (lf 12282175639)) (node (lf 11511056563710617518104) (lf 136353669906516) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 14832803997) (lf 7453250292487068925960) (lf 14832803997) (lf 14832803997)) (node (lf 2105595) (lf 120959835799626) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1597579) (lf 3457327) (lf 1597579) (lf 1597579)) (node (lf 221207) (lf 864774695634173976) (lf 221207) (lf 221207)) (node (lf 1613893) (lf 747678908379611156) (lf 1613893) (lf 1613893)) (node (lf 1117024664621465828) (lf 7453313345080875483148) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 5033287691) (lf 3195235) (lf 5033287691) (lf 5033287691)) (node (lf 8486322024707295297670) (lf 927837185984806952) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1513271052884099088) (lf 15570108511) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16577880243) (lf 8117477200926966628372) (lf 16577880243) (lf 16577880243))) (node (node (lf 7674566190327676371080) (lf 89620666974236) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 16443138213) (lf 7822239238048180518958) (lf 16443138213) (lf 16443138213)) (node (lf 16711868629) (lf 5460866824533992112136) (lf 16711868629) (lf 16711868629)) (node (lf 8389615675) (lf 9002857875967457067046) (lf 8389615675) (lf 8389615675))) (node (node (lf 101715094462601) (lf 13087801408) (lf 101715094462601) (lf 101715094462601)) (node (lf 94905178124558541550600218) (lf 105015306608690) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 942183) (lf 7231952413996934955016) (lf 942183) (lf 942183)) (node (lf 8658034753) (lf 7453331383668640809016) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 10000343173) (lf 3473723) (lf 10000343173) (lf 10000343173)) (node (lf 1564823) (lf 113259898847256) (lf 1564823) (lf 1564823)) (node (lf 1035945575865442498) (lf 945837291984273428) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16846250155) (lf 8560172032700990390284) (lf 16846250155) (lf 16846250155))) (node (node (lf 24740957921293) (lf 3309941) (lf 24740957921293) (lf 24740957921293)) (node (lf 90068884532266470469812234) (lf 1135012667535654952) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 120410819158163) (lf 891817741928415288) (lf 120410819158163) (lf 120410819158163)) (node (lf 139104664576213) (lf 103365099356196) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14161207443) (lf 13086588968) (lf 14161207443) (lf 14161207443)) (node (lf 1098981675118133396) (lf 117659958689846) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 121510733439179) (lf 6936642379230459625480) (lf 121510733439179) (lf 121510733439179)) (node (lf 14020102025499227619420) (lf 107764085456946) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 6107389979) (lf 954876383787122766) (lf 6107389979) (lf 6107389979)) (node (lf 68723839311931) (lf 9127583752) (lf 68723839311931) (lf 68723839311931)) (node (lf 1990819) (lf 8117477194329896861704) (lf 1990819) (lf 1990819)) (node (lf 3293443) (lf 9002956965054864048184) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9597689991) (lf 3342661) (lf 9597689991) (lf 9597689991)) (node (lf 12953329809) (lf 1116978477548240924) (lf 12953329809) (lf 12953329809)) (node (lf 8634058124478159274122) (lf 1044925280483532836) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194347) (lf 7231862348601457147924) (lf 16175194347) (lf 16175194347))) (node (node (lf 3154255887) (lf 3539325) (lf 3154255887) (lf 3154255887)) (node (lf 11142328850567594852366) (lf 1135043453861691432) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 51132995510293) (lf 891820484734795844) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712130775) (lf 7453367401470543560740) (lf 16712130775) (lf 16712130775))) (node (node (lf 10537312403) (lf 113260637044780) (lf 10537312403) (lf 10537312403)) (node (lf 7010591510958326464662) (lf 117660629778496) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725718605909) (lf 7748371176069194350600) (lf 68725718605909) (lf 68725718605909)) (node (lf 141304224522429) (lf 114361826410556) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 33537319477269) (lf 85771570872336) (lf 33537319477269) (lf 33537319477269)) (node (lf 139101174472861) (lf 1044909887320743944) (lf 139101174472861) (lf 139101174472861)) (node (lf 16443547845) (lf 8117234002149041668108) (lf 16443547845) (lf 16443547845)) (node (lf 3277077) (lf 9002920942854914785348) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162407) (lf 9003002015344788996178) (lf 77978150488493595035746308)) (node (lf 121508719730837) (lf 702645107438092312) (lf 121508719730837) (lf 121508719730837)) (node (lf 9445602264933595545760) (lf 909832137485139980) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1908841) (lf 103363488743436) (lf 1908841) (lf 1908841))) (node (node (lf 9740061028098951421956) (lf 3408215) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 30239321546759) (lf 138548935098396) (lf 30239321546759) (lf 30239321546759)) (node (lf 131405532717199) (lf 13289119814) (lf 131405532717199) (lf 131405532717199)) (node (lf 141303419314385) (lf 7231952420594004721684) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10035389073414974177288) (lf 89620398571544) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 16308920467) (lf 13825065004) (lf 16308920467) (lf 16308920467)) (node (lf 9003002017000365523092) (lf 945866978798223434) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17249018101) (lf 93469628776486) (lf 17249018101) (lf 17249018101))) (node (node (lf 12282159239) (lf 12215148598) (lf 12282159239) (lf 12282159239)) (node (lf 16711622839) (lf 136353804124246) (lf 16711622839) (lf 16711622839)) (node (lf 778331) (lf 97865662087176) (lf 778331) (lf 778331)) (node (lf 2056439) (lf 127557308317776) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1089541) (lf 3195187) (lf 1089541) (lf 1089541)) (node (lf 778263) (lf 1134990677302935576) (lf 778263) (lf 778263)) (node (lf 125357547602052) (lf 9932890132) (lf 125357547602052) (lf 125357547602052)) (node (lf 136355549880548) (lf 8560117989505461846028) (lf 136355549880548) (lf 136355549880548))) (node (node (lf 9597722763) (lf 3178857) (lf 9597722763) (lf 9597722763)) (node (lf 31338833174537) (lf 12214255656) (lf 31338833174537) (lf 31338833174537)) (node (lf 16174948497) (lf 882810542271004722) (lf 16174948497) (lf 16174948497)) (node (lf 9224480056519836713138) (lf 9002956945263654748180) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 936836693155217544) (lf 819744752848519196) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 16443220153) (lf 116559910174766) (lf 16443220153) (lf 16443220153)) (node (lf 16711868569) (lf 6789032397843495747592) (lf 16711868569) (lf 16711868569)) (node (lf 16980599003) (lf 8560235097389424853030) (lf 16980599003) (lf 16980599003))) (node (node (lf 101715094446217) (lf 14228414548) (lf 101715094446217) (lf 101715094446217)) (node (lf 138001394393243) (lf 108864469721158) (lf 138001394393243) (lf 138001394393243)) (node (lf 1925349) (lf 8560117987306438590472) (lf 1925349) (lf 1925349)) (node (lf 2105597) (lf 7453367412465659838520) (lf 2105597) (lf 2105597)))) (node (node (node (lf 11074117765) (lf 3350935) (lf 11074117765) (lf 11074117765)) (node (lf 2214830097) (lf 131951596797976) (lf 2214830097) (lf 2214830097)) (node (lf 8486466157489704943750) (lf 12819136548) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 138554573144292) (lf 7674755338759085572108) (lf 138554573144292) (lf 138554573144292))) (node (node (lf 80999653353768227677749252) (lf 3408249) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1053937981793255562) (lf 14630469672) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 8043744303020015894674) (lf 936849883938816056) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712114389) (lf 114360215797796) (lf 16712114389) (lf 16712114389))) (node (node (lf 7748434236364146507923) (lf 327715) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 30239992635415) (lf 7896134305132256542774) (lf 30239992635415) (lf 30239992635415)) (node (lf 121510733373595) (lf 7674512142180183867400) (lf 121510733373595) (lf 121510733373595)) (node (lf 14020102025498824769596) (lf 103366441533496) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 14698127515) (lf 963886881576763476) (lf 14698127515) (lf 14698127515)) (node (lf 35738221912093) (lf 860290892048072712) (lf 35738221912093) (lf 35738221912093)) (node (lf 7047258181) (lf 8117513223126915891208) (lf 7047258181) (lf 7047258181)) (node (lf 3211529) (lf 8117450201319434911804) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11208351879) (lf 3342663) (lf 11208351879) (lf 11208351879)) (node (lf 319523) (lf 1116978477548273692) (lf 319523) (lf 319523)) (node (lf 6241738821) (lf 1044926379995160614) (lf 6241738821) (lf 6241738821)) (node (lf 16040943823) (lf 8117306064141126238228) (lf 16040943823) (lf 16040943823))) (node (node (lf 5301985295) (lf 3506559) (lf 5301985295) (lf 5301985295)) (node (lf 131403384938639) (lf 837769590141796396) (lf 131403384938639) (lf 131403384938639)) (node (lf 14295916741) (lf 945863686705791044) (lf 14295916741) (lf 14295916741)) (node (lf 16577781975) (lf 9002893903664964468772) (lf 16577781975) (lf 16577781975))) (node (node (lf 14295441557) (lf 117658683621420) (lf 14295441557) (lf 14295441557)) (node (lf 9076653868811560468630) (lf 138551351017536) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725718605853) (lf 6272640657369000624136) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980353213) (lf 134153036005436) (lf 16980353213) (lf 16980353213))) (node (node (lf 51131384569869) (lf 954842291477217296) (lf 51131384569869) (lf 51131384569869)) (node (lf 532543) (lf 860268902083624972) (lf 532543) (lf 532543)) (node (lf 7449944167) (lf 6789140486433576091660) (lf 7449944167) (lf 7449944167)) (node (lf 3424537) (lf 9002956971651933814852) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1335429) (lf 3244331) (lf 1335429) (lf 1335429)) (node (lf 8117414157133615939732) (lf 864774695634141208) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 565315) (lf 945832893937762316) (lf 565315) (lf 565315)) (node (lf 108807751488355205487820840) (lf 114358605185036) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 684626317392527492) (lf 3539287) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 56628540203047) (lf 100059182366760) (lf 56628540203047) (lf 56628540203047)) (node (lf 1071971074416656526) (lf 13959299135) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 7852679219) (lf 8560136008302017871892) (lf 7852679219) (lf 7852679219))) (node (node (lf 79724190736521) (lf 878307490654584856) (lf 79724190736521) (lf 79724190736521)) (node (lf 12685090995) (lf 16107044908) (lf 12685090995) (lf 12685090995)) (node (lf 14430134471) (lf 990906273606893648) (lf 14430134471) (lf 14430134471)) (node (lf 17249018089) (lf 114360350015526) (lf 17249018089) (lf 17249018089))) (node (node (lf 1253401) (lf 1116999922186387510) (lf 1253401) (lf 1253401)) (node (lf 16711622809) (lf 138553095848026) (lf 16711622809) (lf 16711622809)) (node (lf 2105565) (lf 111059801817096) (lf 2105565) (lf 2105565)) (node (lf 2023615) (lf 127558113624156) (lf 2023615) (lf 2023615)))) (node (node (node (lf 4630585349) (lf 3326259) (lf 4630585349) (lf 4630585349)) (node (lf 1319067) (lf 7084369463003828371480) (lf 1319067) (lf 1319067)) (node (lf 56630687883271) (lf 846758100181942292) (lf 56630687883271) (lf 56630687883271)) (node (lf 7181262891) (lf 8117414146134136815628) (lf 7181262891) (lf 7181262891))) (node (node (lf 11476787339) (lf 3285391) (lf 11476787339) (lf 11476787339)) (node (lf 57728185999397) (lf 864793387331960872) (lf 57728185999397) (lf 57728185999397)) (node (lf 63228026216531) (lf 936853737799548978) (lf 63228026216531) (lf 63228026216531)) (node (lf 68727597867093) (lf 91270471270436) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 5570207763) (lf 10940022812) (lf 5570207763) (lf 5570207763)) (node (lf 12684927125) (lf 7822257256844736544822) (lf 12684927125) (lf 12684927125)) (node (lf 2039961) (lf 7674476113383164837896) (lf 2039961) (lf 2039961)) (node (lf 16846250203) (lf 103365502009386) (lf 16846250203) (lf 16846250203))) (node (node (lf 10805780617) (lf 16107044899) (lf 10805780617) (lf 10805780617)) (node (lf 7010609527555859234970) (lf 630578720997998600) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1925351) (lf 9002857859474782650376) (lf 1925351) (lf 1925351)) (node (lf 17249018049) (lf 8560172056890246201400) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 13221798021) (lf 3473729) (lf 13221798021) (lf 13221798021)) (node (lf 4362346513) (lf 85764860084252) (lf 4362346513) (lf 4362346513)) (node (lf 7181393995) (lf 882810541331480612) (lf 7181393995) (lf 7181393995)) (node (lf 16913350884) (lf 7748569336651822268428) (lf 16913350884) (lf 16913350884))) (node (node (lf 702640716170477700) (lf 3539321) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 24741897609229) (lf 954876376337989672) (lf 24741897609229) (lf 24741897609229)) (node (lf 1744981) (lf 1044940129259290680) (lf 1744981) (lf 1744981)) (node (lf 9298276040563618513108) (lf 134151425392676) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 46731190542357) (lf 116559171977256) (lf 46731190542357) (lf 46731190542357)) (node (lf 93696104730989123407757334) (lf 9150449853951027707962) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003407790235) (lf 9002677715489687502856) (lf 138003407790235) (lf 138003407790235)) (node (lf 16980599005) (lf 114361557975096) (lf 16980599005) (lf 16980599005))) (node (node (lf 14698111115) (lf 1080983768276009050) (lf 14698111115) (lf 14698111115)) (node (lf 11658900736126696767532) (lf 891787499385962504) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 6778560549) (lf 9003056017858387312648) (lf 6778560549) (lf 6778560549)) (node (lf 3293453) (lf 9002956967253887303740) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13356032135) (lf 3342667) (lf 13356032135) (lf 13356032135)) (node (lf 1368227) (lf 102265050841116) (lf 1368227) (lf 1368227)) (node (lf 5436383245) (lf 882810541734133802) (lf 5436383245) (lf 5436383245)) (node (lf 16040714415) (lf 93468420816916) (lf 16040714415) (lf 16040714415))) (node (node (lf 13892722831) (lf 878287698908119056) (lf 13892722831) (lf 13892722831)) (node (lf 1071961176664227982) (lf 981884780365135916) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134705007206611) (lf 1044942878508122180) (lf 134705007206611) (lf 134705007206611)) (node (lf 2039929) (lf 8560199067492894195748) (lf 2039929) (lf 2039929))) (node (node (lf 1237015) (lf 136350381572140) (lf 1237015) (lf 1237015)) (node (lf 66524816023607) (lf 117661569302606) (lf 66524816023607) (lf 66524816023607)) (node (lf 8389369885) (lf 6936723444023752441864) (lf 8389369885) (lf 8389369885)) (node (lf 1056863) (lf 120959433146436) (lf 1056863) (lf 1056863))) (node (node (lf 85837127663781805736230924) (lf 9664036880) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1581247) (lf 860280996711710732) (lf 1581247) (lf 1581247)) (node (lf 7449927719) (lf 7674584201973245181964) (lf 7449927719) (lf 7449927719)) (node (lf 3440925) (lf 7748542346939895201862) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1335431) (lf 3457325) (lf 1335431) (lf 1335431)) (node (lf 270363) (lf 1134990677302902808) (lf 270363) (lf 270363)) (node (lf 1614019) (lf 1044940126306500620) (lf 1614019) (lf 1614019)) (node (lf 13282196226605860028456) (lf 134149814779916) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 83572548509828) (lf 3539291) (lf 83572548509828) (lf 83572548509828)) (node (lf 819750800901554310) (lf 116553870049320) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7583965263) (lf 14093639762) (lf 7583965263) (lf 7583965263)) (node (lf 16846332147) (lf 8117450179329202356244) (lf 16846332147) (lf 16846332147))) (node (node (lf 114908697043081) (lf 963859940656201752) (lf 114908697043081) (lf 114908697043081)) (node (lf 12685041829) (lf 963883575726948396) (lf 12685041829) (lf 12685041829)) (node (lf 14430036119) (lf 1044950569250971730) (lf 14430036119) (lf 14430036119)) (node (lf 2056315) (lf 7674674288259443916838) (lf 2056315) (lf 2056315))) (node (node (lf 10330428900450345598996) (lf 963872585778118714) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 33539064487979) (lf 105012756471820) (lf 33539064487979) (lf 33539064487979)) (node (lf 2105505) (lf 134149546344456) (lf 2105505) (lf 2105505)) (node (lf 8658067577) (lf 7748479285549995622450) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 2483200005) (lf 3211577) (lf 2483200005) (lf 2483200005)) (node (lf 1269911) (lf 7084387477402337886232) (lf 1269911) (lf 1269911)) (node (lf 12027736550504384708614) (lf 891794096455729172) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1925291) (lf 7453367388276404027404) (lf 1925291) (lf 1925291))) (node (node (lf 13624500363) (lf 3482023) (lf 13624500363) (lf 13624500363)) (node (lf 32438613270539) (lf 1135009369000722472) (lf 32438613270539) (lf 32438613270539)) (node (lf 102158438002440724053245970) (lf 990889780932476978) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13724936101522781798484) (lf 8560036937906308562980) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10403094675) (lf 963877533110681628) (lf 10403094675) (lf 10403094675)) (node (lf 846777896962130068) (lf 9150449851752004452406) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 67626206978131) (lf 6051198663690790535176) (lf 67626206978131) (lf 67626206978131)) (node (lf 2072701) (lf 114360618450986) (lf 2072701) (lf 2072701))) (node (node (lf 1269787) (lf 16644333688) (lf 1269787) (lf 1269787)) (node (lf 9224227823600260169882) (lf 738665112055087112) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990891) (lf 9002893888271801679880) (lf 1990891) (lf 1990891)) (node (lf 3162371) (lf 8117477220718175928376) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1543577607) (lf 3178821) (lf 1543577607) (lf 1543577607)) (node (lf 1319069) (lf 10469310492) (lf 1319069) (lf 1319069)) (node (lf 1053962173398212802) (lf 936838888822538276) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7584211023) (lf 8560280119092047478796) (lf 7584211023) (lf 7584211023))) (node (node (lf 85771571798148) (lf 3391869) (lf 85771571798148) (lf 85771571798148)) (node (lf 1351112876580175884) (lf 1117009263874179112) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 64327135158341) (lf 891817742196850748) (lf 64327135158341) (lf 64327135158341)) (node (lf 7986896983) (lf 7453331372673524531236) (lf 7986896983) (lf 7986896983))) (node (node (lf 10182981046450943836164) (lf 102265520603180) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 135802102669479) (lf 136351925076026) (lf 135802102669479) (lf 135802102669479)) (node (lf 1126020867820175514) (lf 6789140484234552836104) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 141304224719069) (lf 134152767569976) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 15944730714125) (lf 684626311150501904) (lf 15944730714125) (lf 15944730714125)) (node (lf 16980091067) (lf 945860934235734024) (lf 16980091067) (lf 16980091067)) (node (lf 15638241445) (lf 6567707499954620760076) (lf 15638241445) (lf 15638241445)) (node (lf 3490065) (lf 7674755369545411149892) (lf 3490065) (lf 3490065)))) (node (node (node (lf 22541666164743) (lf 3178833) (lf 22541666164743) (lf 22541666164743)) (node (lf 10773096719422698307588) (lf 7822284264148849655836) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 44535523139655) (lf 945860936517435434) (lf 44535523139655) (lf 44535523139655)) (node (lf 1657395039200723048) (lf 107762072190996) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 13892706439) (lf 878297594512916496) (lf 13892706439) (lf 13892706439)) (node (lf 11289920815357227327522) (lf 954865381221548076) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 16443482325) (lf 936857580520210502) (lf 16443482325) (lf 16443482325)) (node (lf 66528306077753) (lf 8560226089090658467876) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 5838659591) (lf 11678277678) (lf 5838659591) (lf 5838659591)) (node (lf 35737953443865) (lf 138552290541646) (lf 35737953443865) (lf 35737953443865)) (node (lf 139103053766869) (lf 6567806576947399835656) (lf 139103053766869) (lf 139103053766869)) (node (lf 974959) (lf 115462009143366) (lf 974959) (lf 974959))) (node (node (lf 121506572230797) (lf 102264245534736) (lf 121506572230797) (lf 121506572230797)) (node (lf 1581121) (lf 860285394758287372) (lf 1581121) (lf 1581121)) (node (lf 15638257863) (lf 9002749775282748817420) (lf 15638257863) (lf 15638257863)) (node (lf 3473695) (lf 9002947967751213940810) (lf 3473695) (lf 3473695)))))) (node (node (node (node (node (lf 155653) (lf 3260709) (lf 8560280156475442823248) (lf 155653)) (node (lf 121506840682637) (lf 119856431841296) (lf 121506840682637) (lf 121506840682637)) (node (lf 11806492703664705568800) (lf 882782499154460684) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16577781927) (lf 93467883945996) (lf 16577781927) (lf 16577781927))) (node (node (lf 9740061023700435124228) (lf 3293523) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 125355399856260) (lf 119857237147676) (lf 125355399856260) (lf 125355399856260)) (node (lf 114912858300559) (lf 12617244732) (lf 114912858300559) (lf 114912858300559)) (node (lf 17248952553) (lf 127553281785876) (lf 17248952553) (lf 17248952553))) (node (node (lf 44531361898505) (lf 927848735286345744) (lf 44531361898505) (lf 44531361898505)) (node (lf 16308953267) (lf 954868679756480556) (lf 16308953267) (lf 16308953267)) (node (lf 134705007206597) (lf 1044943972181205062) (lf 134705007206597) (lf 134705007206597)) (node (lf 16712130793) (lf 8560280132286187012132) (lf 16712130793) (lf 16712130793))) (node (node (lf 14429659287) (lf 837769597188259894) (lf 14429659287) (lf 14429659287)) (node (lf 11511308765289750265880) (lf 138552693194836) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 16980353181) (lf 8117333079141820743688) (lf 16980353181) (lf 16980353181)) (node (lf 2105591) (lf 127556905664586) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1335443) (lf 3506479) (lf 1335443) (lf 1335443)) (node (lf 221199) (lf 10200907800) (lf 221199) (lf 221199)) (node (lf 11953940565910645915652) (lf 860280997248581652) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 131957033582820) (lf 7674674273965792755724) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 2885902347) (lf 3260771) (lf 2885902347) (lf 2885902347)) (node (lf 31338833174565) (lf 954858784151683112) (lf 31338833174565) (lf 31338833174565)) (node (lf 16174948559) (lf 16376127604) (lf 16174948559) (lf 16174948559)) (node (lf 16846315731) (lf 8560199058696801173524) (lf 16846315731) (lf 16846315731))) (node (node (lf 936828446616682632) (lf 89620667007004) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 16443138197) (lf 7822257252446690033710) (lf 16443138197) (lf 16443138197)) (node (lf 14430150809) (lf 6051162634893771505672) (lf 14430150809) (lf 14430150809)) (node (lf 8255135803) (lf 8560172046994641551398) (lf 8255135803) (lf 8255135803))) (node (node (lf 10268893321) (lf 1080969474624847936) (lf 10268893321) (lf 10268893321)) (node (lf 103916399648939) (lf 105015709261880) (lf 103916399648939) (lf 103916399648939)) (node (lf 942187) (lf 7674674271766769500168) (lf 942187) (lf 942187)) (node (lf 8657969217) (lf 7674692312553558081592) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 11074084997) (lf 3506491) (lf 11074084997) (lf 11074084997)) (node (lf 1564815) (lf 116558433779736) (lf 1564815) (lf 1564815)) (node (lf 963883583311200390) (lf 990896931314827284) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15772246187) (lf 9002893890470824935436) (lf 15772246187) (lf 15772246187))) (node (node (lf 1946296333) (lf 3342709) (lf 1946296333) (lf 1946296333)) (node (lf 129205167055019) (lf 13825065000) (lf 129205167055019) (lf 129205167055019)) (node (lf 133605361377491) (lf 891813887665029176) (lf 133605361377491) (lf 133605361377491)) (node (lf 16980549875) (lf 107763145932836) (lf 16980549875) (lf 16980549875))) (node (node (lf 12013756563) (lf 102265520603176) (lf 12013756563) (lf 12013756563)) (node (lf 1098981675520786580) (lf 119858981978166) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 138003542139091) (lf 7231790284410349322248) (lf 138003542139091) (lf 138003542139091)) (node (lf 14020102025499227619388) (lf 114361155321906) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 10537361555) (lf 963883583041880142) (lf 10537361555) (lf 10537361555)) (node (lf 33539064438813) (lf 860285394489851912) (lf 33539064438813) (lf 33539064438813)) (node (lf 8929278100447367282850) (lf 9002920909869565952008) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326211) (lf 8560280143281303289912) (lf 3326211) (lf 3326211)))) (node (node (node (lf 10134560903) (lf 3162439) (lf 10134560903) (lf 10134560903)) (node (lf 1319057) (lf 1134992876326158364) (lf 1319057) (lf 1319057)) (node (lf 5436432453) (lf 12819152934) (lf 5436432453) (lf 5436432453)) (node (lf 16175194343) (lf 7453223277486374420500) (lf 16175194343) (lf 16175194343))) (node (node (lf 5301739535) (lf 3359103) (lf 5301739535) (lf 5301739535)) (node (lf 11142328850567594819598) (lf 864786790262095916) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 64327672045589) (lf 909834889686761540) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712130743) (lf 7748515306650433257508) (lf 16712130743) (lf 16712130743))) (node (node (lf 86321931657349) (lf 113262784528428) (lf 86321931657349) (lf 86321931657349)) (node (lf 9076653869361651925158) (lf 119859653066816) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 51133398294557) (lf 8117306057544056471560) (lf 51133398294557) (lf 51133398294557)) (node (lf 16980549853) (lf 115461338054716) (lf 16980549853) (lf 16980549853))) (node (node (lf 33537050976269) (lf 7822122127965194256400) (lf 33537050976269) (lf 33537050976269)) (node (lf 16980091037) (lf 1098953083654234120) (lf 16980091037) (lf 16980091037)) (node (lf 16443547813) (lf 8559955859918876213260) (lf 16443547813) (lf 16443547813)) (node (lf 3293461) (lf 8117504248913009967172) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1106053) (lf 3211559) (lf 9003056058540317540434) (lf 1106053)) (node (lf 121508719730829) (lf 85772107743256) (lf 121508719730829) (lf 121508719730829)) (node (lf 1153027620231151776) (lf 909804096918732812) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 66528037642341) (lf 107761535320076) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 84122371432583) (lf 3424599) (lf 84122371432583) (lf 84122371432583)) (node (lf 56628540153895) (lf 7896134290838605381660) (lf 56628540153895) (lf 56628540153895)) (node (lf 131405532684431) (lf 13288333382) (lf 131405532684431) (lf 131405532684431)) (node (lf 1153054011731804368) (lf 7748461254658811691028) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 10035389081661512728588) (lf 107212584615960) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 102816619585683) (lf 14227767340) (lf 102816619585683) (lf 102816619585683)) (node (lf 1761367) (lf 990902975072010314) (lf 1761367) (lf 1761367)) (node (lf 16712114409) (lf 101166210285606) (lf 16712114409) (lf 16712114409))) (node (node (lf 14429642887) (lf 13087719478) (lf 14429642887) (lf 14429642887)) (node (lf 136901614297241) (lf 138552827412566) (lf 136901614297241) (lf 136901614297241)) (node (lf 778327) (lf 101164197019656) (lf 778327) (lf 778327)) (node (lf 2056431) (lf 134154378182736) (lf 2056431) (lf 2056431)))) (node (node (node (lf 872488965) (lf 3227955) (lf 872488965) (lf 872488965)) (node (lf 516111) (lf 7084333434206809341976) (lf 516111) (lf 516111)) (node (lf 1026937276495052932) (lf 860285395295158292) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1925227) (lf 9002839847275296391180) (lf 1925227) (lf 1925227))) (node (node (lf 10403029131) (lf 3211625) (lf 10403029131) (lf 10403029131)) (node (lf 57728185999399) (lf 954863182198259752) (lf 57728185999399) (lf 57728185999399)) (node (lf 131955422773392) (lf 882803389875388466) (lf 131955422773392) (lf 131955422773392)) (node (lf 2007157) (lf 8560280123490093989908) (lf 2007157) (lf 2007157))) (node (node (lf 1204243) (lf 878301993364799516) (lf 1204243) (lf 1204243)) (node (lf 12416491669) (lf 131953073193006) (lf 12416491669) (lf 12416491669)) (node (lf 2040021) (lf 6936606350433440595976) (lf 2040021) (lf 2040021)) (node (lf 16980598971) (lf 9002956955159259398182) (lf 16980598971) (lf 16980598971))) (node (node (lf 10268876937) (lf 14228676692) (lf 10268876937) (lf 10268876937)) (node (lf 102816351084699) (lf 115461539487826) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990885) (lf 7231970428395444469768) (lf 1990885) (lf 1990885)) (node (lf 17249050817) (lf 7674728341350577111096) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 13221601413) (lf 3375425) (lf 13221601413) (lf 13221601413)) (node (lf 4362346525) (lf 136349643374616) (lf 4362346525) (lf 4362346525)) (node (lf 6107553867) (lf 11006631972) (lf 6107553867) (lf 6107553867)) (node (lf 138554573144292) (lf 7748542315054057996300) (lf 138554573144292) (lf 138554573144292))) (node (node (lf 86321394720907) (lf 3424633) (lf 86321394720907) (lf 86321394720907)) (node (lf 1053944578863022218) (lf 16107044904) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8929188018558074372242) (lf 945860937456959544) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104664461525) (lf 115459727441956) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1220629) (lf 1335336) (lf 1220629) (lf 1220629)) (node (lf 65424633258023) (lf 9150539923744552026166) (lf 65424633258023) (lf 65424633258023)) (node (lf 138003407855819) (lf 7748299118475156291592) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980599029) (lf 107764488110136) (lf 16980599029) (lf 16980599029))) (node (node (lf 12550627475) (lf 1080980471888609364) (lf 12550627475) (lf 12550627475)) (node (lf 68723839311917) (lf 882810539452432392) (lf 68723839311917) (lf 68723839311917)) (node (lf 7047258149) (lf 8560235080896750436360) (lf 7047258149) (lf 7047258149)) (node (lf 3260681) (lf 8560172059089269456956) (lf 3260681) (lf 3260681)))) (node (node (node (lf 13355835527) (lf 3162443) (lf 13355835527) (lf 13355835527)) (node (lf 352291) (lf 6863008536317934354460) (lf 352291) (lf 352291)) (node (lf 5033730061) (lf 12819185706) (lf 5033730061) (lf 5033730061)) (node (lf 16040943791) (lf 8560027921910960783380) (lf 16040943791) (lf 16040943791))) (node (node (lf 9731956875) (lf 3539327) (lf 9731956875) (lf 9731956875)) (node (lf 855780147877691534) (lf 864791188308672556) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16443416787) (lf 945863680263340100) (lf 16443416787) (lf 16443416787)) (node (lf 16577781943) (lf 7748524313849688014884) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537312389) (lf 119857706909740) (lf 10537312389) (lf 10537312389)) (node (lf 1515577) (lf 7896134310629814681664) (lf 1515577) (lf 1515577)) (node (lf 8389369941) (lf 91268592222216) (lf 8389369941) (lf 8389369941)) (node (lf 9445872513900345000124) (lf 111063828348996) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 85837127663781805736280084) (lf 1116971880478474256) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 516155) (lf 666609717040283660) (lf 516155) (lf 516155)) (node (lf 7986815079) (lf 6936714439023520940044) (lf 7986815079) (lf 7986815079)) (node (lf 3490073) (lf 8560280149878373056580) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1597573) (lf 3260715) (lf 1597573) (lf 1597573)) (node (lf 8117414157133615939724) (lf 10200875032) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 581699) (lf 990868890009985036) (lf 581699) (lf 581699)) (node (lf 13282160193960349040680) (lf 115458116829196) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 79174032212100) (lf 3359067) (lf 79174032212100) (lf 79174032212100)) (node (lf 88859811120685952419553314) (lf 102258474057768) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1071971074416623758) (lf 13960208464) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 8255332435) (lf 9002857866071852417044) (lf 8255332435) (lf 8255332435))) (node (node (lf 114908697059469) (lf 10939990040) (lf 114908697059469) (lf 114908697059469)) (node (lf 12416606373) (lf 16643981356) (lf 12416606373) (lf 12416606373)) (node (lf 16577650899) (lf 1044949469739343952) (lf 16577650899) (lf 16577650899)) (node (lf 17249018041) (lf 127554489745446) (lf 17249018041) (lf 17249018041))) (node (node (lf 13745439023113) (lf 864793393975787578) (lf 13745439023113) (lf 13745439023113)) (node (lf 136902151184537) (lf 136355548954736) (lf 136902151184537) (lf 136902151184537)) (node (lf 1810593) (lf 114358336749576) (lf 1810593) (lf 1810593)) (node (lf 1958079) (lf 134155183489116) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1409392645) (lf 3359031) (lf 1409392645) (lf 1409392645)) (node (lf 1319063) (lf 100065759117336) (lf 1319063) (lf 1319063)) (node (lf 12027736550504854511682) (lf 882810540257738772) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1958123) (lf 8560136003903971360780) (lf 1958123) (lf 1958123))) (node (node (lf 13624270987) (lf 3375473) (lf 13624270987) (lf 13624270987)) (node (lf 57727112224777) (lf 12482723880) (lf 57727112224777) (lf 57727112224777)) (node (lf 63227757748243) (lf 936846585403932722) (lf 63227757748243) (lf 63227757748243)) (node (lf 13724936103172250681444) (lf 6789149506826970382372) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 3422740499) (lf 13087506460) (lf 3422740499) (lf 3422740499)) (node (lf 16443220133) (lf 9297996782744185028662) (lf 16443220133) (lf 16443220133)) (node (lf 136353804877976) (lf 8117197971152999383048) (lf 136353804877976) (lf 136353804877976)) (node (lf 16846250171) (lf 107763548586026) (lf 16846250171) (lf 16846250171))) (node (node (lf 12416458905) (lf 16107462768) (lf 12416458905) (lf 12416458905)) (node (lf 9224227824150620029098) (lf 860268901815189512) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1990887) (lf 7453367386077380771848) (lf 1990887) (lf 1990887)) (node (lf 2105585) (lf 9002893914660080746552) (lf 2105585) (lf 2105585)))) (node (node (node (lf 7231862348606289805445) (lf 3506497) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10805813401) (lf 819740897712603164) (lf 10805813401) (lf 10805813401)) (node (lf 99740291233317385788735498) (lf 882795693293994020) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16913400036) (lf 8117504218126684389388) (lf 16913400036) (lf 16913400036))) (node (node (lf 79174300680324) (lf 3187075) (lf 79174300680324) (lf 79174300680324)) (node (lf 33538124898317) (lf 963886874261880872) (lf 33538124898317) (lf 33538124898317)) (node (lf 51132995625029) (lf 1044936275599810616) (lf 51132995625029) (lf 51132995625029)) (node (lf 2023543) (lf 7674674287159932289060) (lf 2023543) (lf 2023543))) (node (node (lf 10182728842672787832836) (lf 136347495456808) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 101717107957927) (lf 116560715481146) (lf 101717107957927) (lf 101717107957927)) (node (lf 1126020867820241098) (lf 6125057697579801018376) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 16980598973) (lf 115461069619256) (lf 16980598973) (lf 16980598973))) (node (node (lf 14698373275) (lf 1080983770423492698) (lf 14698373275) (lf 14698373275)) (node (lf 11658900734477227884572) (lf 909832137216704520) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 1908965) (lf 6051198665889813790732) (lf 1908965) (lf 1908965)) (node (lf 3375377) (lf 8560280145480326545468) (lf 3375377) (lf 3375377)))) (node (node (node (lf 7305658333200028598407) (lf 3359055) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1400995) (lf 7822257242551085383708) (lf 1400995) (lf 1400995)) (node (lf 6241787917) (lf 882798991828877354) (lf 6241787917) (lf 6241787917)) (node (lf 8855513644349823500462) (lf 8560054943508725055508) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11745222795) (lf 89619861667856) (lf 11745222795) (lf 11745222795)) (node (lf 1466419) (lf 1116992771199516716) (lf 1466419) (lf 1466419)) (node (lf 121510330785941) (lf 1044942872669577284) (lf 121510330785941) (lf 121510330785941)) (node (lf 66528440393833) (lf 9002920925262728740900) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1677910023) (lf 138549404860460) (lf 1677910023) (lf 1677910023)) (node (lf 31339772715033) (lf 119860592590926) (lf 31339772715033) (lf 31339772715033)) (node (lf 14832853205) (lf 8560036922513145774088) (lf 14832853205) (lf 14832853205)) (node (lf 1007735) (lf 127556503011396) (lf 1007735) (lf 1007735))) (node (node (lf 86322065875085) (lf 954842291477250064) (lf 86322065875085) (lf 86322065875085)) (node (lf 1564859) (lf 765688908842614796) (lf 1564859) (lf 1564859)) (node (lf 6912794663) (lf 7748371178268217606156) (lf 6912794663) (lf 6912794663)) (node (lf 3490077) (lf 8117513257211776352326) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1597575) (lf 3359023) (lf 1597575) (lf 1597575)) (node (lf 270359) (lf 783709901133545496) (lf 270359) (lf 270359)) (node (lf 1630403) (lf 1044912086343999500) (lf 1630403) (lf 1630403)) (node (lf 136905372803303) (lf 6936777489418304241676) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1138699) (lf 3318163) (lf 1138699) (lf 1138699)) (node (lf 1035927981531652258) (lf 136347495268392) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 5436465169) (lf 14765514844) (lf 5436465169) (lf 5436465169)) (node (lf 16443662547) (lf 8560172037099036901396) (lf 16443662547) (lf 16443662547))) (node (node (lf 114909770817677) (lf 963877532842246168) (lf 114909770817677) (lf 114909770817677)) (node (lf 12685041813) (lf 981901273039798316) (lf 12685041813) (lf 12685041813)) (node (lf 16577650839) (lf 1098993770618060882) (lf 16577650839) (lf 16577650839)) (node (lf 8389615731) (lf 8560118003799113007142) (lf 8389615731) (lf 8389615731))) (node (node (lf 10330428900450345598984) (lf 981886984287633466) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 32439015923739) (lf 105013293342740) (lf 32439015923739) (lf 32439015923739)) (node (lf 140752254009504) (lf 6936777487219280986120) (lf 140752254009504) (lf 140752254009504)) (node (lf 8658067569) (lf 8117414167024857743410) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 4630683653) (lf 3277113) (lf 4630683653) (lf 4630683653)) (node (lf 1269903) (lf 102264782405656) (lf 1269903) (lf 1269903)) (node (lf 98531217821735768159698950) (lf 909832138022010900) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040943819) (lf 7674728317161321299980) (lf 16040943819) (lf 16040943819))) (node (node (lf 1155085) (lf 3539313) (lf 1155085) (lf 1155085)) (node (lf 58827831877675) (lf 12885426216) (lf 58827831877675) (lf 58827831877675)) (node (lf 102158438020455122562727954) (lf 1044940128856637490) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 13724936103172250566740) (lf 93469494558756) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 12013707411) (lf 981891931620196380) (lf 12013707411) (lf 12013707411)) (node (lf 1098981675520901284) (lf 9298023804341949300790) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 104576584825608357357961290) (lf 6272559592575707807752) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 68727732084797) (lf 120957688315946) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 3959660571) (lf 16644595832) (lf 3959660571) (lf 3959660571)) (node (lf 1548349) (lf 747672311309844488) (lf 1548349) (lf 1548349)) (node (lf 1925315) (lf 7453376393276635529224) (lf 1925315) (lf 1925315)) (node (lf 3187075) (lf 8117504242315940200504) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2617319431) (lf 3195205) (lf 2617319431) (lf 2617319431)) (node (lf 10805780625) (lf 954848888546983964) (lf 10805780625) (lf 10805780625)) (node (lf 981897982089117834) (lf 945846088077295652) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7584210991) (lf 9003001976861882023948) (lf 7584210991) (lf 7584210991))) (node (node (lf 1171471) (lf 3416479) (lf 1171471) (lf 1171471)) (node (lf 1433647) (lf 1135023662652096552) (lf 1433647) (lf 1433647)) (node (lf 46734814781461) (lf 936852082962071612) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986667575) (lf 7674692301558441803812) (lf 7986667575) (lf 7986667575))) (node (node (lf 10182981046451145187332) (lf 105564055535660) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 135802102669463) (lf 138550948364346) (lf 135802102669463) (lf 135802102669463)) (node (lf 1126020317460381850) (lf 6936714436824497684488) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 141304224719037) (lf 107764756545596) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 33537051025429) (lf 83572547584016) (lf 33537051025429) (lf 33537051025429)) (node (lf 139100906021021) (lf 945830694914506760) (lf 139100906021021) (lf 139100906021021)) (node (lf 2007269) (lf 6936642381429482881036) (lf 2007269) (lf 2007269)) (node (lf 3522833) (lf 7748542345840383574084) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13745036271621) (lf 3211601) (lf 13745036271621) (lf 13745036271621)) (node (lf 10773348923201055662114) (lf 9150449837458353291292) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 61028331806791) (lf 990896932791222314) (lf 61028331806791) (lf 61028331806791)) (node (lf 1657395039200723024) (lf 111060607123476) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 13892968591) (lf 819744752043212816) (lf 13892968591) (lf 13892968591)) (node (lf 11289920813158002606098) (lf 963872580610506796) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 14832803989) (lf 945864786217418822) (lf 14832803989) (lf 14832803989)) (node (lf 13872528070710259515448) (lf 9002947946860493013028) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 5838921751) (lf 13087653934) (lf 5838921751) (lf 5838921751)) (node (lf 66524816023593) (lf 117661971955796) (lf 66524816023593) (lf 66524816023593)) (node (lf 121510733455517) (lf 6789167505832317108232) (lf 121510733455517) (lf 121510733455517)) (node (lf 974943) (lf 127556637229126) (lf 974943) (lf 974943))) (node (node (lf 121508719730843) (lf 105562780467216) (lf 121508719730843) (lf 121508719730843)) (node (lf 11806208975238779568160) (lf 860288693293219852) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15638257831) (lf 91268860657676) (lf 15638257831) (lf 15638257831)) (node (lf 3490079) (lf 8117513259410799607882) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 155655) (lf 3309861) (lf 9003002014245277368400) (lf 155655)) (node (lf 103914386137229) (lf 131951059927056) (lf 103914386137229) (lf 103914386137229)) (node (lf 869299194305118368) (lf 891817738975625228) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15503777959) (lf 97865930522636) (lf 15503777959) (lf 15503777959))) (node (node (lf 9740061028098481635332) (lf 3342675) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1368103) (lf 131951865233436) (lf 1368103) (lf 1368103)) (node (lf 131405666967695) (lf 13154902084) (lf 131405666967695) (lf 131405666967695)) (node (lf 16175145169) (lf 134150351650836) (lf 16175145169) (lf 16175145169))) (node (node (lf 44531361882121) (lf 954870333050617872) (lf 44531361882121) (lf 44531361882121)) (node (lf 12550824083) (lf 1080969471201902636) (lf 12550824083) (lf 12550824083)) (node (lf 134705007206549) (lf 1098987173548294214) (lf 134705007206549) (lf 134705007206549)) (node (lf 16712130745) (lf 9003001990056021557284) (lf 16712130745) (lf 16712130745))) (node (node (lf 12282159251) (lf 878304194132918326) (lf 12282159251) (lf 12282159251)) (node (lf 12953526455) (lf 119861129461846) (lf 12953526455) (lf 12953526455)) (node (lf 139103053717661) (lf 8560054936911655288840) (lf 139103053717661) (lf 139103053717661)) (node (lf 2105583) (lf 115462680232016) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1597587) (lf 3522863) (lf 1597587) (lf 1597587)) (node (lf 778267) (lf 927825091356885016) (lf 778267) (lf 778267)) (node (lf 125358554259650) (lf 765693306889125908) (lf 125358554259650) (lf 125358554259650)) (node (lf 136355080093924) (lf 7748461250260765179916) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 5033385995) (lf 3309923) (lf 5033385995) (lf 5033385995)) (node (lf 22542605918217) (lf 837769590141796392) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027448465) (lf 16375513183) (lf 14027448465) (lf 14027448465)) (node (lf 16846315699) (lf 8117513229723985657876) (lf 16846315699) (lf 16846315699))) (node (node (lf 936836693155233932) (lf 107212853051420) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 12685090981) (lf 105564793733166) (lf 12685090981) (lf 12685090981)) (node (lf 2040023) (lf 6124949611188743929864) (lf 2040023) (lf 2040023)) (node (lf 16980599027) (lf 9002893904764476096550) (lf 16980599027) (lf 16980599027))) (node (node (lf 12416393367) (lf 1116999922857476160) (lf 12416393367) (lf 12416393367)) (node (lf 103916399583387) (lf 105015977697340) (lf 103916399583387) (lf 103916399583387)) (node (lf 106994141370981130044981282) (lf 7748461248061741924360) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249050873) (lf 8117414170323392626744) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 13221568645) (lf 3277117) (lf 13221568645) (lf 13221568645)) (node (lf 855771900466610318) (lf 117657945423896) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 1035941177349128326) (lf 990873288258060308) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16980517099) (lf 8560181039900245147660) (lf 16980517099) (lf 16980517099))) (node (node (lf 3020038157) (lf 3252619) (lf 3020038157) (lf 3020038157)) (node (lf 837765199679471754) (lf 14227767336) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 133605092909203) (lf 909832140437930040) (lf 133605092909203) (lf 133605092909203)) (node (lf 16980582645) (lf 108862657576996) (lf 16980582645) (lf 16980582645))) (node (node (lf 14161240211) (lf 107214866432040) (lf 14161240211) (lf 14161240211)) (node (lf 1499191) (lf 131953610063926) (lf 1499191) (lf 1499191)) (node (lf 121510733439131) (lf 7305577260705321746440) (lf 121510733439131) (lf 121510733439131)) (node (lf 114852675792889672658288700) (lf 120958225186866) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10537361547) (lf 981897981551394894) (lf 10537361547) (lf 10537361547)) (node (lf 68723570860077) (lf 860288693024784392) (lf 68723570860077) (lf 68723570860077)) (node (lf 1876069) (lf 7748569334452799012872) (lf 1876069) (lf 1876069)) (node (lf 3350935) (lf 9003002001051137835064) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208302727) (lf 3211591) (lf 11208302727) (lf 11208302727)) (node (lf 1581217) (lf 10469343260) (lf 1581217) (lf 1581217)) (node (lf 6241787979) (lf 882796792805621798) (lf 6241787979) (lf 6241787979)) (node (lf 16175194319) (lf 7674584206371291693076) (lf 16175194319) (lf 16175194319))) (node (node (lf 3154239499) (lf 3383707) (lf 3154239499) (lf 3154239499)) (node (lf 96218744414351) (lf 11677319212) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327135043605) (lf 909834883244310596) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880279) (lf 8117450188125295378468) (lf 16577880279) (lf 16577880279))) (node (node (lf 10537345173) (lf 116559171977260) (lf 10537345173) (lf 10537345173)) (node (lf 9076653869361651925142) (lf 131954281152576) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8389369947) (lf 8560027915313891016712) (lf 8389369947) (lf 8389369947)) (node (lf 16980549821) (lf 120958896275516) (lf 16980549821) (lf 16980549821))) (node (node (lf 51129237020685) (lf 79167790317584) (lf 51129237020685) (lf 51129237020685)) (node (lf 1135012671898730652) (lf 1098983321566609416) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 15369543845) (lf 9002677717688710758412) (lf 15369543845) (lf 15369543845)) (node (lf 3326229) (lf 8117513256112264724548) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1138821) (lf 3326247) (lf 9003056064037875679324) (lf 1138821)) (node (lf 6936696433977169445004) (lf 83565836828696) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1153027620231119008) (lf 936825694683004940) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 66528037642281) (lf 108861046964236) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 84122371432581) (lf 3473751) (lf 84122371432581) (lf 84122371432581)) (node (lf 56627600613383) (lf 9298275991627431346204) (lf 56627600613383) (lf 56627600613383)) (node (lf 1071971074416656582) (lf 13557555274) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 1990771) (lf 8117396136133673811988) (lf 1990771) (lf 1990771))) (node (node (lf 10035389081661512728584) (lf 878301993096364056) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 133603213598867) (lf 14362001452) (lf 133603213598867) (lf 133603213598867)) (node (lf 12618104422856248672278) (lf 1044946171204460618) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 136905641238713) (lf 103365233573926) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14429905047) (lf 954870335600754742) (lf 14429905047) (lf 14429905047)) (node (lf 12953526425) (lf 131956025983066) (lf 12953526425) (lf 12953526425)) (node (lf 778319) (lf 103363220307976) (lf 778319) (lf 778319)) (node (lf 2056383) (lf 120960372670546) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1409359877) (lf 3277107) (lf 1409359877) (lf 1409359877)) (node (lf 778255) (lf 95667712540696) (lf 778255) (lf 778255)) (node (lf 1026937276495052932) (lf 801722103908155412) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 8255266891) (lf 7231970430594467725324) (lf 8255266891) (lf 8255266891))) (node (node (lf 11476770955) (lf 3309929) (lf 11476770955) (lf 11476770955)) (node (lf 57727112241161) (lf 963870381587218472) (lf 57727112241161) (lf 57727112241161)) (node (lf 1728595) (lf 891817741525762098) (lf 1728595) (lf 1728595)) (node (lf 68727597867123) (lf 9003001981259928535060) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1812111379) (lf 837759151358033948) (lf 1812111379) (lf 1812111379)) (node (lf 16443187365) (lf 136351119769646) (lf 16443187365) (lf 16443187365)) (node (lf 1745049) (lf 7231754255613330292744) (lf 1745049) (lf 1745049)) (node (lf 16846315739) (lf 9003056034351061729318) (lf 16846315739) (lf 16846315739))) (node (node (lf 12416393365) (lf 14362894422) (lf 12416393365) (lf 12416393365)) (node (lf 138001260109995) (lf 120959097626716) (lf 138001260109995) (lf 138001260109995)) (node (lf 1876163) (lf 8117414143935113560072) (lf 1876163) (lf 1876163)) (node (lf 17249018097) (lf 7748515317645549535288) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 11074183301) (lf 3408193) (lf 11074183301) (lf 11074183301)) (node (lf 2214797329) (lf 138548666662936) (lf 2214797329) (lf 2214797329)) (node (lf 7181295691) (lf 860288694903832612) (lf 7181295691) (lf 7181295691)) (node (lf 16108044516) (lf 8117477196528920117260) (lf 16108044516) (lf 16108044516))) (node (node (lf 86321394720901) (lf 3449251) (lf 86321394720901) (lf 86321394720901)) (node (lf 8633913991695749628042) (lf 16643981352) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8929206032956583854226) (lf 990896933730746424) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16980549861) (lf 120957285662756) (lf 16980549861) (lf 16980549861))) (node (node (lf 15944596496403) (lf 548904) (lf 15944596496403) (lf 15944596496403)) (node (lf 65424633159703) (lf 105565599039546) (lf 65424633159703) (lf 65424633159703)) (node (lf 120410684874907) (lf 8117233999950018412552) (lf 120410684874907) (lf 120410684874907)) (node (lf 139105067245789) (lf 108863999754296) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14698111123) (lf 1080981569252753494) (lf 14698111123) (lf 14698111123)) (node (lf 68723839311901) (lf 882780300131205128) (lf 68723839311901) (lf 68723839311901)) (node (lf 7852564549) (lf 9002956938666584981512) (lf 7852564549) (lf 7852564549)) (node (lf 3293449) (lf 9002893916859104002108) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11208417415) (lf 3195211) (lf 11208417415) (lf 11208417415)) (node (lf 417827) (lf 7084369465202851627036) (lf 417827) (lf 417827)) (node (lf 6241738765) (lf 11409285162) (lf 6241738765) (lf 6241738765)) (node (lf 16040911055) (lf 9002749779680795328532) (lf 16040911055) (lf 16040911055))) (node (node (lf 9731956871) (lf 1597475) (lf 9731956871) (lf 9731956871)) (node (lf 1071961176664260774) (lf 12214255660) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14295916693) (lf 990899682979577924) (lf 14295916693) (lf 14295916693)) (node (lf 16577650871) (lf 7674755351953225105444) (lf 16577650871) (lf 16577650871))) (node (node (lf 14295474325) (lf 119859854393388) (lf 14295474325) (lf 14295474325)) (node (lf 35737953558569) (lf 9150539929242110165056) (lf 35737953558569) (lf 35737953558569)) (node (lf 6241820701) (lf 6567788562548890320904) (lf 6241820701) (lf 6241820701)) (node (lf 1056891) (lf 114362363281476) (lf 1056891) (lf 1056891))) (node (node (lf 85837127663781805736280076) (lf 1134986279256391696) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 516151) (lf 860277698176778252) (lf 516151) (lf 516151)) (node (lf 7047274567) (lf 7231862344203410636812) (lf 7047274567) (lf 7047274567)) (node (lf 3375389) (lf 9003002007648207601732) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1138823) (lf 3375405) (lf 1138823) (lf 1138823)) (node (lf 8117414155484147122316) (lf 954846689523728408) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 614467) (lf 990896930777956364) (lf 614467) (lf 614467)) (node (lf 13282196222757368004648) (lf 120955675049996) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 83572078723204) (lf 3391835) (lf 83572078723204) (lf 83572078723204)) (node (lf 88859811084653856798556166) (lf 105557411594280) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1071970524325265550) (lf 13959422032) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 7718199347) (lf 7453367392674450538516) (lf 7718199347) (lf 7718199347))) (node (node (lf 114908697059465) (lf 13087473688) (lf 114908697059465) (lf 114908697059465)) (node (lf 12416606357) (lf 16912449580) (lf 12416606357) (lf 12416606357)) (node (lf 14430134423) (lf 990907379560972370) (lf 14430134423) (lf 14430134423)) (node (lf 16712016057) (lf 6936777503711955402790) (lf 16712016057) (lf 16712016057))) (node (node (lf 18143619751945) (lf 12483584058) (lf 18143619751945) (lf 18143619751945)) (node (lf 1116998273120780440) (lf 138554572243056) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 2105553) (lf 120955406614536) (lf 2105553) (lf 2105553)) (node (lf 1153058960071049406) (lf 134155988795496) (lf 1153058960071049406) (lf 1153058960071049406)))) (node (node (node (lf 2483134469) (lf 3424567) (lf 2483134469) (lf 2483134469)) (node (lf 1319055) (lf 7822239225953552613400) (lf 1319055) (lf 1319055)) (node (lf 12027664488512300269574) (lf 882786897200971796) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 2056427) (lf 9002857861673805905932) (lf 2056427) (lf 2056427))) (node (node (lf 11476885643) (lf 3441009) (lf 11476885643) (lf 11476885643)) (node (lf 57728185999369) (lf 954865381221548072) (lf 57728185999369) (lf 57728185999369)) (node (lf 102158438020456222141603906) (lf 945860937054306354) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 13724936103172250681428) (lf 6936723459416915230756) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 5570453523) (lf 927848736091652124) (lf 5570453523) (lf 5570453523)) (node (lf 16443220117) (lf 105565330604086) (lf 16443220117) (lf 16443220117)) (node (lf 1794139) (lf 8559919828922833928200) (lf 1794139) (lf 1794139)) (node (lf 16846119099) (lf 108863060230186) (lf 16846119099) (lf 16846119099))) (node (node (lf 12416393353) (lf 16107044931) (lf 12416393353) (lf 12416393353)) (node (lf 9224227824150620029082) (lf 666607518017028104) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1892547) (lf 7748515291257270468616) (lf 1892547) (lf 1892547)) (node (lf 17248952513) (lf 8117459206319666413624) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1105927) (lf 3522881) (lf 1105927) (lf 1105927)) (node (lf 10805813393) (lf 837755296490520604) (lf 10805813393) (lf 10805813393)) (node (lf 129207314800843) (lf 891802892548751396) (lf 129207314800843) (lf 129207314800843)) (node (lf 1957999) (lf 9002947933666353479692) (lf 1957999) (lf 1957999))) (node (node (lf 85771571798154) (lf 3219847) (lf 85771571798154) (lf 85771571798154)) (node (lf 33538124849165) (lf 981901273039798312) (lf 33538124849165) (lf 33538124849165)) (node (lf 64327672045651) (lf 882810542942093372) (lf 64327672045651) (lf 64327672045651)) (node (lf 8121147479) (lf 8117396144929766834212) (lf 8121147479) (lf 8121147479))) (node (node (lf 10182981046451145187346) (lf 107214061027372) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 135802102669491) (lf 117660227125306) (lf 135802102669491) (lf 135802102669491)) (node (lf 990912328639266970) (lf 6272631650169745866760) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 139105067049149) (lf 120958627840056) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 8043618171440365453450) (lf 1117024659922944112) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12953559227) (lf 909801897895477256) (lf 12953559227) (lf 12953559227)) (node (lf 16443580645) (lf 6272559594774731063308) (lf 16443580645) (lf 16443580645)) (node (lf 3440913) (lf 9003002003250161090620) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1122313) (lf 3408207) (lf 1122313) (lf 1122313)) (node (lf 1466531) (lf 9150422815860589019164) (lf 1466531) (lf 1466531)) (node (lf 6241689613) (lf 891817740988891178) (lf 6241689613) (lf 6241689613)) (node (lf 1974385) (lf 101165002326036) (lf 1974385) (lf 1974385))) (node (node (lf 13892706443) (lf 107212047712272) (lf 13892706443) (lf 13892706443)) (node (lf 63225878470707) (lf 864793387331960876) (lf 63225878470707) (lf 63225878470707)) (node (lf 134704470319253) (lf 1098986074036666436) (lf 134704470319253) (lf 134704470319253)) (node (lf 66528440295481) (lf 7748569349845961801764) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 3691192343) (lf 878301994572759086) (lf 3691192343) (lf 3691192343)) (node (lf 66524279136297) (lf 131955220676686) (lf 66524279136297) (lf 66524279136297)) (node (lf 16980353243) (lf 9002758780282980319240) (lf 16980353243) (lf 16980353243)) (node (lf 1007727) (lf 134153572876356) (lf 1007727) (lf 1007727))) (node (node (lf 121506572230805) (lf 1116971880478507024) (lf 121506572230805) (lf 121506572230805)) (node (lf 1564855) (lf 12818939916) (lf 1564855) (lf 1564855)) (node (lf 16040927463) (lf 8117306059743079727116) (lf 16040927463) (lf 16040927463)) (node (lf 3522845) (lf 7748569370736682729546) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1204363) (lf 3408175) (lf 1204363) (lf 1204363)) (node (lf 270351) (lf 819738698689380376) (lf 270351) (lf 270351)) (node (lf 1663171) (lf 1098983321835044876) (lf 1663171) (lf 1663171)) (node (lf 136905372803301) (lf 6936804511016068513804) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 2885787659) (lf 3514795) (lf 2885787659) (lf 2885787659)) (node (lf 1035923583015338118) (lf 138546786959400) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 62127843434513) (lf 14764728412) (lf 62127843434513) (lf 62127843434513)) (node (lf 16443662515) (lf 9002893894868871446548) (lf 16443662515) (lf 16443662515))) (node (node (lf 114909770817673) (lf 1080953530968047640) (lf 114909770817673) (lf 114909770817673)) (node (lf 16443220147) (lf 981902372551442476) (lf 16443220147) (lf 16443220147)) (node (lf 1108003719927611542) (lf 1044956066809110620) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8389615723) (lf 7231970444888118886438) (lf 8389615723) (lf 8389615723))) (node (node (lf 101715094462613) (lf 1080966176089964602) (lf 101715094462613) (lf 101715094462613)) (node (lf 67623924949035) (lf 105014367084580) (lf 67623924949035) (lf 67623924949035)) (node (lf 843877) (lf 8117369107938839773192) (lf 843877) (lf 843877)) (node (lf 8658067521) (lf 8560136024794692288562) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 4630814725) (lf 3359035) (lf 4630814725) (lf 4630814725)) (node (lf 1564827) (lf 105563317338136) (lf 1564827) (lf 1564827)) (node (lf 127008023109831) (lf 909808494965243924) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040943787) (lf 7748515293456293724172) (lf 16040943787) (lf 16040943787))) (node (node (lf 24740957888523) (lf 3178869) (lf 24740957888523) (lf 24740957888523)) (node (lf 90068884532267570048622626) (lf 954868679756480552) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 102158438020456222074355730) (lf 882810542673657912) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 139104933028083) (lf 97867541135396) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14161191059) (lf 1080971123422527516) (lf 14161191059) (lf 14161191059)) (node (lf 1098981675520901268) (lf 113261912113206) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 104576584825608357357961242) (lf 81372987424776) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 70926889558077) (lf 127554758180906) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 6107144219) (lf 16912769148) (lf 6107144219) (lf 6107144219)) (node (lf 35738222026797) (lf 860280996443275272) (lf 35738222026797) (lf 35738222026797)) (node (lf 1925283) (lf 8117459179931387346952) (lf 1925283) (lf 1925283)) (node (lf 3219847) (lf 8560226100085774745656) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4764803079) (lf 3260741) (lf 4764803079) (lf 4764803079)) (node (lf 12953329817) (lf 963856087935942684) (lf 12953329817) (lf 12953329817)) (node (lf 1053955576127045770) (lf 990882084351082532) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7449960527) (lf 9003056020057410568204) (lf 7449960527) (lf 7449960527))) (node (node (lf 1140973579) (lf 3441021) (lf 1140973579) (lf 1140973579)) (node (lf 25841409253391) (lf 1135024762163740712) (lf 25841409253391) (lf 25841409253391)) (node (lf 64327135158293) (lf 990895278490615868) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712130803) (lf 8117414159328276348964) (lf 16712130803) (lf 16712130803))) (node (node (lf 86321931657363) (lf 1335340) (lf 86321931657363) (lf 86321931657363)) (node (lf 135801968418983) (lf 113262583201856) (lf 135801968418983) (lf 135801968418983)) (node (lf 1810525) (lf 7453223270889304653832) (lf 1810525) (lf 1810525)) (node (lf 17249050845) (lf 108864268189756) (lf 17249050845) (lf 17249050845))) (node (node (lf 51129237069845) (lf 7822104113566684741648) (lf 51129237069845) (lf 51129237069845)) (node (lf 12953559197) (lf 990896930509520904) (lf 12953559197) (lf 12953559197)) (node (lf 1876165) (lf 7231790286609372577804) (lf 1876165) (lf 1876165)) (node (lf 3178773) (lf 8117477227315245695044) (lf 3178773) (lf 3178773)))) (node (node (node (lf 22541666164741) (lf 3162451) (lf 22541666164741) (lf 22541666164741)) (node (lf 88255274378863047984037892) (lf 113260167282716) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 100949364644900102929465358) (lf 12819251250) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175194345) (lf 114359142055956) (lf 16175194345) (lf 16175194345))) (node (node (lf 7600842263877932630150) (lf 837759150552727568) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11289920815357025861650) (lf 1080966172666970156) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 16443416773) (lf 945864779774967878) (lf 16443416773) (lf 16443416773)) (node (lf 13872528070710259417144) (lf 8117513238520078680100) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10268893331) (lf 927848737299611694) (lf 10268893331) (lf 10268893331)) (node (lf 66524816023577) (lf 119860995244116) (lf 66524816023577) (lf 66524816023577)) (node (lf 139103053766813) (lf 6936741458422261956616) (lf 139103053766813) (lf 139103053766813)) (node (lf 909407) (lf 114362765934666) (lf 909407) (lf 909407))) (node (node (lf 88521223348365) (lf 113259361976336) (lf 88521223348365) (lf 88521223348365)) (node (lf 11806492703664705601592) (lf 860290892316508172) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16040911047) (lf 6789149493632830849036) (lf 16040911047) (lf 16040911047)) (node (lf 3522847) (lf 9003002010946742485066) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 155659) (lf 3326245) (lf 8560280157574954451026) (lf 155659)) (node (lf 121506572181645) (lf 136349106503696) (lf 121506572181645) (lf 121506572181645)) (node (lf 1153027620231151800) (lf 891789698409218060) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 9076870068535266164902) (lf 101164465455116) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9740061028098951421958) (lf 3359063) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 30239724216359) (lf 136349911810076) (lf 30239724216359) (lf 30239724216359)) (node (lf 113813078204559) (lf 13154115652) (lf 113813078204559) (lf 113813078204559)) (node (lf 17248952529) (lf 8560090972305744085012) (lf 17248952529) (lf 17248952529))) (node (node (lf 10035172900632860393480) (lf 734172511369134104) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 16308986035) (lf 1116998268757737516) (lf 16308986035) (lf 16308986035)) (node (lf 134704470204565) (lf 936859779543466058) (lf 134704470204565) (lf 134704470204565)) (node (lf 141303956283625) (lf 9003056033251550101540) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14429642899) (lf 878307492667850806) (lf 14429642899) (lf 14429642899)) (node (lf 12416639129) (lf 131955757547606) (lf 12416639129) (lf 12416639129)) (node (lf 1135028616763703452) (lf 9002776794681489833992) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 2105535) (lf 120960238452816) (lf 2105535) (lf 2105535)))) (node (node (node (lf 7158066364012550996100) (lf 3162419) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 188431) (lf 981868287690637336) (lf 188431) (lf 188431)) (node (lf 116561454579844) (lf 12819005460) (lf 116561454579844) (lf 116561454579844)) (node (lf 136355549880550) (lf 8117396131735627300876) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 5033517067) (lf 3342691) (lf 5033517067) (lf 5033517067)) (node (lf 57727112241189) (lf 864791188308672552) (lf 57727112241189) (lf 57727112241189)) (node (lf 132505178595473) (lf 860290894866645042) (lf 132505178595473) (lf 132505178595473)) (node (lf 16309182643) (lf 8560235087493820203028) (lf 16309182643) (lf 16309182643))) (node (node (lf 936836693155233928) (lf 878297595318222876) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 12685090965) (lf 9298023799943902789678) (lf 12685090965) (lf 12685090965)) (node (lf 1761433) (lf 76974940848136) (lf 1761433) (lf 1761433)) (node (lf 16980599019) (lf 9002920926362240368678) (lf 16980599019) (lf 16980599019))) (node (node (lf 10805780629) (lf 13826023502) (lf 10805780629) (lf 10805780629)) (node (lf 138001394393259) (lf 107764958093380) (lf 138001394393259) (lf 138001394393259)) (node (lf 1892581) (lf 8117396129536604045320) (lf 1892581) (lf 1892581)) (node (lf 17249050865) (lf 9002857885863061717048) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 10000375941) (lf 3326269) (lf 10000375941) (lf 10000375941)) (node (lf 2214830105) (lf 119856968712216) (lf 2214830105) (lf 2214830105)) (node (lf 1035945575395639430) (lf 1044916484390510612) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16980517093) (lf 9002902897670079692812) (lf 16980517093) (lf 16980517093))) (node (node (lf 3020136461) (lf 3375481) (lf 3020136461) (lf 3020136461)) (node (lf 1053944579064422562) (lf 14362001448) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 8929206034056162730178) (lf 936853738202202168) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16712114405) (lf 111061680865316) (lf 16712114405) (lf 16712114405))) (node (node (lf 14161436819) (lf 105564055535656) (lf 14161436819) (lf 14161436819)) (node (lf 31339772796967) (lf 136351656640566) (lf 31339772796967) (lf 31339772796967)) (node (lf 138003542139083) (lf 7453151213295266594824) (lf 138003542139083) (lf 138003542139083)) (node (lf 14020102025499227422780) (lf 127555295051826) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 12550643867) (lf 1080977173353726030) (lf 12550643867) (lf 12550643867)) (node (lf 68723570860061) (lf 828737104602660872) (lf 68723570860061) (lf 68723570860061)) (node (lf 7852597349) (lf 8560226073697495678984) (lf 7852597349) (lf 7852597349)) (node (lf 3178761) (lf 7453367414664683094076) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13355786375) (lf 3260743) (lf 13355786375) (lf 13355786375)) (node (lf 303139) (lf 954848888547016732) (lf 303139) (lf 303139)) (node (lf 5436432397) (lf 936839988334166054) (lf 5436432397) (lf 5436432397)) (node (lf 16175194287) (lf 7748371182666264117268) (lf 16175194287) (lf 16175194287))) (node (node (lf 3154239495) (lf 3408255) (lf 3154239495) (lf 3154239495)) (node (lf 131403384971431) (lf 1116988373152940076) (lf 131403384971431) (lf 131403384971431)) (node (lf 14832804051) (lf 936856481008582724) (lf 14832804051) (lf 14832804051)) (node (lf 16577880247) (lf 8560172045895129923620) (lf 16577880247) (lf 16577880247))) (node (node (lf 10268876933) (lf 116561319460908) (lf 10268876933) (lf 10268876933)) (node (lf 9076653869361651826838) (lf 136352327729216) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6241869853) (lf 9002749773083725561864) (lf 6241869853) (lf 6241869853)) (node (lf 139104664395965) (lf 127555966140476) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 51131384569877) (lf 9664004112) (lf 51131384569877) (lf 51131384569877)) (node (lf 1564735) (lf 1098953083654496264) (lf 1564735) (lf 1564735)) (node (lf 1892455) (lf 90169349013516) (lf 1892455) (lf 1892455)) (node (lf 3375385) (lf 8560235113882099269700) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1204357) (lf 3162411) (lf 1204357) (lf 1204357)) (node (lf 8117288054694580748428) (lf 819738698689347608) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1597507) (lf 945860934504169484) (lf 1597507) (lf 1597507)) (node (lf 13282196226605860044900) (lf 111060070252556) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 684626317392527492) (lf 3490135) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 30239724199943) (lf 95660598984744) (lf 30239724199943) (lf 30239724199943)) (node (lf 936862535504150670) (lf 13556768842) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 7852679251) (lf 9002839851673342902292) (lf 7852679251) (lf 7852679251))) (node (node (lf 10035389081661512712200) (lf 837759151089598488) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 8929061901273685835922) (lf 14630469676) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12618104422856248573974) (lf 945870277333106768) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712114361) (lf 108862791794726) (lf 16712114361) (lf 16712114361))) (node (node (lf 7896026202252887867526) (lf 1080963977066709046) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 16711688377) (lf 136354072559706) (lf 16711688377) (lf 16711688377)) (node (lf 1810641) (lf 107761266884616) (lf 1810641) (lf 1810641)) (node (lf 2023663) (lf 134154512400466) (lf 2023663) (lf 2023663)))) (node (node (node (lf 2483101701) (lf 3309875) (lf 2483101701) (lf 2483101701)) (node (lf 86441664369572614215221262) (lf 6863008534118911098904) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1630279) (lf 828743701672427540) (lf 1630279) (lf 1630279)) (node (lf 8255266859) (lf 7453331359479384997900) (lf 8255266859) (lf 8255266859))) (node (node (lf 13624254603) (lf 3342697) (lf 13624254603) (lf 13624254603)) (node (lf 31338833158153) (lf 1116992771199516712) (lf 31338833158153) (lf 31338833158153)) (node (lf 50033618231379) (lf 909832140035276850) (lf 50033618231379) (lf 50033618231379)) (node (lf 66528306159701) (lf 9003056024455457079316) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 3422724115) (lf 864780749122306076) (lf 3422724115) (lf 3422724115)) (node (lf 16443187349) (lf 7084387493895012302902) (lf 16443187349) (lf 16443187349)) (node (lf 16711852185) (lf 7453115184498247565320) (lf 16711852185) (lf 16711852185)) (node (lf 16846315707) (lf 101166478721066) (lf 16846315707) (lf 16846315707))) (node (node (lf 101715631349897) (lf 14631329882) (lf 101715631349897) (lf 101715631349897)) (node (lf 138001260109979) (lf 860264503768612872) (lf 138001260109979) (lf 138001260109979)) (node (lf 1876131) (lf 8560136001704948105224) (lf 1876131) (lf 1876131)) (node (lf 2105593) (lf 8117450199120411656248) (lf 2105593) (lf 2105593)))) (node (node (node (lf 13221666949) (lf 3440961) (lf 13221666949) (lf 13221666949)) (node (lf 4362346521) (lf 7896134288639582126104) (lf 4362346521) (lf 4362346521)) (node (lf 5302214667) (lf 828752497765449764) (lf 5302214667) (lf 5302214667)) (node (lf 16913400042) (lf 9002920912068589207564) (lf 16913400042) (lf 16913400042))) (node (node (lf 702640716170477700) (lf 3506553) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 33538124898341) (lf 16912449576) (lf 33538124898341) (lf 33538124898341)) (node (lf 8929206034056095482002) (lf 990893079467360312) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980549845) (lf 127554355527716) (lf 16980549845) (lf 16980549845))) (node (node (lf 46730922074131) (lf 1597480) (lf 46730922074131) (lf 46730922074131)) (node (lf 93696104730989123407855638) (lf 7822284280641524072506) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138003407855771) (lf 8559955857719852957704) (lf 138003407855771) (lf 138003407855771)) (node (lf 139105067245757) (lf 111063023042616) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 12550627467) (lf 1080981571400237142) (lf 12550627467) (lf 12550627467)) (node (lf 68723570745373) (lf 891817738707189768) (lf 68723570745373) (lf 68723570745373)) (node (lf 7852564517) (lf 9003001974662858768392) (lf 7852564517) (lf 7852564517)) (node (lf 3326217) (lf 7748542341442337062972) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13355901063) (lf 3260747) (lf 13355901063) (lf 13355901063)) (node (lf 1351843) (lf 9150404801462079504412) (lf 1351843) (lf 1351843)) (node (lf 6241787973) (lf 846770194809847850) (lf 6241787973) (lf 6241787973)) (node (lf 16040911023) (lf 6936723450620822208532) (lf 16040911023) (lf 16040911023))) (node (node (lf 11745239183) (lf 734172510832263184) (lf 11745239183) (lf 11745239183)) (node (lf 1071961176664260750) (lf 954863182198259756) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 121510330785989) (lf 990899676537126980) (lf 121510330785989) (lf 121510330785989)) (node (lf 9150697582724241866934) (lf 8117477209723059650596) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 7822122132367603810436) (lf 131952334995500) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 35737953558553) (lf 116562057658446) (lf 35737953558553) (lf 35737953558553)) (node (lf 68725718556701) (lf 6789149491433807593480) (lf 68725718556701) (lf 68725718556701)) (node (lf 1056879) (lf 115461874925636) (lf 1056879) (lf 1056879))) (node (node (lf 85837127663780156267462668) (lf 864770297587662864) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 516143) (lf 738667311078342668) (lf 516143) (lf 516143)) (node (lf 7047274535) (lf 7453223273088327909388) (lf 7047274535) (lf 7047274535)) (node (lf 3391773) (lf 9003056050843736145988) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1204359) (lf 3391789) (lf 1204359) (lf 1204359)) (node (lf 8117414157133615890572) (lf 1116976278524985368) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 680003) (lf 990868890211549196) (lf 680003) (lf 680003)) (node (lf 13282196226605860044840) (lf 127552744914956) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 83572548509830) (lf 3490139) (lf 83572548509830) (lf 83572548509830)) (node (lf 88859811120682653817520134) (lf 360488) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1712209) (lf 14094426194) (lf 1712209) (lf 1712209)) (node (lf 16577896691) (lf 7748515297854340235284) (lf 16577896691) (lf 16577896691))) (node (node (lf 88520417976457) (lf 927848735823216664) (lf 88520417976457) (lf 88520417976457)) (node (lf 16443187379) (lf 954876376337989676) (lf 16443187379) (lf 16443187379)) (node (lf 16577650887) (lf 990907373118521426) (lf 16577650887) (lf 16577650887)) (node (lf 9445854497302812360888) (lf 7231952430489609371686) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 31337759285257) (lf 13087752250) (lf 31337759285257) (lf 31337759285257)) (node (lf 1531963) (lf 138555109113976) (lf 1531963) (lf 1531963)) (node (lf 1712289) (lf 127552476479496) (lf 1712289) (lf 1712289)) (node (lf 2105473) (lf 8117396152626348228658) (lf 2105473) (lf 2105473)))) (node (node (node (lf 4630618117) (lf 3522871) (lf 4630618117) (lf 4630618117)) (node (lf 1564833) (lf 9150404799263056248856) (lf 1564833) (lf 1564833)) (node (lf 12027736546106338197510) (lf 891817739512496148) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1925323) (lf 7305793435686459179020) (lf 1925323) (lf 1925323))) (node (node (lf 13624369291) (lf 3457393) (lf 13624369291) (lf 13624369291)) (node (lf 32438747504683) (lf 1116994970222805032) (lf 32438747504683) (lf 32438747504683)) (node (lf 102157552558725185994768402) (lf 990896933328093234) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 13724918087124272316500) (lf 8117315080136474017828) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10134659219) (lf 954870333855924252) (lf 10134659219) (lf 10134659219)) (node (lf 16443023509) (lf 7822284278442500816950) (lf 16443023509) (lf 16443023509)) (node (lf 51133398278219) (lf 9002641686692668473352) (lf 51133398278219) (lf 51133398278219)) (node (lf 9298289549712696230074) (lf 111062083518506) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 6789122479188201341064) (lf 16107724912) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 9224227824150619963546) (lf 860277697908342792) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1892515) (lf 8117450172732132589576) (lf 1892515) (lf 1892515)) (node (lf 2105537) (lf 7674755362948341383224) (lf 2105537) (lf 2105537)))) (node (node (node (lf 1006706695) (lf 3547567) (lf 1006706695) (lf 1006706695)) (node (lf 12953329821) (lf 864776894657396764) (lf 12953329821) (lf 12953329821)) (node (lf 120410416439435) (lf 909817291058266148) (lf 120410416439435) (lf 120410416439435)) (node (lf 7584211051) (lf 9002956940865608237068) (lf 7584211051) (lf 7584211051))) (node (node (lf 85771370446980) (lf 3375485) (lf 85771370446980) (lf 85771370446980)) (node (lf 1351112876580225036) (lf 1080980466318344232) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 51132995624981) (lf 882808887433527356) (lf 51132995624981) (lf 51132995624981)) (node (lf 8121147447) (lf 8560118002699601379364) (lf 8121147447) (lf 8121147447))) (node (node (lf 10182981044251920580612) (lf 100066497314860) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 101717107859607) (lf 131953878499386) (lf 101717107859607) (lf 101717107859607)) (node (lf 1126020867820241050) (lf 90169080578056) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 17249050869) (lf 127555697705016) (lf 17249050869) (lf 17249050869))) (node (node (lf 1286173) (lf 5756068777307456864272) (lf 1286173) (lf 1286173)) (node (lf 12685107357) (lf 936823495659749384) (lf 12685107357) (lf 12685107357)) (node (lf 15638241477) (lf 81373255860236) (lf 15638241477) (lf 15638241477)) (node (lf 3457297) (lf 9003056046445689634876) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13745036271623) (lf 3457359) (lf 13745036271623) (lf 13745036271623)) (node (lf 1351717) (lf 105563585773596) (lf 1351717) (lf 1351717)) (node (lf 1695823) (lf 936842187357421610) (lf 1695823) (lf 1695823)) (node (lf 13577380161132323209296) (lf 103364025614356) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 11745222791) (lf 89619861700624) (lf 11745222791) (lf 11745222791)) (node (lf 11289668611578869858322) (lf 12482723884) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 14832804037) (lf 909835982755938374) (lf 14832804037) (lf 14832804037)) (node (lf 70926621122665) (lf 8117504231320823922724) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 5838675991) (lf 878304193596047406) (lf 5838675991) (lf 5838675991)) (node (lf 66524279136281) (lf 136353267253326) (lf 66524279136281) (lf 66524279136281)) (node (lf 14832853149) (lf 93467615510536) (lf 14832853149) (lf 14832853149)) (node (lf 1007711) (lf 114362497499206) (lf 1007711) (lf 1007711))) (node (node (lf 103914386186381) (lf 95667175669776) (lf 103914386186381) (lf 103914386186381)) (node (lf 1564847) (lf 9396019212) (lf 1564847) (lf 1564847)) (node (lf 16577798375) (lf 8560027917512914272268) (lf 16577798375) (lf 16577798375)) (node (lf 3359007) (lf 8117504252211544850506) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1335435) (lf 3440943) (lf 1335435) (lf 1335435)) (node (lf 778273) (lf 837753097467297816) (lf 778273) (lf 778273)) (node (lf 1728707) (lf 738671709124853780) (lf 1728707) (lf 1728707)) (node (lf 1117024664621465828) (lf 7231952416195958210572) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 5033271307) (lf 3162467) (lf 5033271307) (lf 5033271307)) (node (lf 1035927981061849222) (lf 11677319208) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7583965201) (lf 15570821224) (lf 7583965201) (lf 7583965201)) (node (lf 16577880275) (lf 8117459186528457113620) (lf 16577880275) (lf 16577880275))) (node (node (lf 720655664502898824) (lf 1116999920173121560) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 12013838485) (lf 1135024762163740716) (lf 12013838485) (lf 12013838485)) (node (lf 1761493) (lf 1098999268176199772) (lf 1761493) (lf 1761493)) (node (lf 8389615707) (lf 8560136018197622521894) (lf 8389615707) (lf 8389615707))) (node (node (lf 10268893333) (lf 1116994973108994106) (lf 10268893333) (lf 10268893333)) (node (lf 94905178124558541550665754) (lf 1564767) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 942181) (lf 9002812823478508863496) (lf 942181) (lf 942181)) (node (lf 8658034801) (lf 7231970454783723536440) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 9463472261) (lf 3391803) (lf 9463472261) (lf 9463472261)) (node (lf 1237135) (lf 9150449835259330035736) (lf 1237135) (lf 1237135)) (node (lf 118211393151111) (lf 936830092729516052) (lf 118211393151111) (lf 118211393151111)) (node (lf 16846250187) (lf 8117450174931155845132) (lf 16846250187) (lf 16846250187))) (node (node (lf 1946263563) (lf 3277173) (lf 1946263563) (lf 1946263563)) (node (lf 90068884478223274941366282) (lf 1116998268757737512) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 133605361361107) (lf 882806688410271800) (lf 133605361361107) (lf 133605361361107)) (node (lf 16712114419) (lf 101166076067876) (lf 16712114419) (lf 16712114419))) (node (node (lf 12013723795) (lf 10939105320) (lf 12013723795) (lf 12013723795)) (node (lf 1098979476094877844) (lf 116560447045686) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 104576584825608357357895706) (lf 6567707497755597504520) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68727329235005) (lf 103366038880306) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 6107127819) (lf 16913031292) (lf 6107127819) (lf 6107127819)) (node (lf 35738222026781) (lf 12818907144) (lf 35738222026781) (lf 35738222026781)) (node (lf 1990851) (lf 9002902895471056437256) (lf 1990851) (lf 1990851)) (node (lf 3285391) (lf 8117513249515194957880) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4765048839) (lf 3293509) (lf 4765048839) (lf 4765048839)) (node (lf 1319065) (lf 1080949679992406044) (lf 1319065) (lf 1319065)) (node (lf 1053962173196812426) (lf 1044940127917113380) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7449731119) (lf 90169885884436) (lf 7449731119) (lf 7449731119))) (node (node (lf 1140973575) (lf 3506557) (lf 1140973575) (lf 1140973575)) (node (lf 11142328850567594852390) (lf 1135039055815114792) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 64327672045637) (lf 891820491177246788) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712130791) (lf 8560136017098110894116) (lf 16712130791) (lf 16712130791))) (node (node (lf 10268876947) (lf 1597484) (lf 10268876947) (lf 10268876947)) (node (lf 135801968320663) (lf 116561118134336) (lf 135801968320663) (lf 135801968320663)) (node (lf 6241869909) (lf 7674584199774221926408) (lf 6241869909) (lf 6241869909)) (node (lf 17249050813) (lf 111063291478076) (lf 17249050813) (lf 17249050813))) (node (node (lf 18143888187405) (lf 702640709391581200) (lf 18143888187405) (lf 18143888187405)) (node (lf 16980123837) (lf 990866691188293640) (lf 16980123837) (lf 16980123837)) (node (lf 1876133) (lf 7748299120674179547148) (lf 1876133) (lf 1876133)) (node (lf 3195157) (lf 8560199085085080240196) (lf 3195157) (lf 3195157)))) (node (node (node (lf 22541666230281) (lf 3195219) (lf 22541666230281) (lf 22541666230281)) (node (lf 10773348921001831055364) (lf 116558702215196) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 114912858300615) (lf 12819300408) (lf 114912858300615) (lf 114912858300615)) (node (lf 16175194321) (lf 115458653700116) (lf 16175194321) (lf 16175194321))) (node (node (lf 1187857) (lf 864780748316999696) (lf 1187857) (lf 1187857)) (node (lf 12550856883) (lf 1116994970222805036) (lf 12550856883) (lf 12550856883)) (node (lf 14295802005) (lf 990900782491205702) (lf 14295802005) (lf 14295802005)) (node (lf 136905775554793) (lf 8560235096289913225252) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10268893319) (lf 954870335063883822) (lf 10268893319) (lf 10268893319)) (node (lf 66524279021593) (lf 131955623329876) (lf 66524279021593) (lf 66524279021593)) (node (lf 16980353237) (lf 7231889363602151653384) (lf 16980353237) (lf 16980353237)) (node (lf 115457138689183988937637950) (lf 115462277578826) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 121506840682645) (lf 116557896908816) (lf 121506840682645) (lf 121506840682645)) (node (lf 96718788228421268288241696) (lf 846753702135431180) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040911015) (lf 6936723446222775697420) (lf 16040911015) (lf 16040911015)) (node (lf 3178789) (lf 9003056054142271029322) (lf 3178789) (lf 3178789)))))))
set_option maxRecDepth 524288 in
private def p28445 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x117222fc41d08bd133620f84cc880f0fc4203440987e21022202c3f10809405620e90148893106c22451138716444a89dc5df2129435613990d4a15b095c856505987ea416289cc04b0851141e0278506a26f199c3455135824e01a414e47e9919a1fa2177c299053e17fc17751338076108a898d0bd0845223e44e888e906b233441a512f84b6049a896c6b7084644ae42f88c0a25304bc51b51278fc62302892c06922360a72891c6030bf61c5a890c6450c8e170a88fc1d101310ba63ca82e90489112603886050891447613a872b0e4a0c3a88dc0f701e6009a211c4110845446600985ad01b1445e2da801b0539444e1fa86e303020d927b2ce811eca078c70a4a33a22628cc509836f155128ce1bc8a32a22b1ca42be876aa22728f459a83731575132e20f84caa2230fdc0779048a21f169c06c510d84960efc885c1bb03d5442626e8fe4a20f139426e8fe6a20b0744881c0eb048944062e986248feb215c3fa50bb83821c8c257853ca013096c0db4fed8e560eca215c04508553f462fd86249f9b198c33085c294630fd40c08360919723344654a1194623f345088371141d3f361be8377154d28c61bf837506f628c2695cd2b1f9a079c0f48d209f9b35340f18d329d2717ec3104d2b9a8234ac0f28dac95ff179485d4a759d5a3fb426d9008946f104401d8157217a108a265c6a70995285e51b8a1694d32bfc53d8a75077a29a25a8ce931fa2136c7e64b399eea3a1426d8f8e8997051c2654aff96a22c1c1df8afe876b0fcc1da4a3f846208e40db4a37946e0de41b78aae946f2afc1b98b38942f28dc50b836d147d43fe87982530472084287ec13d099943ee009801b011d43e687a90f780ca0a7a87ac6030bfe1e5217dc26d05f543ce12981b696a30f0c1e48b50a1e3107c09e84caa1df1cac1da507b8f4e41ea876c7ab081143ae20f84ca946728cc1b68a3ca1d317b402e8615010a439e45687cd91361f32872c04103560252871c367030243860c48094a1bf106c2fc8444a1bb09c42fd829a90d70fc412e83df0811206e435881aa1b7038417143b787e60eda86cc3f30e560eda86bc1c70425435632180b905950bc61fb82f0a1a70fc412b8404a1a3172430a50cf85da4336337866b0b85432e135809d058110363db840ca193172421150c788e611c42338fdca18b362c0828e06a18709ac05382c090bf226c42f50c1826200e426e90530fc2055a3f1c89b0fc522062e78267110221f445888d3100622f413f90bf86fe1ada85ec8610fcb21243f250bb80a203626dbcdc91b9e13646db50b98b6216cc39b50b78b5216ac39b501d8c0a407285ac3f10f6e099420450b38f6e42c6132840aa15f196c1f780e105c142b61f090ab8f56102a854c65b0cf5429e3ce83fea14b098420550a382521f72850d08b0f4a1e5284fc2632111209e05382be8253234c4134123825208d4091509d828e133a1a7c3ed069d426e3e4885aa133176406c50978bb2425602480d8a12702bc22d50918392071422d508f8ca6009c0e18244a11b239440d47ef91b61fba439c86b10e5422e39387250b854226077812685073b2478882a51b250366137828281ab035400680d8853b09c414e5087815e117280ec271203942161f8840ca07b03ec81e5083815e117a25fc72d097e155a840c5d30c6e193283fc0472062009a83ec72303820e7a83dc6610f29085e0778261023d085610a8231042d41e6272812f02b141de2e5827ea0eb17cc02f8438a0e709f4838c08320df20043e4c8d50f9141b63958794a0d70acc13e50698f762162833c7690c9d41962d685a70889418e13382cf05014186067905f83e607f4122505d8402416e08b80ce8f7f1efc45f86b8a0b31bb40c68364a0af1a0c33e8794a0ab13740988158a0a7173c1405051882e1a3c09884baa09f05643f0c8030e0f22c43f046ff8dfe1c1c3ca504d82ee1b540cd86fd20971fac44e88cea093199c17850479066239446340998e52155a04bc0990016025a822c61f20871c0c3888794a083107432180b908b940fe39983b2a06304e409b8244885b00bc0168029207e40c420c85dd085a13fc72f5031a07e40c281ac82711a622f2404c615206a202281fc5df04de00a4141503d8ce2124281dc3f705dd40e63388494901b06041c381b68f8b1f14406486b91ca22ca431c8d310d51eee3dd8862a06f218c81ac8d31151141e20c8506901f234c407486d90ca21b20c1c183048940ce3df8880915717b421b47bd8f7a22aa416c7bf105921963de88649053106427f84269017202c46a8828a06300c40178ec28a0f178428344298832175c21445078a0e10aa175c3f705d540be3cf86faa05b13fc815c4190855231646988089057106421448119056231440850298bde18523ebc8b90fad409e12a80cd041d194e0c3818b004d193e32985a90c9d40960c48185004d130607880ed004e13042ab85550c7e11720bec17f02fa009a205c3f10815408e39490218392155a086c0e10219407e2e9868aa03b01c414f422b8456088c39083a10e8e20f447288d688030fa4200501b8182041a80cc2330472084a80bd0171f5e11ac7dc501788da11d47d45015838a072422f427d84ce09f2809c06900da0912808c04b0859403e8079011005600bc6e95011a01e34e401a8d20a01f00b401980391a45) (ReplayFast.packedGroup 6 0xadc1155207883e10742aa520581f60bc2901c1c7042148060e68244a3ff1edc2cd51fd8f021e148fdc559047612428c0c1bb0e4246040f651f980b617bc3fd51f791c21d128fac1bd0a79451e07d9146a3e709648d751c787e6471a8f8c041219e009a8f7c23b024d47b60228426a3d71fa44278402a3d3090c24851e7839215dc10940db81b61f0a8f2c8490a7d478e20081ed23c31fcc42951dfa332108a8b7c7a922dd42963da90a4a3bb163c6ca508f819a423a8edc14b033147660e181c5004d475e0e58244a3ab05d40cd50ab84c242aa8d1c3bd23451fe63eb87f890eb225443a51d3916619ea8e8c79d0796468a8e7ce151c1611a470751cd856e3cc28e5c6e50f294726225865f08f9471e39783b50d431a843ca51c584ae470e3da840aa38318548dfc7bd100146f68de847508da3daa8decf7108d63e028ddc7b90ffe0a028dcc0e10cb642ea8dbc1bb077e07b28dac3cd0f3a10028d9c0e1021546c60dd8721074146be3d9859aa35b18e416351ab8bc240aa8d4c7b50d15469e2008747234b22fc42651a384a203148c251a182c60574013519f856e0e828cbc0c1232d46760258426a3071e8c8c1466b85d60bc433582ca8fab066c3f487d4a337088c8c25199900e21828cbc0e1056e042c85787d3a11a1f4a8cac23f036d464e391844b0a7d46461ff87eb0335463e39a855aa31b096c08f518b83020d928c4c0e12309461e02380d0a30b10048ae810a861b1cbc0e5830d0771460e8b08893917619ea3f6c8930fd946063a388e18fea23828bfc1c10e460e828bec2a5020d45ee0c08366a2f3019414e51778bba10928bac1b5012d45ce8ae8400a2e305dc0cd516f84b2160c2cd516d8cca03c4345901f2286124a8b5c1c90ab145a63028446a2cf08ec09051659092237a474c72111d2196c15b914d9166423441e914d05c108ae39087470456235c84682e0a2c705440f551618496457e3d18400a2bb1f64429515b81de40ea16cc40105b22064428515981de45228abc5d50c49455605780d68edb1db42005153880222ee42a88baa2a31ee442c514f86f20fea3f5c7eb10a5453611183a0a297433c04951498cce40ea8a3c6712075451632f82e2a28717e4312512d8bae1092892d03310b943e61568ecea1c722fc3a3440d87e2103286dc2572109433e030806304891fee3e087faa193097484250c1845e229285dc10b0cf61f6c45d4817902e0b62853c665092541ee00a808ea0f3173489650778cca1a2a831c4d91cf1418633382ec91bb23743f4819a898303ac26042e987ee0ba282ec04720c10bbe13882eea0a70fd4871501b87ee433a50bc27121f123ae138912491d31e6c85448e78492406a472c5892175238e01890c891b71c9c83d48d987de436a46aca11142d234e1f490a6919b099c86048278c62209a455c413115522e601c9052913b173c831489b84ce41da44bc03f20b9215e01d907885ef09b417b427984ce09e2201c3e908050b861f782e0857b09ac15e42c184d60b0215fc26b057d114e20a84528867104c2194439882610e21a8c3ed06a10a5e1348296852709a4149429584d20a52171c3ef05c50b7e1f782de84ff099c13f427b84ce09ea140c26705010bf613682fc85f309b417c43ff87d20ffa1fec3e907f90fee1f483fa8973105c25c4435882610d221bc413086d10ee209843a896b105c25a44bd882e12f225bc417096d14fe2c4853e88fb163423e453b8b1214ea3fbc8570fed215642b8854906f215c41b482590ae20923edc8570fb508be44e822e8fe722743f94849913a225a3ecc89d0fb11fae44e87ea8013212400448479092211a403c849100d1f3e42487ce9063212441847c191361f023e8c89b0fa1220e44d8882916f22e445b4877917221da410c8b91041206645c88189117233444548bf91b6236244ac8db112920fe46d883e902f236c40b48a391ca228a3e1c8e50f85224e4728892910f2394443483d91ca20f2419c8e5106522c645888be908b22c4422483b916220ea43dc8d510f520e646a8838913f234c44f47b991a61ee243ec8d310f91dfe475877e914f239c3bf48a591d21dfa451c8e30efd169645185a4914322842d2489f913e16923fec8a70b491fee45285a4845f1fec11747f98ff208ba3fbc7fd045d1f0e3fb822e80131f0c00447c18f8200223dcc7b900110e7e1f5839e87430fac1d0453d8b1214f2286c58b0a19143e2c5850e8977105c25d4fed87e63fb2215c419085543b61f890ec881b099420650f784e243da808c419202143be1f990eea1fb107c87e486b871a21aa861c6312185424620e9090a1271074849509d8d4e4272841c41d210545060339064a0fb0fac83e5087883a421a83ac41320e941261fb9048a27f012c415502d8bae40b281fc3f3207d408e2be90229053013c41442ed87ee0bb2162c27305890b2613982c8858f09cc163513d883a4042213c419084d109620c842488c31074230445b883a116a22cc41d08b10d8e1fa836286cf0fd41b3436987ea0da2263c41f098d0ee61f983b887670fcc1d943b187e60ec214fc271053d0a6e138829a854309c415042cb84e60b2a267c41f099d132620f84c8853309c414c44478836111a1b0c3f506c10d961fa8364861f09d418742cd84e60b32222c41b0889110620d84408887106c221445d883a)) (q (ReplayFast.packedGroup 6 0x5c929929f03220cec104816e9787434430986f91982333402e84370932163c6634bbd989200f45d7827f10021ef41fa83f7259e2efc03282a10b4e16c46548612975f00f4208826707e60fd41fb82b305320a6c93692d7259e002c00a85a70b622f0c1668691177a2ebc3ff87bb113e18c45e74baf87e60fdc1668bbd113a0a045e482d10ca22ebc1f180d699bf4af46424ca98cea193213dcc6318920fd41fb827b09a232a401e842310c2201c13f82b3053649b42d385b117ca1b3c3284ca9a57a318c67a85db0d9e2ecc159926d17952ece63192b7257a337c2f68bb310021ef43098bdd8cea193a5d9c3f507ee09fc01792e7179509ee63192bd18922ecc65488af100e09fc13d803d007233d46199293066a31c41678cd497670fd41fb83f105620acc14d926d25ae2f145f285a70b662f2c5e1832f072a1b445d981910ec604bc5ee84e1146d32a663192bd256e341466f85ed0c26318c95e8c4919ea176c33a92d50d861d8c3b28cd50c9a4adc66f841304ce1e341f9823d07ea0fdc2d886370c720a84671855918e2015400b8065014e0b3c266830f179609ec6748ca9005e1ffc975c1350f714b562ed86d10b721922682cc6318924adc01e827f100a200c42f884508464c1c682929318ea4bac61b8323066a4b546568cd919fe0e64167856d0ad60f4a975c5db09b6138467d8cff0d364baa983c5ed0c2619d463183f507ee4c1614d93038b4e4c062d8864ca5ff0fcc1fa92fd82760c3a97dc11925f301040d58090a5ef412c0cc52f5a152206c46c52f38a1606b42994b4b86da2d2a978c637210d4b562ed92d4a5df06ac103816ea5ab0fd41fb876325aa1b42976c5db25d71d8c36852e98d2222c435b52e780ca0a84972c5b10ca14b8e2a084c6a25313948945281807a4a0413f52e180ba021296fcbe50df22f1296ec039032e0abc92852db8d3604f427a90eaa37f46fc308528190021ef494052d9a3be09fa96bc3f307ea0fdc14c8017061e4b562d9829aa5a701740cb8084a5a3136c8ef4bd38016034a5e7d2b707ea0fdc14c829b24da015400a85b1179e2f4c22e847711554b3e95b83f507ee179c2f682a100ca2f3a966c3f307ee4b2e32180b905994b26017889aa57b318c95e83f707ea169c14d52c78b62117295ecc63257a20aa962c5cb2382226a961c5cf04fd4b06837827ca57f0e7c86152bd87ea0fdc0058298a5771ffc40287b90fc602fc0ac52b9910620123e0c7c110094ade1fa83f7256b181403882a0a51700e40cb928aa56716c400a82a0a56318dc84144338bda10ca957c54121054ab628892ab80ce111a954c5e108494a9e3b4820b07c91d9e10583f307e21d9c1f2529783ae4a5a281c5e10a054a9627b8426a54706b41ca4a21832e2882950c69b0da1140e2819010a53f0fcc1fa929d828e1a9c187529b8c6e192294cc5d724e54a5e39c83e4a05b175c8084a39809e40b2412c8250efd28ae253812694430fcc1fb83f1147228ac15b8a20a51b0fcc1fb928ca52b01442f2902aa5270fcc1fb91aca5231a44097929105f620bc09487e3117a055c1be86b6a5230dc41b7928ea17f1a44097929105f620bc09487e3117a42fc0ab529186e60dd4947c157224e1ada946c0ad05894a2e0ab87e111354a262f6928780ba10e2942c03902ae4a0e3f0827ea50317b4868527f8a2243c293ec51124f717e422352798d2a04d425c442b8bc213f4215527785021adc93ac8b1100549ce022882aa4e31a4435b526f8d3643f2936c3f507ee49ae0328298a14f129c853526987d61c84451518584a246128ccd19904f9499e139827105d91316262851ca4cb12bc225855f1ff51a8635286a0a4c71c843a343098612052434d833ea4c300e413c525f818609240f6525d8bc244fa92dc7b304c612a42cd5259846a124292bc6390c91495636a81770a1d494e01782af0b9e4946042906f04fd493e0e987350aad493607580ed004d492e0e281c3249302340458026a48f4574201522f83761c841cf51ff84ca47fa8c0c6db02f60d4210bc26107e203bc10b9181245d49160bb86d50a1922de2b888b6a4870bcc3558340a4830abc767523f8ba2108a8c0d181081548d66c58f5705663afa8c0c217015a48d245bc3c723011de646588b70dfa1de433b507f815a09cc83f523d86ee05d436b8350a477063428e52378daa1bea86bc1450282091210bc2170f6a102e918864e85cf084c86b81c50595085e13080ef042e48dc205908507aa0e341c282e705e2019487b85b10596003404a42e781de0b9c3359239801a005404a5237a0760bac3c2866f210a0e1487b5235a14a0f54919c639059548c61ef90aaa45f40ec1758785081642141ee838505de48b6005801501ad48ae0e383d7041948a63ce871f0aca469a913c3f3038e0912912c5770b35488e0e383b6a4431e043978733203e170a90fc67101f6124a90ec2d11891486e7608e0905a23cc290cc3bd056e45fa90bc3a1080220fc4264819815a205631c82c885af196c1de82b705ae205440c908d10a20b8410e915ea42b0adc1de82d7102a2064846885105c21dbc200521384a242bc3d1908d1096100a8e9c0c11bcd18a645191d28c4f189c2d386288ff31fe40855211807e033a907c05b052d48163389204a41b1904165520b8e3e1d1a0c2c18506c1482626785088457) (ReplayFast.packedGroup 6 0xa2465147fb8f420ffc55b86fa851304bc099869105120a9c1528c9f19b22efa1f3c3f307e24a9a051c0a319090e6e2e7869104fe0bec149c1290ffd0a2e14587ff04fe167c2ce82fb10160a4a145c8c502522ef2144c0390b9e0a2c13f40a38146312413d828917e90aee3e1884a85130a2461384e109ca0aec1058c9a85770fcc1f883e50eca328a15cc24b23c50a261448cec85170fcc1f8880510061f8c4588159252e1ae2144cc7d0ba200f40998ca9184e0eec14483e719450a2609785d1007a1044099826907e60fdc348839b117209fc577828905160a1c59182b905761fea1cdc691025e1ffc402880302521f8c45882fb05fa215c0ab86b90d6e0d1c1a5839b048e15c43cc81ed0dfa232c3f848458ba232b21f3c3e702660fcc1f8884515de0d1c194876507ca082c2348ccc95df0fcc1fa83f716622c8415b8aee908b0fcc1f8876507ca082c2348cb687cf0f4c6578c3b025e174401e813307e60fc43b283e50652075c662815905464a0a1e9c76507cd0b3609a82cc85eb174401e8280859b1a5425d40a39902312413d80a318022fe45f4803d0ba204bc55a82810ffe2014401880702521f8c422833906820b3417e868d0e1e176c97686d1182a1ce40f383d2859b04bc148815909b613846078d1b18290a461cc8bf1025e10441fa83f707e2079c1e383bf182a1d8c59d8b2705ea0a3e099826907e60fdc148828f0ffa1ee4315809b05992ad6167929317e1028e624827b190a0ce41a08c7d156a028c61343e78bb60af631b8650814700f42e88cf5100621143ff8129101e04cc09784e11a3e0b3c1cc82f705fa168c34682bd05820b7405185db0e1e1b441b5873907a607841f387631759347e94684e109b6347a84dc70f25d9347e63c8c7b1a37176c34d87630e1e1b4267ac281059e33b255acab519db4a346354ab582660fcc1fa83f707322cc45918287156933a63d086fb08062ade42a88d087cf04cc1f38349050e08bc42983f307e22ac455b8cd58f42100a65ec537097531c6097803b02ae428c17d47c58f8a2182619c5f92559283e0cb8a0e977b0a4c2d082fa919f1b3c1f2427b84f6233c6244bb3832e28da467d13b17e909ee94f813304ee233c2cf85c504f617442e78c0119d233d418b831d06461a749468cbd19aa30cc63882a300722ecc16792610ffe201443e87e31a36134426b8ced0ec62ef268dc4b902ae0564285819103ce33b438584f90a65331e01e8cc704fd341600e800f01a533fe00a80d299f7003c00e80d0998f331c0994ce3854a09fa5f2c05b054a4942467cbe5184e233c642929f19c633c626d8c9699c704cc01e82a325b12ece0958bb299bf007406b4bd98b1e0492467cc8517ca2f644674cd987ea0fc40da87150729233e6138bf5119e328c18b8c7e919f00f494f8cd90502325c5cf88ce99b34a346358c7f059e0c4464048cf8d1e13740988417026609a41f387ff100a200c43e87e3116212e425d905502ae1adc35c86d502ee1c7c2b481bd048e1e6437e904d119e016c424822f0f72028429f4be5990a0c54099803d17ca230c403827f198f0a8c63f4be5a5fe16ac2dc868d06464a7c5f28c0f183a136463ac6b90e7219425f2c31b25fe04ec191929f17ca31d46518c810d1a1ae439f80471936081c27d81ab02dd31d602384d118ea346c26992ef1a3d31d6268804709b2137c9778d1497cb0c54191929f17ca328c26c8c9697cb00f496c813305460a945e24bd9a53e04cc15385ef190a00f463a832325fe04ec34685b90b560c5418d889b0ffe20144018801118a1f3442f88b10f7a331c5f28bd900b6020c14a808521a2184c24f824d0f3e46e25f2c047026617bc3c687870846184c2688675035605bc103876b0c912f665ec8be525be136435b4cc7981e30745fd84d919831be435b4c7598ea309a656c03d026632a615391df113531d6642803d02660a9c44d929f25a2325a628c05d18a1318e04190e70c25314623c843698132fc49668c08986f17b43094bcf80ca4be25e5c69b21d52f262ea84fd20552f0e09890550d7215a425d413398c60fd41fb90dd02652ef638586d0976704c41f983f5253e0c3c34e8d1a975f18dc5d4c5d30d0a193243bc0310846426c0414837807a4b62099cc63106e04ca433c4eb21d51efe3df8866906f0fd41fb829900160fd41fb910f0535195e1f983f507ee0b1c95982c48c5f1f349704133a57a04cc13dc27b0b961724628427b99e2174462f4133993e318c62487870f2204cc378862f0e2e176c36286571766195c1fa83f704f6179c14d46af8b62192232bc2b1056649b45e2462f98c64af431786f107ea0fdc936829b0bce195c13d82b30e1e2f9213dc03d04f5195e1fb8c6307ea0a6c2d3926d257a33d45e586c505662eca317c6f107ea0fdc936829b0bce18bc5e582b323824b22317c03d175e09ee13f88010f7a4342099cc631892099c13d8cdf082200f45d7827f0ffe201440087bb02521f3442f87bd177a238c26884e509be13645e18bc921a2184c37986f70d5e227c32b813300ba4b8421b84390106126422680e3248a11f41a8c877111904ce1b58c63256e0f9c5d49293186e31d418a83270c5e32b466c877f073220dc17e82f902660d425e4d2b70bda32225e1c6ab256e0fd41fb8bc30bce17b41508cc1186e33fc67d800b00aa))) (q (q (ReplayFast.packedGroup 6 0x13c2134b3b8b9600d41404b318562226a3fec68f0ffa4152593c04b25492ad634886b891bb169c97248cd8bba44fa460c5cd146d22e62ee888389ee1092440c8cb0df91ff689386b88d2705b410845f187c61daa2d2d13f023d168e22184410016169c415453f883e4272287c63708b114162b8849f018609243cd83cd2336478a1c9c73503a60eda16ec79d0e3e469a15fd1bd239d0a366eb8e7b08d639e212ec25d072642120efc07122d105e61ec90ee82e71e9c83640e7a1ae219a05ec23122cd00268bb80e7001202f40288045009e34e4098868f09a200a400681791aba117c29a84bb110a1f940b9417980a201143494173a0aa07940bc40bd81ce1a3c8bb84d10052099c2e780bd02e6233c0ef82f3051a0b4445c87ff100a200c407887d0fc622c425d90550d721adc0ec81e50f321c7c3a388df11ae212441e92bf0a7d0a360ef8029017a039c8bb84d102e6002434785dd00960114027800d05ba0a343f19055057e0b2c1d184f71a550a362e788c118e9077e01480bd01ce173c8bb84d102e6002434785dd008a00340ef82d1051a0b762e7868f03ca056432887e30e72230435c428d89a20a3415f82cb072e0bf409488bd18e9077e01485cf09a2233c133868f008a22e446687ff100a200c462812910fa1f8c45884bb0972415435c86b70b1205dc0ef81d903ca1c7c3cc86d5051a0bf417d83eb06ee41340cd87e7106620f444387c3114646048d8850f05ba17c4153843180be0a52146c4f71b3905ce022804f1a7902f60278045026234f2004d177008a013c31b80090262351c23684f71a9900268bb80e70c6e1a3c268804500a2013c014800b001234e46a382670b9e027c0b987ff017905ce2d8862b082e21f444f87b90972142c2188882817b0a0416886391a7500268bb8637008a014455a80e70b9e45dc004826d0c561a3c2688029082e05cc45c88cd0ffe2014401812910fa227c3f188b105f612e482a86b90d6e0ddc05e81df0f3217b4826417385a2011431c8d7680131344022805100522cc459d85cf119e05cc403800911720b4431c8d7c82e72cec2e78051008a2cc42d8862b0d1e13442ee8029082e221446187fd09721adc37880bd0bda10c495d88b905a2189431c8d84817b002c2d8850b088e18dc0228dbb08da168a004c0291676173c26888cf00a20114598862b0d1e105c3f2880720aa055c45c827f03be079416880bd001205cc14685a5116240cc35c86b709761c7c3cc837f11ba1d1a146c5b10bba0114005828d11022c9c31c8d790a0a35a2593cda7164e35ea440c68f09a20114014800b110212e42858431088e168a59dc051008a18dc55a4b3184ce09ac31c8d54956b3574349c46d02f1168e27b8dbc857f13dc6c1417989ee358a073c045180a370c0288d6704ce013c6a8813117c62f9c8bb84d10bba00a4008800d0832105c256863708be14d4604880f10fa12ec16684b70b46167c3468d9f119e170c6d88b3b1662361c04e90cb057e1ee40738bfd02f2374455a88050fc605640ef81d9045e210c3494c09a2ee01140278d51026200a43ee84d118120562602c04522ee11b460246938d261a541cf4c0983ca301627b8dce97fb17ec2fc8d7500be36fa598c2d11b0e18e459848cf85aa233a5f8cbf102b12fee1d190d497e312ec5dec87d0fb9220e2238d44905f220c4174bad85aa0a0259dc639164e493c1654b3187460b2a593c76915e12c8e0f1905496431ca42a94af18c721942577c6390c992ad62e58280919f078c8278280908b18dc22e482d8c86117a064c0770191204e0d981a50489202e15992c8886f17b402e84368ecf17b4628450586a60a7a278c5ef241d0f9e2f6861487a722143f2815685f31bb491d42c18b52169c23f84450527005422e4291806a00bc696428f826a0bf41498280851300e41cc812f0582204c407882d0ffe0bf42cf8280800f2fe4003833517f9001e1978ab5007a174414087ff101e04a4144800717e223140998bfb068e0a8c14782fb0b421a3434a8297181e017c93f8c04851f09cc0998005026a0a5c60785e70bde107c34d8c190baa18e42e1400782660e640038347065e2fea145c54121f9001e17c82f70b46001c160428989ea14146078c150d2a04d423482fd07323022051cc4904f6028c2688c85007a1744144834105162fe45f48bfd156a04bc14087ff100a201c09487e302b2079c1488c1505fa13c434a8c0e8517320401e85d119ea20143f187ff101e201c145828f251a308c1678399218630ec3c6823d09d613e42ab92b0851f1b3c094841109a20fdc1f8812f02b2079c27c84eb1a2a1a5417e82fb07320f1c1df8c7b051e2c9a145c5d1007a30ac6538cf5100a1f8c42281e715dd0a2664280a3189209ec144833f0ba200f41f3828b0ece310c23483d318750a2e01e880b100a1f8c94683f307e20a2c42281d7119d2bbe27c8cb6908b13440ac813109d632d2405c5d1198d0a2e097803d09a204cc3ff8805025221f43f1815910160d1c151828b05f5202e26884eb09f2332c666856705990a2e34a812f02660a2c17b878d047a0fd427584f90aae345463c8567056e2bc21f3c13317f22fa45fd812f068e0a8c13f87ff02520bec34a84eb181d0a265fa8c49190a028c268827b184e0f9c1448cb7108a32ec237846919622ebc65742898652) (ReplayFast.packedGroup 6 0x4f40b7537b81e2123a440c7a111014de60768072a0e700bc83952298f4248a29bbcb6517260df452453398baa4ce29bac5fd0881473e11991ce8ce7169c3394b4182ee05d45a0534184664d029b9c7a10f462e4a9b8c5d3267119ce2d48672a6df18ec22e536d8f264dae05580a904894da60358444a64f02ac99353678c7a0b229b2c0b504894cce0be9333004d4d8e0b3816501ad4d860f980d6a3df08c48f7533d8cc20b1c16483d9016a4cf29afc04701ae4d7600e816e930f0ddc4c3535b8f420df49a953598b02496a9abc58324b54d562bf925aa67f08cc99f5353879205442b68b1aa5ef223c42946fda5ee1bf24c3c799048e05443589348922324441bb8986a6a34d3492d50df8bea188a823d04721bd4d3e0b380d6a69b1d8c328533382be06da469c24b079a234c55b9332a4ff0f7485948958b1a413439188949637091c93f83fe962f2c5c2258b1aa697054412783cd0ade234c93fc84f10a61fa43f9927ea69305d436b930c897f15e425f5347a12a03640218122a68b0d941b18189053944161d9910507694d0e0e782c8a68308fc093533f847e049299ec6610f160ed41db8275060e0b240108fcc8c9718cc325533b838e0f5c17f83b4a4ff49fc0cc4895912a229a99cc5f50c3d4cde319864ca66b0e148e44ced8cda33b2999c7990d621bea998c0130042035a825d04b19e94cbe0e38178a65b011c0b7532b84ea107c35385c29217242448585c2a653002c00a932783f2035a992c30306c94c8e1c3918aa64300fc04a531f8daa1bf298ec1c9099932de0638cb6a637072410747458d621d1298cc0fd04894c5e05882c890eb413443a904e8ab7156c11c851c91c323840f553158016005412a80d6a6270f2c1be88d2a62304c46565135a2f244d23a4c0c7079e05443a4530f82a207ba2bec57d22d54c3697b86fa8e9315c40f788e10e914c2e0618a64a613007400b80fca60f0bfc82c52ff831a0da28e2c3dd23894bd61c690c8a5df05ec28652e78ed247fa972cc0f01054b7e1ef864ea5b342b432752d78b3608c42ab46778daa19da969c37121bd4b4617f81789acf05d46b345538ab2154c0e690ea8cef1e7c33b520b8aea15628d2c8d3234a482a8f3d1e703f21daa967c5ed2589439e02e90e7186d4b36818818e95c71b5c1bb86fc94372b8c1be8a1aa59317cc21d52bf83a6072c26652bd89ee20a42748eab0262401a95dc19b20961bea95bc18d06cd4ace2748426a54f00f413f5297802e0242945c02f007a35fa407c80f0ffd10c62f98430a5070e3c8e4528184c6047a0f8c895109907be0f7821903e149fe11081eaa4df2d945a2836f14910e8e1d1833ea4a71e848c8525180da0a7a8c8c24f2321483e055920ea49302bc0695241a3ce433a91dc03f23cd48be038829ca40301b49005229849e2202912c06f0a32111a68fce9b1a3e3aba910c7c520d5483e0fb80cea4030d5c14f51e7815607dc06b51e5906a460283dc00d20f5478e589837d160122061ff88279102213a407c80f104d46d68da91cf847e047a873d0e7010547261309084a383082c06a51bda1ae133a8dbc1ab068546d62d485a70f26466c08f8d1501de19ca86fc6d70df922d603390de8cef19dc37e88cb11690bae07782eaa3671c5431351b184aa049a8d3c0ad01a5466e118823b023d464e1db9223039e035a8c4c119007e034a8b4c2550419459e2409086a29f00ec272869120f144ce0338444a24f095408f510f825e32d2882c0b50591130611d84c091bf1e7446f428f8d2a0a3a5d9c5c91765432e3c592209983171c660400784f6001a3fec4d70ff9233e01a88cea14f196c97a50a38b924a02474c3c511d142761289188942f49b450b506d807209fa658c4d7196141ae2e4913282e70fcc0b94b2380662c8a827c0e9239141360e091929ba309448d94dcf849a453a6e1c3c922c130260178c0889e30ab42784291807a0a42262c6e5098936fe1e3922e9b7b13b493f4dbb84b248926d3c24b2369367e12c91e691c71044471482784d6209a6cec043213113d627a926e9b0f03c4853486b8f5621aa6c2c231047604926bec01100263f326bdc54108bd032620a809f01921ee2611c5c9007a308a6bcc5d50e163f426bac5f50bee1e526b3c6d7069d358e2bb91f29abb02b4054903a9aab01bc2214d4d847208cc1074d478bfa11126a2c06b048934e691a8d2d856a4902695c25501da091268fc4df09ca3aaa668c12f1959300609982a705463342003c0071801346e09982a5177d3456078824499eb093c0cc491b84e2106c302908a9233246448d85c293af092c128824f13ad33b633485c2999b166c11882350ab21e2c2484ccb8d3a1b42663c0b70a92117a662c0ad059532f612d91052402492212ec7b104b932ee13184a90249237e2b2871f241648a446f821923c932de12591b6996b1a4417d4cb1826232f2657c8cb0df532b601c904f04fd231e44388c69953178c84a4c758bc631d2653c02d25a531ee2f0901098f30acc2e5928b000a4b7263ac04301b1314626e86b68ffb079c39f87fc988749d413f4c3b8f921f7a615c03902ad308e158827e983316e42d58650982b02b41644c0f8f9e21a259dc2d516750a562f7805b055a0a52604c5cb20d509f62e5827c980b1a541a382fa97fb105c26c88e297cf1724159861497c7)) (q (ReplayFast.packedGroup 6 0xafa9c8c7690ec60d0a9b6cf5126d3381c2388f4aa67b0a9c7855241a2de035a8f3c2630b35438623a846f1c4535f60078017012919ae33586770cce4f4c9b4878f0c8e4f1c8f386c30d8a35f40da93ad21c20e528f3c677036a1e2c920866b0cce191c99e867f23ce36149cf933f0cee49cc33e86630cca44cc9e9936926da1bc49c893a327b14e463c991691a5643929b6c78b0f0a49043b5866b0cfe479c99f86670cc619dc332913327a64da43c78395275e0c0c9aa857527214906335864723ce19dc93986650ed206d491c9062a3cf19dc3c9878b0f0a00fc0888117248206849b6824523ce035a9eccf671eb63b0499490a31eb94f4623784651ed5274e4e789d3095e272a366c01100320252335c66b0d9a4cda9e3c043279d19ae9e3866b27a12f669d193288cd703bc3c587850cd61dac9e3826317b119ae33b866b27af177493953d583361fac1fd53d380ca48d2335d3c70cd64f46319864d270219ca335c0ef0ed20f6433b81b524724f1c335867100ca02548a9c00d20c7211415f4e4988d239222a6c0b70a9a075275ac4dd1c793abe80584db1d5d39b675a91531cd93ad626c84e51ccd2ce675a906316714ca69948f66a79f177c06c53cd88e611d47b653cb9c2a3e1c2388f70a7934f2474284df1cf14f2627184e11ee94f1e33b81b5007e046404a916f24594ca676082a71e19490633b81170f2600fc04a90cf0f161e1492093290ed5490633b803f012a045c3c99240a6d30f7c85246778cee19fc9b453c586e22aaa88fc553108a0074875911ea787092c45d53c186260da29dfca7d09322a129c8c3950a664ebc9c882f8a75b4eb41ca45ff8bfe0a6a552caa5077e294a9decabb159a0dc455453bb95762b341be8a12917722ec9cc53b99b163d5c1568f0aa76f17d42ec8622a76b172c02e9070a75b0c5c1b44d259a6a0aac69251b582a22c6a33bc67704c646d499b412181de04829d3cabb152e0f2452c4b03a2be22ee45d939495f32c0c53383bf15f14e4e88f88449b9b137c2698dcca6d319dc091535f89be41e29a1c26107be43b28efc5dd266d45460be90089daf0bd42e8803d23bd3ae62e68f069d173a2474784d91d152bae1bd837515d53ace1578d6a9b53029c8a84d738262136c51b4d6586860d4c1a04d5989b241e2040c02f010241bc1404d539d6635bc6b28d53055635626b7cd6f05620a8c6b94d6f9ade36a2759ceb3056a0aa41578eb89d673c6c75982ad1dad3c6e15982a51e350a261678288a46b17fc14e4d6f854e35ba8f1c03120f13f06276937c9aa3354427284db1f8135467d984dd1f59352e8f18d431a9613646a851e3a3c6139426d8dcca3c736e426e8db4a2a7136c78050f9854a4ea278fc04709e64df26d7cf1f1b2e36bc6ab4f1f9e3e43e47584f1f85660a947894edfa46a34b66968d970562355a75aceb5167139ee73d8e8108d239e275ac4dd09ca3dba66fc00f19bd36be15982a71ad535c634786b89ab73ad46d78d5b054e35c275acf1f1dbe0ab475a4f1f854a0acc78f4d1f9dc6398426e8ee8902f3c2c6c582a51d7d19de33b8817162f1da492d48178cee19fc3c591ef0cce20649cf9231102d282e7b08f5f08c63d6a40bc67d0cfe191c89f934123de199c40c86330cca421c331913b01fe1e4c3c5826326ae496c9aa920b26d244d49b6876301ae011c58b939327463da46c68ec11e1a171c9d382a520e119de9d993ad266e17742d383e3245a18cc1ec8cc50eca1da41dd92310f0a1954131859b092e129433982eb053e4ed4505867707124d0a33bc0bb1a3e147c40b9153147a2d9c5b0837f0c1a19da40bcb65172629245c38b1113221e841bd86d502ee100c8c88881109a0acc40b4a0b94160e1c0c090089a3f4d7c8f19153147a29dc5af8b6702a2183468f51538f4626448a99394a3c72dfc5b28a8523c62e4a9dacabb1596460c52c53b38bea174c31153b19e7a3d9c1678ecea75f0cec1b48394a6d34d048f781271a2a4da29d6c633275a1b3432653ad8f161e143b5858f04c618cc3c991ef2682427c68a86730c994e861df93a09e333ef478c82ad1b454eae2bf859a941706b40cf816514154ea602d9071805e41c413f53a780ba016c78753a58d4e4e429d1d3a314ee2c041e18b4c8513029c14453a3a7460f241df8af6a74729941de8a70a74306ec15c539f87b20eda9a4c37726914e763c9939ba1ae13229adc011003e035a8f1ca4926b62c42752d1e31445247e486891e9d333a9426c8e98a7331e8c20149119c2e1be470c490d921a0df44885397825e0e6a9cac7a30cf5418e8318e7ea7273dcc2318f82962f3ce47b08f8b1d923df47b68e7d059e139458b534f8ba6193209dc13b02dd0b7e15b82dea6871e143c792638d8a1c5a8b2cfed268643ba505c1b726da4d3a4c8c24f0496282a470c56522c91d1e4708746923f264448f4fb788d63eda1cfc63b09021162110c221073d45963ce83c1209a4594931405f80be0a5a718c0c30ace38c28b1c56f22c548de3618340a2d715dc8b54ab7956e48da9c8c14709994e3e0b290f2a593017c964538d807e02429c5c58123e54e26118859aa5834b0404253878022007c06849a5a6b214ca2adc78b0f1e156a486c91106e224324c8c9a506de26429c2c76325a94e0e2ed8648a703098c07884a502494dfe3d083fea6fb) (ReplayFast.packedGroup 6 0x134424b86f10d6214cc12f859b0f522e2a957c41d0a96130c957542b89ca138c67746fd8ef6087c11487710df950a60788492a833347426f84e319e6311c9aec04f205544962e6912497d72fac2c4858b28322e125f5c0890942125c31b941917d650a422c845f001a02cc4158cf3174e50ac249859326b950ae3c2878b0cca14949e45429a83218dca144beba83218dc2c98beb285302dc22f4beba83218dc22c8beb0a22125ca1482430f26124aa14cbeb0a2a18dc12280b31af530465be8b910d622e3a5f5d4190c6e32942c48beb09f6420c60884d916f94d7628c848704892fae65294190c6e420c5f58c1188e230425f5c4710b9a4d745f554198c6e15d42508650a6bb00ec89252af9aea170a89fc011004605ba82dc00d26b931062fb86e50b852f6e28884e70a8235ec2dc84c688a716242c58b848113114c0444b9d8c6e170a229c45309a245da229c4a1194a114c415804500a245dc27b84e917be317468b880b2572509a229c4a1105632940258453284e11cc608863189d245da229c051009612845ce8885100e202c2398bee8113321c65284a108e211bc2318bf7191e171c31b92b10c9a19440448029224a114c9578c9c88a715d468b4089a2aa02bc843808901a5029e2c68589014e18c42294b9d905644fc9398425176200242748bda89431774250487b802e05ba250c4a1190d21e602394188fab201c40544a1894211bc64e45498b1a162c5b844a188e2128482d8ca50b8a1f5443c84d9224a509c0148031007621fc432843308c6177c2d785ad0b522e745dc8c1f18aa315c0338207015e421c01381370a9121e625087d50b52177c62d92af08c6315a3eac5df17dd128682d8ca508e2118c2e2803d224a16a4a17864f0cea21e4a1580d503ae081c620803d0b1a087c114822d09ca108c430885b0fca201c43d94292846202c25087d5020d50ae2e2803d224a16ac2d48c11181635ec2a0801d09ce133243cc6750b8a00f489285ab0b1a03fc250887910f61eec42d843308461394a1585c5007a44942d4942d191d50be23187690b8a00f489285ab191e50bc6088bff0a8213cc4168beb17e613941678ed6a85f171401e91250b5250b69578c98988330f49578c40a85730445f58dbd180d50a6272815489e713cc87e428b89e60a2a65ac12f068e32d2892c4d908464494a13c5890b161a3c25a505b8ba632822a4c03f2106121c057854920b60912a12c0af004d10ce2c6858b0865508e158906ca8434494a0fc5890b1604c425b541d86fa4c3221ac05d0869506e0b680d6a83308148aa54178d2a0beaa0ac7ab080d504e0218065012532ee2ba91fe968f1ecc8ac84a91976407c84f8d5d168e2bc2416c0b91059500e0389402a823187430d85c28dc31b8438b540f8f6619942cd823509255036008801f01a5502e80982a0a617031498554038c0a11129fbc667216610341c283df07aa2374a00923328054126333904927ee0bb2a04c5b10b5218923f6d04d0fda497a93bc5cf24ed501e559940580fe28eaa01c2ed207603dc14f5401802a03cc14f90488d3f1a8c34f87949dc7135477153ff89b23bf21d3c3a724194ff62ee882aa7f7211482080f320754fe62779176a7ef03cc16553f58bf60a7a9f9c71522854fc634c86970f292ade12887a1156e100a9f7c3cb08014fb612883bd0801451607491448dbb1b7c36e85c2a7d71ec41c790da8d7b1eb489086dd0d7a1c5a9f4c3910c4d0e2e1c5917aa7cf128c33293e58f661a2a9f1c1770daa1e84201884f0fd2222c4658cf5248a137437d53e18f6247223f5c7eb2731022612a84a701e2022409251b1803e117a044c089094e03c46c3866509221e9c34592b10bf24ab48114089894e03c48d8408781120004043522387ae488a65dc0ef19754f7e2eb902a966b2c041bd8b12904f209c59a82b105563ac29eec65911254dd6220937527b718043ca53c99aea187a9dec1df05e219c49ba500b89a6137c8055267a4ce009c88d806505e14eb6008801901253ffe128840090373ffc8068537201519ee32d867b10360b8a412c58d07de197c41282e2a757491c085539f830206da3f0c03904fe1f840a943098b7e17041848026a2e73db47c384e11cf93abe7578fee92bf45cc087495d92ba257c013533da7923dc47c984e51d01485e2708f6e8d5f169c35748279eae4cf475f406b888e01ac248481d904e100a1d0cf711f1a136c740434f8c7e1162110c84f109620d441e8221069d08661de82b70f46196c10c82e1043a088c90b4219903a423441f884b074208648af48938f46224c1fe53718f5a1a2a0adc5d109b604c4942415582b6000c0aa47c18bf2188a13cc7c104f129561e08a5483d307940f48e769563295c56083c715614c962728ed6a3bf19fc8ef4f1f840e3c7a95bc7a927554906395939ea4171ca4905522f8cfa4dc28b3c6e72649359e1bb8d668afb1ca42be4cbd8dda4ada262c605245d061e31d91668193061c262402b805603225a3c03f0232490259acf1305463b3a33bd3bd0cee0dd41bd8b348cef2d1c1b68b668cd719dc9eb866b0cee4f1c3c9878527b619fc08a81190b1e129499b85ad0b5e4eb40d18cbd073e0afa9d6d23927594f6e13191e7275645bc3b4876327220cec0d5804102754f6619c8765067d4ece33e93b2a75f11d47aa53ada6de)))) (q (q (q (ReplayFast.packedGroup 6 0x2242ed92d50da21ecc34c869b25ad152611285488e930894292854883a308942c6858b03a214945b841d18aea15cc0e8443d844a16345b741d1887a02220e6c1d103991d1e01f94248e631d94328469799ba335c2708c3089430c841da44538bb61b42112c453044a022424b87b30f5216448fe84552705114e11287b70d2e12842c484530a4e291c1be8b62880b09842024697844a1edc25080890d561dec2c487710df6234442a8b63043e1dc420144a1844a1ebc2c48b8e845316bc3284225811208a427c858b044a2dec2928089045213e4112858916fa15d421ec5db01121b442dc86508453089424b91e70452147c4ff84970b3608d4114843d0a3e08dc1188225011216245be92071352127c5bf85db0cca1cc2114c453092e479c114858b140108a624b859b0462089412c89bd0b162dec0618089043e1dc42c584eb0132493c5c588b716a90896112849704521bc426884a10d1b166c12f85328943128411485890b1615d45c244a18b1612841148b8a894308a42c58497094236ec540808909a2089437887470da21a5c34d86990d1a332c2c4858b15161e540998bab174204d425e888510620bec17e8347078e2e8c1948ba48cdb0dc446944a181121344954808909a2089437887470da21a5c34c84a10cca1e541218ba7167a4ac42388b9889434b54044448b870a42d21bbc6990d364082112c229092e0ddc6dd822488af1ca42ba8795046e166a112c0890d561ddc112821f0ee2162c5c48a810a621c3c5228151091612845c5857508ad122e3a483bb079a42d45b044898bf24aaa1bbc4530453162424482290a4a2e3a114c66d0a4e122407880890d561dec2c4821f04521dc45238a0306ee4aec03f8ac8891319b4121823509a2022424b848927e21494976859a891314943c7866d047e122c28e80890d36122411d84d124161d1c368466d89a2022424b8525255219b45a184930a2223225a1c4d10112199496a4b3d892e1244545c74718811d262b791f722c519b63a480890cda149c24b8dbb0d561dec10f82290ee215d465d859b23ce08c404c8511281e2cf424f8a8514922a2c5b24b3d93c2276c4fd8a8b82a250723a4c66d0a4a125c3a485750b36479c11880990a22503c5c9849f140d1d2633684971b76022429285270d561dc45438a4b172e1d2458948c98bb61b449f88bab174e136c545466d8b1214945c785250a4e02242c48a4706ee19b23a0c5d50da10dde1b5837706fa2d8c132831d081119b62c48b8f01121aac3bd8777043e08a43b88497261a1bec0a888c9150622fc12c916f0b362e442ae8740887b19b421e849295171a6c34e868d0b12162c0998bab17422e6c09a84bd065e22145d1883118090dde1b5837720b22d0a527c41d0bb62e723a3c5db01111cc6a15879509221b9422a85c2839b0734013472da3c20ffa37ed1b10b850106020937c8b3349cc091455b891a123c3c7823f0a39130e0e9918e811316642c584c30ab614ac39684a101122dea250c4970d521bf2044c55b0f5e125c3968dbb0a6214ac261859901121284652858d0b161cc41188233046a164c13285590aaa50643c4878b09961c542488365149e2a2c5b58b4906de4d2a398c55b0a62130c2c58a450986156c3d784970e5a36ec2cd89bd0aba1d1c398838f077610224dec58b15011d1e2ae84c30b161cc41e68b608e6305443bb8225043e1dc43a3472d8986114a354c7a90d51156e261858b0ab6114c2ba857316f61cb465286b10df91cb62c58b888dfb162c5c5455b898616242c58b850b32125c2ad91fd1999156e2a484c38dfa1494293851f0942125c21284c322de1ea42ad46a98aea4e24905455b8b32022465286a919e648bc2ad46a988de1364238846309ca342c6058c3d1e3e34222adc599011212846798ba719ca119c2328c0319de1d446ba879527924d6c99886e52241130e28f86fd0a4a1664652858d0b12125c608872d098647f495792590b35130e65285250dfa163439685890a3e30442938599092e16442bb92af23d21634652872d092e16642ad89bd0942130c95786a9091a1cc421e85c28e5b2ddc3588b788d53166424b92af091a145c3ca455b883e106c4d3855b0919130e2c684c30dca1cb4354879506064abc59e8b7714822de44c38a7c937b26f435889b88dfb1494293851f0b320224250858d0b12125c5f5859116de2df44d489ab0dfa15d41f892af091a145c21e879528571cb439885c2a55f1284620c6650c952fae29285270a3e022424b91ff0df91666044849717d650b428f91ff0a4e14942cc86fd97021dec10f8771148650bc5af459997d650b428f85270a4a125c8ff94330942109420e8089194a16342c4942b0b321ac437e8a471482293448984550f521ca4620859b245e08dc3ca46fd8dfa0dfc1be8aba8b33147c21285250b1a16245c78b7708aa16642cd87b30f5219222ccc58d0a4a2ddc2c48b8f08aa26e411b859904b24abc543943109b2137c68b54358b9e135439f8d70a86702242508d1d08de11cc679913d183550b65f580890ef6087c3b8858b092e47fca168b7b16c214ac2968b89148a50be1be881ca85b15245f584a1194a162c2688425285650b422bc4d10b12162c24b942f0a661ebc2cd91e704b22e145008a8108ae030c2b68c17230e3112a18c56d19dd50be2988b88a85b) (ReplayFast.packedGroup 6 0x12344e0498d9376036c20d841f131924e6391858907d6106c20e88a3112a22cc4e0867126f625fc82789048ab726ec3cf855d22de26bc391858907d6106c20e841f16a224ac8ed88a5112a212449a88e50ab624e28edc41b083a195432c848d12692d465a89161934239463b490b2928b38ec4a28e5088af0efc3918419083e115a5a8c3bf0aba26bc39180db0b7e106420f876925da458442984578fe621248868457029613745a8510b895e4bba4c6c6d50dae263286dd03707cd3956293816e928b136472a48bd883a107c93240db81b626ea419c3df0ed5161637d86d71315036e06d851f1359036e29680db12290fb645e8d7081b7272406d910b135d036e2c289c923b61f9c3f4884f01b6480c9a187a1049e100a06dd0db01b61e841be840281b7436c41986cf02ee162c285910b004a006c0108419083e43b44d083f10f560f7c2bf8265216a14243b583850e560fb40ea8945167a070406d51db93921b3c0bb85850832107ca0e90db283226841ef857f216a14241b591daa8331b3c20c841f06fa5062a0ec9c90d9e05dc20c841f24064d0ca0cccf5029615fc2845343939248c44d0520386d60df49a189a08f7f171c3df88aaa21715e4a0e45859392161420c841f0d9e506286dc247049a23c2797cf2f1d7e0b4470349858f6a436a4bbc3d7240525161fc90ed12ee0e144c28945050e48f21e3c3c7221524ae20d841f0daa1b5c49552a788c63d3a17ec69505f946ee1c690b4a1870b5476b4ccd893e333215cc0c1057125d62e892a690231b8c1b142fd826a0e6417e8811218512f62c5858909791ec61338035013e46ea2f9c66b22b5101e3d8840680bf17cc02f43ed87da0fbc4ba542d88361074a0b54158836107433284a309192d1e3338b46a1a715d4a0e50b187be1eac85843dd87ba0e34869499786b20a7a261c41d083e265c26189aea1db26849fb93e287c30f7ca0a425784ae0f84876492b92560be449c5425871e42d2a0ec41d083e2c82a0cc16d0a11481e2bb92068ce319c420d841d01f61252a0bc66509193ee620c841b083a107c4d389af0abe112c7fd8fdd09b2136c2578ffd1d4226b4293852505f2247c1978fb8a40f0724903530d8832107498682bea7c716b49c4c5bb0c994d96852864ca61b16b42dd930d24b6193298dc1790e564c66191876aa07303ec81c530d8042004c06949c98b5a16ec328498d931a0be44e4530b8386058410852ffa03a48121d1c3a306854b9e1299226a5af094c98d454b8f2a152c95d52cd8eba1d443ca52c788fe211295dc69f09994abe2fc9100a51f0bfc1b452598f4e2372917c6010dda4aaa905c75311b947f625493e4a3ef03c42538124a3eb150c39b51eb8e9619228f4c54b0a11478631986350f29475e9b59318a32f17448cb453b8cce44c20f8c1f10a75475617291d7246546e686685c30c7240ea8d8c6330c72456a8ccc69b0999465e01e91990845463e131812481e70fdc07980b70489458e3d68224906f18e441b515d87ba434a8abc0f101d61172898c7a70d15332e2ed8ccaa23f076c0968158a1531e0c3c7868a906f48cc16380b105e112762e88836892303c433284a7092111f631c8cc486a31b540bb849d0cb2038c23e83510a19413e24f90a8a097149c0ef50218302494217dc69105f53ede89881549f532a5c4f8807f14453ae637692fe8967017420b87bb0f7212cc9444eb3a61627c2745c5e301b1391e30e86dc9c4720b48a3845a9aa30a7c86e80692075342e160847f1056002c00692c70889220e2eb88828c5f18bc4024cdd8f7610da66bc54109990e2e371838a92bf09441e480c112bd04268ae8108999b092406191b898870dbc8ea4c418422140c1064c3d8b6616ac3124c318d420c3a60bc5ab0c9130462ed864c980b031c15c4c038d1e04c49474bad8b9e2eb25f8c2550421043e09888cf0b3e2fc2084c109043a043a3bcc79f109e1de44284bed87da05d43fb4beb8f3a06f42b482b897574b9c8594ba78f6a101a5d2c7b5239121de2e48876974717fc86e868a90e721cc8274ba1858a2e76058936497370a8c1528d8a97333acc7854b918492465a5c7cd511d152e2e46e86249713093c8f54b85826a505a5b5c78f27a60d9a5aac6f91c8d2d2631b845e9687093c9f14007800e2fb259ed2cd048908a62de82289517291c70f8e2308c63882523ca471f56119c7d44a4788e23eda522c5c91d71237e22588de8c4316dc2d78620940316f42d78648937b16c42d4861e91a71b8c1b248c98f4205dc825931e916f47641064831894647ca309c5ef0c251dee0d580a28eef1c2c8ab461586da0a1c78541e983d2375c0f38e0885f717bc1a382ab0c2a22a44628129052e001417d4749809a426204ec26b013a1ee234cc6850c9d1a5e05691888cdf173c6218d708ac704c426e868f097515860e482590aee08422a4c56111c9115e2b191f4887b03843fc437787ee19bc3ca42259f9a1a2a044c58d011208942c48b7283a317e422040898112147c2a4408983a21d241128089092e10f412c916f1b7607241bb87810ab21b442d490871b3e0cd4107443d83a2125c11280890d321ea439486a90b361074118825f0aae1a6c3bb92a90bb61d9488f88450c6e144c00f80af0b8610f422b86970cc64efc2b68c4503c6305a3bbd05b10891a660e88749092e)) (q (ReplayFast.packedGroup 6 0x3c4515441fa63e231c92a441d8e021c243ca441b8cfe1a1c9f84419a45e45ea207c4e109b63efa1ffc66716d50b8e2e885c91d9d07a60f493d11f02118c7b841e99efa3e1c2348f6c8337004c39787332821043e0f48f648123092c12488fe80fb078c0874079872a0c9485240258ba61922010c24f0fd633d2009c5ad002619d49c4401b8b9a108a009c9b70026253c00d85bb0b6a0a7c04880210836262c4808d872222269c4bd80e90cbe0a1c171881f106a460429289ac802716ec4c58013003603fc04980790b7602446c580210e1e01f4009801b01fe024c0488021004a106420f82510a4a14c429583ff135a26ac5a0819b0db6352c3f3816f110e481c88589ae80fb0e3c4d040798e3616ec44a8079136e00843d691c91342006c2da829f2222253c4c5861512f501e644a801b0b7616d414f802108361c3c38a89b7129e24544c5911100fa01e44bd82871e1e26dc888897b0836361c4d385bb13160a1c4768419081e10e479185c7083910e62dd898b050e0084378841f0b9a10743fa8f28883b0a1c04880210de217b430788a9228a1eec40f91e50871103e01086f1081e106420e841f1e4e3cac7968f25089a113c2f685c90c1e22a4259889e8b7700841c485ba90a321441fd45bb936e1c6c2dd90fb0122362c44ac901129e01fc48a4873874e0cea2ddc71b0036004c04a85bb012200843788419083e3d4c7a58d8b1eb200c43fac68f1ab116ee2d685bb26a11f6e9968b8e8e3b196c43993948e3714c4010409181220ffe0108531122902461b58091129e0de41ff89a08b7f1e94931453d9d92428c7b6447981820adc701423397362e62048c191003616b42da8013012214f488b9119129e0de41b989a10466188c6d7423386d600843d69085046611e44c5453da1da0de44a744c38f161daa23cc6e306cd0ffe9f0802087b71cac3d483db0b064cbc12c81c70ed60c8c10841c18e3a1c6c45040218042272206dc4710985008629e87db07fe036c2df841d083e11e401084710382392c97684c389b2393a0e0c8990a79008620e841908f2107c7ed87db092e45bc29e83ff038226ec06d85bf004a006c010801325da3f8426e8e9502de21ac4d087a112ba130c21e893288f31f6c24b916f21a614f49f1942d07fe036c2df80250832004c20d841f08c6119c44c8e371c7a4bb423c8e43138a13742578ddd1caa270a29ec53d0fb6125c9f180210832004c20e90c722de496c0688e4d08c638fa3edc7db07fe107429e88a5112a1fd445e87631fed22f62c7930c912b106420e841f112a163c7ee84d91ff5225620c841d083e2252452c53d0fb60ffc4dd80db0b7e16b436887f50d6226fa44acfd909b23fd23fac41d1ff2163c7fe47db83821fd44e483ff01b616fc986858311322254976844b12761f6c4b648998b064cc244ad3e3282a160c49a83ff01b616fc97689630fb7031c2c787da8feb14d426147ed8dae0dc437d47db8832107c4a24671a02e389a2c2c7890ed5115e7f58e4108da3f7a21ec1bd0ace0f2460243ff81b626aa1f5c24d269107060e089c884cb183444041eba78e209a0e0d0d327c600841cb802508ae075c0ea89af0ace07ac24b81c10b120fac00d941509520ffc1f893f704ca03f41228171087a413443a889911f225543fa83c324bd10f6481897d0492030c21e43ff8952505406d89a1077e16144d385670896413444c87f5221a052c2c783fe8b0b159c0e089c10fda241222bc4570a7b157498644578a7a115c4d090ad126514f606d89370b064c3222bc9bb0f420fe40f589af03821c8c20d841f1266160c22b889911a219c4472853d02e226b417c8527121a1f6c42787e90b0a137467a89148fb726ec3d0889488af26ec3d083f901b6106c20f88550fb6115c29982f9121a2256201824f122919c62c189bb0f420fe44d787a90836107c44c88d111ca26b417c85270a3a243436987890df61aac2f8455b86fa11ee127939888af0fe424b8419083a107c2938fb9135a19c425284af12f624047fd8fe508d637421ffc419083a107c7ee8ffb09b63a820f5c9af0f52036c0108013083610748b783ff0b36479c11a825f01a2123c0f58937126a23c42af844b09363fda0f5d1ff01b6159c0f589051382030c24d8e5283d726841df8567137616fc2d685bb0b6a07ac22b8919117a245a22bc7a106fa46d21ffc9390ab615748b789af0e4616241f589bb01b6106c20e841f07fe19c487683f90f42115c49e89c703d6112c82689cf13a6212436a8ff11fea11ec452445793760ffc87687a10ce224e42ae916f135e036c2df8b470ed24bb422b893511e2249424d80e32345115e4dd90ed0f42092c1df845710a64dfc1bd894127da23d21ffc55b0aba45bc4d783ff1302249ca0a897d209a22643fa8e51134232dc4aa43ff8ab615748b789af07d626ec1ff893d1256505449a865f112a1e848b043ff9272156c2ae89af137639444d0824b077e26dca0a81eb135a1e84472889910aa10020f5c9a1077e092c4dd87a10382106c20f82f90a4e247c1ff88530fe621240f5904d02a2245a49cc55b0aba45bc4d787230b120fac4dd80db139624dc4c694151382413444c88490fea24e44bf865f10ea229424d87a1120a26843b490a4927343b465b89668ab715744d789bb01b6106c20e879f0ab6263449c86550cb2) (ReplayFast.packedGroup 6 0x174452248ed8b96508a472c4fd255123661289398918f128ca0743a7815a0e9a451c089187d22860448c94912b0224673488781122f5a43ac0891a2521ae0448d1090cf0224633481f811232ca3b7c08919911cce0448c768e47022462c471b8112303237ec0891a0d1bee0448d0e8da7022467c462180260b6c3f5911a8b6b0df4914453986fa494a073c69b01cd122e1578f1a869b0acc9da434b849e4c4a1a4c7a125a50aee7588ebf0552355a06dc3e301331fac13980db069a473439980990452088411480990b7a007c22e857d01b625844b5844b1ebd036e06d86750e65036e06d827504e608a47f682bb2156207a15dc0db01324d5c1144221894645ba06dc0db013208a4a06916f0b061c6a0bdce03059e379a06dc099045242b406d4171893e031485d40db81b605ec0b8894682f7036c13a827304523fb40b88943077a24fa0b8c01904de09c400888271b5e06d404740db84ea08a413786210d8a1c5419d409981b60264476892281b702642d785bd01b605c49b2892e82e309d413982291fda221a06dc27504e608a47f6809901b6221c49740db813223bc13a827304523fb449687eb04e2122c43593ad1252241c46389208133026413a827304523fb400f80112166036c47b88951141036e859827504e608a47f687eb0b82008c2d7801f0b7a00449ad817112b2256c443938112c21174399935524b62594815855d0aea25ac2668763089621d47e380db1f9d05c6114935b216609d41398fed11ca264c44386fa813342cc47c80ff04ea09cc1148fed003e004406783490132240447c85b5037a16243f5824901c209d413982291fda0fbc0b887c3045e088442588231086255c7ff83fb20fa1dbc1a388d882e309d4138817102f6255c75c836112d205dc1c3890882f705d40bd89090a4e25a204cc099120223e407f82290f52007c008834b019e14e42da82bb12ae25ac0ba85750da50aee48085b503760d2c3f588f90492038407f83ef04ea007c1388011019e255c0618e1b1bfe2ffc1a382ba8697026448088f9049203fc13a827304523fb43f5801f04e2004475c80cf06961bf4110858b18de266415b89688dfb08a43d485390b6a25ac4b4857502ee1b4e484871b073916d612487eb01c2030490a4539845209d41398fed06910e7612f859a869708a413a82731fda06ec1a4c6fb12b108863f580e107de09d413887c3045e212c4118fff07f61dbc3d0836b05c220444cf82b712e102663f5890111f20924070822904ea09cc7f683ef04e2088475c8349013226744e681bb0b160e743e1884b06950e7613a82711d7227340b8817706c20e1c48e409984ea09c475c87eb0492038411487a904e63fb41f785c100461e8c8af884b19064234857839d0f8606e40dd899b0e5215d404c88670ed50e763f5865b04ea09c41f7817106d21b4c451839d069b09d413982291fda26521a4c27504e208843f5890111f20924070822904e63fb41f78589037a0d2432d87a322be214c425822f02e20da436988a30e4626521a4c27504e20d241a5cfff07f61e841b5881113a90d2613a827304523fb44ce87eb109620f490c896e84431fac48088f90492038413a827304523fb41f782710dfa16d42c481bd069626744c789d50e461e841b886d71ffe214c110822f06923c321a5c1bd0b1214d43f5824901c209d413982291fda0fbc2e080230cb61e8c8af885310961fcc117908d11b223c41a58983069a05d41a488a3121e3e6c29c852d099a3e621a5c7eb0cb6457c425908d11b242bc41e87a30b1203841f7921920fa0d2c4ab48f1837a157492f45b58dfa240447c824904ea09cc1148fed11e2457c42987f30b6a15742ba899b0376497a2dac7eb049223e48af884b211a42bc114827504e63fb42da899b056e25aa2dac24911f21fac8af884f0f46196c11487a904ea09bc00887290ed6460c24b859b0462097c04c84eb26fa4f641b58989137216d448948f184521ea44c789d513a21e841b886d70e5215d47ff876b109e1aac65746fd920208a43d486fd11e2274439485750d8a1daa478c7eb0f46333237ec7eb120223e412480e107de16240de86fd22be214c11785310a4a2d0448946fd81fe4e1c47c898f1c6206f42c4853511f2092407f8229002215fc21386fd270e030c71688f108c638ba480c0ff04ea09cc1148fed1326007c00880cf11ca256a47cd0b311f20efc1e1895a91f309d413982291fda42cc4438992918f0a1c03f88c7073235b2463c7eb04e209cc143807f1ad10e761ce88c691eb264c0dd892e91e31fac07083ef04ea09c46ff8e1b06921fe2476d35b0df523961e186fa85770aec1fd434d9096423442983ef01c2094446c834d045d231e13a8f3e917b022466d46fd802617042d785bd0b6e1bf2452c92d018223f2450c0cf0df522667a183991e710d2e1ce83490696430244ac8ff11fa0efc4774887910e248c1df8958910f0ef41e4892c903f25bc4d183bd13391fd62d785b70c451fae4bc87e784e209cc83087338b5e16f4326471b803e16f400884a327fa117415f46fb84de09cc90d46db8e521daa32fc517088d183e13a827307b23fb22c0c2590b02083a2ddc2b70cb6453433c45b58dae05d43f48835119606646b386fb0296490a2d6c5d121f112ce2fd90f6889f14440ef444d876a0ec43208c148873))) (q (q (ReplayFast.packedGroup 6 0x30453b4c6f833e069c1224c679f3e3e842318fa285f71be42e382fa98c74784966865098bf466c8b44c59816e211261fc6ef23c130563718716981b177c92b49978c06265a602cd811b0611a46bf4c01850a04cc350835d23c2170a5ffc29f12aa24641224beba8120b2a5f2c23b046a08425ebc7890f021c5a516cbd7145a29da5ebc3cb07922a22101c20303f209125d6c09901de2594333915923de471c23e406d815a01b48c344b38a22112209fc6671aba00fc4ae83f7013211f48ea81cb123204fc25983b50f021a2a5cdca8507922d925ccc53b0ca124de26d849c80db02b482e81fd00da24da5b5c5db26992d462ed89c70ca12d2e129818292671a0c2e986390bf6170c3508685096624cc31282cb222648e24e3c6470f4e106c3a589c696831774328461f8c3e2ad636e891e915f1d5c9f847d58b9630dc3ea88ae948b012c0694a2d879e2da2515c51908852756301817293a7237489949d180b617bc63149cf84b60492162c03f00ca0b1245ad07b0617068c0d88244858b305405685b106160b12248cb25145a0df459644898d06045c01f88b50912146428b84911a2a478480a9154939b18d482249cba602187a30cc4790c3127269b580d2938f43d42e1430b8132009c15081cb061611324e2cec71d9a11b46f349c38ea635d24e0cec91c220b547b049bf846e090c09249bb8b9e41b24dcc413082e3de24dbce111d920b4479c45518f6a4bd21c5d17b071617dc31244618aa218fc23049618a9e241a2acc9610ab1066e1f9819b0f2905260928d85029224ea0e7c1cf0396009a4d7c66521bd26b69189241274526ae2e9929a934f34ac91649a39c163db42338f6a8b3323342ee85989343094c045893d048a03ac0888939041d267e11a9194933b0fd40c0824485bf196c16f499b87264e924ccc25b01de09124cac387271d19a611d9091202a19a424945458a8a46624c9c2b30939263602e82b51319263e2e39028931b065c016808490af139442b90bd0035216e00d885b0f7a43442d09078931707cc12249899312262c75484df1d2d262e26984d51d39262674c8eac926717ec25986831266170c373879493071ed41f88261214a2e9407791111306091490085a70b6243d43a986509307456485283a5874a02d4919498188ba116c31f85568e8b1e643a2472d84960efc396910c92ff37046d984751a5d25f634f91bc8db301bc22241d989fe4a520bcc1790da104b609681d902b112c625886d90a19256e2d985ab0c45256640087bd186d250e01792c4925b00bc5f249298d220d1c88790351981248e2e691289243488402f4913805e016c1528084921b0074165490b805e0abc33748ff80763eda47ec715254523ee2e78ab491ef0dec5a548f5807e034c479c0150125239e2dc85ab0c9922962ee864c90a30f8c1084843801633fa411c4cd0d361c943b54775884e109400590648edb151c8f446c78aea479a35fcc011219183e24c93dc8b7b44d498a829c89430ccc25044798d8e1afc2e141bb86d62e9446a40cfa5120ad486d4091832e300a047c13109b612e200fc4e922590066114801f08f202643f5801904de09c413980110c1e0f8c491892d056e3c2475d8287054a023c494401f88f202641dd826f003e09c400881d707be183c06780910b7a06ec47a88fd12b222943b691d31bf61f5c15188508b7b11e43f5801904de09c413980110c1e16f447b88fd056e3c2475d88fb054a023e489808f1aed16f639c809907be183c2de87d9003e075c00880cf08f21fac137827101c2030c6f3917d1bf51db63f580e1003e075c00880cf08f209bc1388959114a474c47382a51bf516f600f81d70022033c23c809907761fac137827110a61db407085bd23a603043ba8dfb13260a8c1fd45bd81320eec4798dcf07f60db42de476d90a6210c04c83bb0fd623dc47f88fd0eda467a3bac7eb056e02641dd882310860b843ba919e91e70264485895a88f308a449f88f30fd6026400f82730022183c1f18943019e11e449048fb8fd623cc14388fa92f705d4487406f80de35124bcc0c1230920ce3d586cf106525ce4aa820e92e30f5485246438172190c164496f84a628fc106496d8cb22c0a07cc0f9004d25ae1298239041a032c066817c92d31e741e591a4800300040028156897704c425d4967808e02ac9b046198f1e1e1438b427984ce09e230bc5fb0c45167630c859d0c2d17f62fe93da8027004c8b14965802646e24b1c0131c8d1d1e009874692c3004ca1541cd8026073245bc013116d0896009822492bb004c93349578026423a4aac01323b11af600986bc8dbb004c36e494f802650424a3c01322a1251600993329283004c676493d8026492a49dc013249924e600991a0926f004c83f493580264332499c013219524be00991f091d7004c475492b80264482493c0131f992496009901a923f004c850491d8026422a48cc013204905f6009817c8983004c26046538026194a013c013004d170e00985c2922f09bc1388daf104e06d413782710d9a36ba485c3df12e516f62e085af0b7a16dc4ab89131215245613a827107122042489c27504e20e1c518490f849e4f52486c13318be0aac62649098f161a2a483c23d0f2924162d785b70c49240e1e68bea8917122c6b7490180ea34e247ccd1b189123c601a8bac91df) (ReplayFast.packedGroup 6 0x7342aa4b3d9dba36b41598fd2962f255459e4aab9ff22d6c17f844c939f2b3c1e58aba82870ebc0a1830e800f001c05149519bd63b6c2398edc922f007442241bb81d220920a4c91712a1004e0dd80130f5a4a0a06dd33f029102f605e8e2e802706ec29884a901b606ec58b8c190452004c6c580db03761eb489b8819139e24248f78f2d24b5004e3d690a90026176c38b436f957a0dbc555446588e611942378e389e3b40c40b743a987520f940e490b69c834cf456249a385fe4c8a0ddc1bb0aa206ec12d89a308723902785c1831c6d390625480db121212a44d191ef1b164bc43d98d8b134606ec58b84a92682233406d9137103239048048f2d03d1362e25489a302452d0e3d093a095c32b8450c8ac115b62b742dec37d168506ee0dd84a904c62d1c92d876911ba268c06d90a9268244d46e0422ba46a16f492c868a842f4fc436841bb9346036c1dd8b1711ba06ec4b88217053636bc25491ff2352157432a8acd159e2a7c5598799045506ee1ca81bb1346036c33a80ff1b163d5c75f85cb005e3fc47a6901d13a23c2a750c03b1ba51ba637486069cdf43847dd84711c4d14e60bb85389caf199c9e949a3934604640888ea1139e395c4d1811102323a844e780db0d161e1c1854e578f260c2a4e7c9a302323a8408b85991e39268e73786610cce19fc99f8f2104b6273c2cc8e5722ae268a790ce6f0cfe199c332859924724d9c9b789a3934626da78ac1b5104d39be25480db27c91d1e4d18e111eda11ac7be40db8e8e1a1406d8cb71cdd097636e819a81b7036c78a81170e8e233405d867d0ba61a147508f6515e23c7412e8e410146410a3bdcec91e220a8c7a840db9e2a045c3a388cd0c3619f42e986850c8a3a8478e877b0c8a1d1c46680bb0c3619f42e982050146036c55a477b81764d6c36e877b123d3c7601f80bb24724c8406b90cf040a028a78ac685137e1d1c737c67d0ba63d9482147478e8e2e2e2e98b8a9b3736542328d908e8f366c3a382050d0a02ec3418e6f0d064a6405189c28e8f1a1434187471cdf32dc4e147479b361a149ad8cdf245a1da494c874703d136ae7058ec305a23cca6cdc685137e1a0c4e14a6194c2366c1568f1d1cde3c548a78f209b373f2c7eb8f9d229e3a42530cdb11b5635048a78d9a94a72984529837114ad39061028e4080f34f0403c4ffd84de25127fdc04b254a496a7f8c5cb1fe13fe651681c716b53fc60178ff093a30ab44e84e41863639027fac1cf07c93fc615990e6812300b4048437f86fe0de45b34fe5a19e09140d093209fc3019c9904fdf8c7e1cda7eec641058d3f6e32087949f9f048ca048fcd85924c5c4e792389f8f1c0c3d68273251a066c8218641198928ae2f0882a80df01bc51582449f731b249544be382d22f8a7dbcf671b1a0ab47864f9b9d823d9c6c682b31f353ece7608f67056636324aec5f70ddd251612d89452011072e05a82cb0592072c333895c9f472d6c16283b49e7b464c5adcb5b16d20f145a64b5b87960ef45ad4f359c2e0b4c79e4d779212429404c847d10320ed429d82c4992b4ec464a82cf27624a2c79a8d770b96439a7d0d40304c610e264acd571d8a32547614f9b9d823d9c6c68f5d0b9600bc87342c5945a0c1412a80cd1276489a09fc13f05893e6663582cf18913e0676482cf1e7105ee90d817b05aa0b4c75d4f798d4a0cea793d2931e4d377e3228647123a377a7b2c7530c6a1942796c20b0ed20ee2795c7a70cd61a2a794c7a70c8e0892793cc6b243a2fd24d1c9a308e2118c707494f8d42253a792cd1b23153c8e2e98650874f17dc2fd83a706ed3c6e120823701460c946ce81b6874f0e9c8304f0f859641242fd94009e1308dc12081b687730ee41f24eb1816a0b2a756c11106153aa631a90429d4348ec8f749c38ba6502431289c30ca13a760578494928b059c4a24e99a3c2193274bc19702b53a5617f83e49a27044408b803f127a032c6894e57902a0e9494991028dcb1e9c372879487730c441dc4e5588c639324abc0cb12ad39468f087369c9f47243d5864e97a74dac06b418f802a063a495c1f726d62f4c8eb46e58bfa111c372892a9c9741640ef4e478d3e43aa720c3b907c938f611b8243023d24263c089089c6f01bc2234e31a0260a62717c255041d38b627492948cdb1b5c336476189ee161a3aac7550ec1386e08d8113048937fe2e587e09bcb19143d386470ea6377e68d87949ba30e2423c871680d30fdc176903b00d236026e7c069053d2ffe0668bfe9b830d9c188836899b70b6c3f581f7019a336a6d9c6e3071216fa6c1c3590e260e526c0d0f5053d35fe270898899db26242728a748613472c37485c282fb05f418447358b2e163c28f8cec861b0c341dc8735098d35be02491a69adb136c2728e569ad31a7c6aed0d721d535666ee8de509b2377a3b0c7610f2935166a284e109c63eca6a2cfaf09ca3f1269cc4df1d1934be2fe84449a57177c5774d1b8dd61b9c2e14d1382fa0912688c63f0f29343e3d7859a9a0f11e431a841c99ff20dc1764cf98c72170a0c7c01d031d33b61228533167a063c86b850899cf1d4c3af87948e271c14389879499b70fdc0be8998999319ac3254cb7846e090c0934cb3a3c21942657c2530419325601885c921cd1c9632887250b85320e36e871698ef031c06289e08183)) (q (ReplayFast.packedGroup 6 0x3a603c825b01d207ac30d85990cce1a0489a4599812a01e40f5859922b203bc7e3918c8b3307ac30d80e900f2096c342913483d7025403c81eb095f3b7c89d85988577199c2ff4233853e12bc91640e9812a01e4074865304660aec0e5d0972132473c0e546538e2a03a603c8391012a36bc03c80e90b33473c9e781cb809a402204ac079011602543d381cb0b3209c49368e570bf6377c9fa4439867e0f6418741eb872201e20e5c0950f4e01e49e381eb04e249b472b868b0c8e19145a8843903961e543a991b6839709c43c48d1b142d02562cc926d04e201e4046808b03960604329915901de266405a80952465194e2cc88dd22f1072e2cc8079034649b403c808d01160a7c14c85b122b2072c4cc459988722e9488880130b3201e40f586158ba60e2a0f5c43903d516665768ae50c2a2c0229dc0b708b510e60da80788453404c14e4079895201e2074d13b1b5d01e603c866b045201e43d380e907ea1a2c80f89052812346c966925a80f303a400984390f1e198433186670cca01e4254826302464d0484391351ff60d9c58a8385251e37045808af70782282a03cc4390f0a03a499a84390cce4f4c3c780e907ea496c1318079007e044482993271fc901e613184a90d9a35f491c80e9045210e43c7866727a601e41fa933f1b0a4a3c6e0892f22d219f45ec444b8d360d0221cd1fd04522e2a013c0cb019a009a1e1d13b024501e636692390086246403c905284530f0c33580e90dc60fd41e188db0452186c30e891515690f0e11480e90c3a1b8c3d683f5196508a60748db301d21b8c3d683f523c223741148dd083e3072451440e9878607c40098b01214a09844c183df087225c45898aed16122b9458a8af70dae1e6407482870e4220921e1c7ad250607c40098b00869f062c4ab41f1895207c41fc834f072a0f0c3d3801308963d44a04916d24b61b1c4418459254e3d2a1e1c7a70a762e8c4bd434f89520d3c1e18013089607c438a87030c3a186c63f859911b61b343358ab487873cac0f8c4a90026112c0f883c307f20e545a387b3174625ec2cc8075144e1b7a2ccc123212e205a1e1c1f10026112c1fc852b07850d3e3d682711746456433391b1226e407c12e8f0e83e3004c22583f904aa0d3c1dd809903e20e54254925b168e1ecc6dd8ba3134a10e42cc897b281211645458a470196033484b81f9040e028c32982450222205a50ec5a70b5250049289227059525ee41385df268d07c612a801308961eb4254925b26b236ec2ae85250872288c12781f0895f09548ac80ef222250049289227246510e68fb8d871fc210e21a7c013069e112e1bc836d14390d3e1fc834f08960e547a4444b869e1eb42548b4717461bc47a4870f0e2a4ca49e3897a869f09541fc83d70952496c3d993591b76082c8fb8125024603ac8f6845b069e0e54545434f8952048c03a80130a4a0d3a0f8cb0d162a2c245858b0f0f3a12bc38f844b03e2100a514c23d120e071c7284a27962a0f345324a2596020de451143fd8f420ff24e8c4ff09fa35924bdcd5b15fe0cac1898a60921f1d2c32848df8266237c15482a3176d23865758b0706da2bca04ac3f30129237e0998bc5054a3132303cd1b0c0d1b7e5808aed12f6288a36cc9551fe91af649e830a8c331af436f85be8b5b19843318618894f0a1414d8489826643d21e1cb1514462c04532934b16150dfe3ca854b0d3e1db47ef434f869e243c0bb8afb163e2c744708b18869f28a451288df144d004e00985df09524d1a167c37f147a0dec52542c58b8e2742115cb4f078629e20e7cfe3218e38fa09fcf17055a3682009c0130132073c11586450c8e04fc46682c5059e1a1433e85ad196e2aac40c85f9175a3e02167c4a9058a073c466813f04561e9c00991ef26821a2c6bb8665059e3e02162c1cf119a08ac32386450f4e004c04c8c81058a1a1433e8aab0bf235d45058d870e520d3a162c13f002619d407f8f670db238e209fc22b039e046409f88cd058a3e647c084a709122eb66c382ce95572ad488044a79f0223343d3868b0cca0b3e97882ce858b073c09f9159023200fc11587a700262aac345890927a636b2115c1cf0026429404c822b0d0a2ffc8f793410b5a20642538b5b058a11322d6c6830ba61a1488885fb1759129e0098bff039e23347ad822b0d0a3d8476091590b5a361c97884a68b5b363407f84c50b5a3c32167cc95059e3b0c2318ec6992b3ccc2318f3697ff08ac555813f1f3219f42e988dd0ca23aa48804aab839e44e43428013190212246c392f11415122624481ce894f118c7af422b839e004c85280990456129c9498819015a03bc88886d91e42046c46e8a2d1ff2404c5ff46d9a222004c33a80ff1f423e6a253c1cf119a08ac00990a50cea03fc8ac93b11c723c84253811b11ba4ec471c8f9915563fe414d86d91b5e3252790c1cf0456004c8528099121247bc9a08fa29c733b046c68f9b0b9600bc26289d11e1908ae09f822b039e0464484803f0026429479e422b839e04fc00991590232242401f8dad00ca08aa6d6cf3126522a7c15b9193156504fe0e78119022e004c40c813f2221073e0e789338952048a0e7c01302f618e4793809912661a142e981ce926712a4009817b0f6618e489b8fcc839f1a0c33e8933222220dc12e8fce812b02540e7830a9b17) (ReplayFast.packedGroup 6 0x45bc8f992b1238242d463389cf939e2a5a09fccc9027e24542388f18944f28b4513491f98ee3aca30dcd25002600643d9867d081a2b4c30d8703156e174c48f4d2595a62b6620682ce95a71a149b68ad3227602ec2e9867d0d0a1ecc00980d523e6081c38180a318c52b4e569868526d92b4ea048685002603548b78f22956f0fd451949e995b227a455e8ab715a5152e289854a9a3f03844b646198026006430c4d1189060912676c68f0f7d030606089fa8e6f0eb439b491f923e47847914ce39ef20cea66dc0a91d39332e6c98ec91f12264c7b64cc587e22c324facd451d1234e474749efa51a3f6c66249d993de27d41be89d8999344ec6a94cb3915e1d2c2fe87b0992b13ec27c8342887310e41a14c4d847601ca365c6c10d96170a61dd36b01a1305e34f84c686770cec97e83429807002c22341d19fa20e2a035c06b03a12ffe3b1864e809b01349e74a25944a2a5a5f8c4970026128c3d889e7158618f456749e3818e03144f147378c821cda5ecc489045104861318120978b081c06a4bb782da0d0a300d4030c0118f607191d088f309cc31e8478975b34a471482b31bd12e966ab8ed71b1d2e8e0e7824496db3b246c982af1ea12d3e8628f50968f35d42e143679a360d9a300ccbd08823554300836693bf031c06289de966f004c06a4915922a349415a82a91c012c9e2fd8d5096132c247a5413f827e3ec258fc7950bfa1bba37fd34521b918f631e86410dfd24567148d29055a37f235dd03126591ad635d859f0d69112648a8448963b30ec0aa4ab19f7a368c1598ed287870f0c7378faa94eb2d9c3068b648cd344743b544659cda347a0e5c1cb08ca19a455841cd839a14ea334c4751c91045e53a913b0cd20fd41f88117146631fa08bc66914ea025c08c83f507e2045c1ca86f1163a312405d8c8504f6028c01e8c7d065e328c348907926be136464d8f1f192d2c763d78b270b3519a604b8a75022e4c848678067023200fc91c932701ae19a446681e8840b0264102913e8e9f1d3c6ba4b19984e328c42b8c7c840308040fb8244962b488c1874b138026193a587c9d50c9d2c361fa88d518fd2c2624e8ebe931339dc7ad8f6910ae3cfa46fc6cf068507ae0f5898909c6237a54cc7910f0e1c5a338d0170ce22a642348e2095f72a5c589860d16212bde2ed91e123d52bce55c845895db39e42698e7e839f25840e74aeb9572117a572c7a50e2d2ae631d8d10956b15042644ab19c7611b47ec437786ee48041744a9b87ea1b8c8f04a5194a2190a53ad3d714e92a6680b8e1e8ca700f43294a27944e2c0253ac09714ea48e454c84a510892a6615f858f14e929ee2c782be94f31e943b54a75812e48e43a39381108929b633592cc94c3451c86a903894ab13647c24a0b807a282a528d21f208129361a18e95067d28d601b8ea08ca700d401c8ddc86e73da473b84e51eb50dbe1b78653166e0dcc52147099eb239d42728f4a8e031c0438491e1270528a67a58e7509b63d4a311c5d30c4616c49a7498795322a745068a9b1522261c5284a238686332c19c4a1d9282124a50bce171d9e0b547b34a0b806e379a167c2cf277527562ed87571d31269685c84889333215c75e42efa4da019493580ef05dd26567038f4f08da3d524c1c5b9182d195e32b89831dca11b46f6498388d211ac6fa46579bde3b8423a8eee80db195c0364979805e338a0cdc7ad0335250e159894292db0f244bc409189ba02424b4c49912d925962b289688e3b126438e47e78fce259245bc099116d072e24b81ca92f7032c66d496b8026332242bc03b10ad04b6019812c8fdb1e843f64925813225aa464c37d11911cbe3f389248d031a0463f42338e5e08ca151c2a318fd25c61fb899892af06044ca46c78f521b1a352c03d247d050e35281428f63191c32280130032170a244c2850911105620a87b0929f137460142b987920ae249cc3d9263501f601c807c92670124a0d492f9cea3d2c75f93251eb1245681e84c491ef397c73882d11bad0dd647b8b3706ea2db23dac7b5219123ce01f80d1105f003447942cd859a20bc5c24905813224e465748e18f722164211446583963fdc729846b1fc5072e23281ca91bf135c6bf8fe891b7005414e48258f5a09d433e894e902f2e5c36fca4d06fa2da21e1ce6f078611cc70f46cd95b24f1455e468182660aa45df436f86de2852151c13305463122329c37906da28d230aca59159e0f3455d44af8f5a1c5a1b8ca7b06ea29b2184c37106110f0e7378fae86e32ac41e683bf15710c265318a5514ad08ce18383b283d729d467691091311073e86b92ba8397073c8638e54823b2c4c580837115d903a6120851c812b047408a824480f30c243ca401380262a5c03c825b012a07ac11981cb11be03a42fd83c3273e12bc2ccc967233512be810825b2026266414e40e9812a08cc03c81eb03962e940748013102e185447044a98bf644021e1c1eb01d2025403c825b27ea4374005801501da45648c680d7143a3f42119c079070e07ac04a8233212e24ca119c09503d61a14091867d01d21a0c47c934100f2096c9b591ef220235d42fb94090ba6270c9b18f2318c61d2c5f8834119be44720f5c09500f212bc03c838703d601e404a83c301de46343339159046623744ea847c878707ac2ff91fc83d702546d784a90785))))) (q (q (q (q (ReplayFast.packedGroup 6 0x43dc17789710b623ac24bec24b12d1133e4be9309099d118625384611c610b8e1718ec30b963dca29ecf890a7a3dda303c6470c8a181c6ef4da99f3232022a9c553122d2776127825113b90a267ad82891e6533466d48f708f6b035402387b4933326647618e7919a23d024ccc49d13323b426d4c49d1d9926e64dc849d1aae3b3c72f8ec51d8e3b2c75d803111c60174098826b1b5126064c085549caf137c2698f8e951b23bc22b8bf1005e2a3413f42eda292373c17641a98352045a61fc3f1070a30fa42bc8571f25395672c8d33056637d258fc635163e4782626c4691d8e264c7c142178bb6085a4ccc49d1332397a4b9c0531a9a083c62689728fab1f547064a5589ae3eb2145cf8b05162952729cf891d920ac47a842a189120a826e3c251248e041a664c5c7262130c67c684d91f252a3640087bd0b3a3324618479b8f3e1e6c5464ab19562394c6e382b11abd394e15a82af1df128760598a1c9ca31f3400280849c931c0496a425d8c3a09726efc3f51bbd271e32289c6934f269c421498f8556263a721c0130c990c36265830c92f3173c4bc4d238c6a348a67cc79d27dd118605b8460955709cc67c49b38032004c4d947358a561cd22e0d3b3155505f62e0817c96a309c45a8425d8f5a09726efc7a71bbd271e13889c68fab0acc3ea4c0184ea3002186c1450619215e7b88e8110ae3d12539c3bd14e53546148864a85e30bc467f823b21dd35164aa821295ab115c6a28d51199127ce06189f2954718e48b291ac8e3b36bc5518ad515ae2b4438e8abc9b8b12746f34db786e21e5236dc7a90aea1b6a4c7c6f9131d34c62d986e72689226644c8f6092df1e0c4b74bf197e236da247cd310012371211ac48d091e1e1411a4e3f87ea0d548f04e3b8bba14b42124e399e6e380c2368f3a9c6f3e3474084dd1f25266e007929691df266c4778ee90b8e3b9a5d1c5150a262e8a714c0f9092538867b98e831f2a248c7a342899d863dac73c82891e81387e5bf860d170138762e588ce9c031d1c6c28575169137f60da8116937b1ea48f34649937a192207bd3bd01ee03ec2214def8a3e482211ac2350b3537463a5875727912c7658e80849b9b13947b64b1782d62c5a2afc55f16fa159c53f455f8abe15b45414dc18b1e07aa6dccf6f1eea13547b84db5a28e20b481c4db3874236b626b92169b473b0c7b982b31b1d36862658d39068107d60fa887a9b3f260c35785db149e192c24a4d878b1e38ba688c0ef2501153628482bf0a9a34426c2d3cb279a382c2378e108f8b1f142784d3d9a7a363c6c488571b3135fe11d8235041935f67648f890566364a310c621207535de7668f91056636526b6c93b23193566059884495432d945ca83cd150903e607a80f88987124c07a8b4885231e1426142818522173c140927511f516163c1858493af275c45d4917a726143a2a9c4c721d6245c2a946598cb619645504d55998e34426a9cabb15964f0c52c41f583fe07d41224d238ea21a8c8fa4c958a1e21146cf905a934b24743b5477983c6396223dc77908f5266e47785cf0b963fba32bc9a50539115e64a899b1a450bd632b829105ea0a042e584569aa30acc5f84d459b6e32541598c309a731a7c8784d29a5ee4952664d00b199134962b6856b14c5348e7718ee899933f9c26a8fee951315ac2b68a88992b3c149ff8ee4986340347f584d9200d2fc66e68db509aa36e25c1ca43158a01fc4ff43b3a22a208a1d8c393274a0ecc1d886a3257d2cde127865b117500860ba802090f7002c43d49c9862a243c0f5454d828a15324cdc4df09a63c024b7c7890f1e1e4403c490f93364a72225d3a508961332486cd23056a37da31fc63f210d1ed60fe89c88c833abc8838ea709b23a6a30dc013003216b49b843718c820eb44868c30827f04fc298861b06e204fc1f1816521fe25bc32390952721186e1b8813f02ca04fc3da813f06e2094c30d8a3f041e237460c890f19922cdc55d8bf1152d2cde8f9837094a72c2c5af89ff170618f45b7461b86e204fc0b28c95027e0dc4129939f0cee163c9b683710416186c89d8a228c370dc4105813f147e094c89d861a939f35646b68eb51c850db61b68a528d9b0dd43664371992a273c1b8813f00260064323864515a619da537c0152465273e59b8013122b247c703466d87620c221b8c90f027e1ed459b80130a5a247c48a8acd159e273c3368ac50d623824518831d1c310db61b8837b06da29ba68dc9df152d32563da813e8e9f1d3c3bb4c7784be4e7a487c685121d2d2e9d18e08921f243c2ec813f16962aa63da8aa896974db484b890e95a7346c8bd490f827e243c0b287b500260354569490f827e1ed44878ad38ba64db4554c38b0ced243e09f8f09133e28fc00980d51a0a255c5a5867d0ba61a0c55493f112ba4784487905695530d0c19f83d7186119b655d8acd15522b3c52c866d1589186e64a82108c334dac8c3413f8c362b4c30c861b081a1ecc569813f18ee1c5c3718a3298ef176c3288a9b14652d3e37c85c701212b662238ad91c6d2c7e28b8b1e95b300540ea4ad395b204fa149c441088616c41494ab79e964ebc703413f8c36004c09f84a327722a5c4f3858f018a3d547a58e0708d24bc47a74a2da1b24e8c70e413f945a186c09f8013169e279a516c61b027e1ecc00980d51b76) (ReplayFast.packedGroup 6 0xa1e6f38d270566385a140cfa915f6365a058c829035a0cac18a83270b1e02c4143873902f63ea46ca8d991aae36246c784df050102c62ca858f0b2e20a40d68315064e18e4173828705221dac551872b1d620b2c00a905b01621cd4122835705e10a1e3278829064e163c25182870db6143c15f42878cfe163c19385970d0e19d441481ad0656237414c85a905de0e24292852b1a720a1c0bd8fa917e22e92143c52b0de20b9c43d829f1b5e0a1a177c8290d0e19fc2c784a3064e42cc2cb81ad06560c541ca82ef02f63ea417a853309a22e9217acc1911ba147c3768eb9031a32543ca94030a3a43f42a7822905b60bd4602880f12fd0bbe82082be8533194431b82be850f2a34562425ba026265a105c263256d03c613180f1094a049a101cb5f079229fa0e6cb65150a2e344818b9482c73e247648d93069a3dda0aec4ef205504561ec866b08fa456a088c7750a3e168a076c51f274903ae2c7933c81b700b4162408d8a2a3572045c6a10e6e1e52040c08102ca022c040823d011a32bc05d81d70a5a4674051827b19522c62046c08b0f0e1e4429680db011a06d407680bb01d647b40e68f1b0e2d03b6045823d010238bc2c789be81b7022c12080810a5a43cc06d80bb019a109c19280a281d70ccc8d580a281b738f4045c08102ca03ac04080db0196033404580991a26251a045c0db010207dc756808101b603ac04580cb019a004c3fa894681d7022c00993e881b70204009808b0fea036c49e862704b6068c0d5830b0e0626844b88d151afe19cc3aa864e81b7004c04586270fea1c544a2408b8102036c04581111a2602640fb830a8117036c0d580db0102096c045808d116e03b407583e300261c04296801325a903ae075825b022a4cfc00980db0116020404688b7024a0f8c500893b245614b40ae833f0602051c1778b39104e2b120aed3c701b50456040816501b60454046808b0102096c00988b707c6280435e40ed8a5a47b2075c1b501b7020406d816501da03aa0a4cb0b16be2d4c1de829881db096c04080db02ca255c1c8838d0246033407680990a5a467405d81910026049c84491ef127638c41438149065a0c5c6d78a97089a2b2c55d8a9f05ae2aca0a4c1d71672051c710844d131245bc5ad40ed84b6036c040816512ae0e44091852d233a004c0fb820b12f60ca4718815c81b7020412d80db019a032c089814902ca058c07680810292255c00983910c9e239c2ed87570c9a25ac58f4163928e28fc2db8f0a829303b429680db233a044c04080cb019a075c0c8801302ca255c745814906520e4404c89251026255410181c303924de422582e307ca4c147118e7b1b5a23fc48b8f728293036c04080cb019a3b7c4a5894681db03b40a4415da67a0a1a0a4c52d01b6467404080cb019a05949c78947124a0524105933c81db036c089808104b6004c0d281ad0402080c89d834111ce39b206dc08101da058c0ae852d01b64d742d78d6c81b70204076912701e2036a076c0812336361a075c99f225d036e040825b224e466c07580ed120a082406d43e59aee0e846684287958a2ca448b8b3f050e3c4a186c10f14cd0c162fe844685332dfc74e8b5e839b31fc0bec3f507e219da0bccf511f120aac78840db823e356415f409594b22a1c3068a84810314c404a8081034606d4046825b0026189c20680db15f605e414c893b01de3d5c744811c82f309c430740db8a4e020404a81ab034606d4046808b053204449e3852d01de109c07880eb0486103412d801308b605e450080da82f32e841f2817a81b724ec07780eb047614b412d817d060a036c19f830d039a05e222dc6c708b61d1a14cc081036a103404a81a3011a096c8c78bd307ea0a6248bce1f1589183e1378827127d0a6633b8c7e839b16a498b409581024f1c00980950a62189a04ac081036a0a64737827124da14b408c91ed0b1e4e040d1808d0116073404a4299810214b408c91ed2702163c0da840d0346023404580131e4e02544be882704e207360e682be810314c414c913b0102393c040829904b6183c0938cb72682267c0238bd28c1f020400986271dbe157e0098443894a25f2040c29904b606940408cb7088601245e944438abe0e34221455f8026189a221c25b010232dc09380f123de422400983871c623a82040c29922760e340098627053214b407f919d245a157c57d8527094a110c0c882e31b2e3dec0408ece8abf0a640d680bb0a5a4674051825b0026044c1b58527094a163c307933d01ce0e842af8a89122e2c82307cb5f16fe29fc5b783c90c1d0a66298825b023e03c407680eb239e004c31382991ffa103476f897c8533096c08f80f101da048c2c780130c4e03bc29681ad101a0e3414c8aff065a0c9499e8ea9821e29fa14cc2991d4336bc4beca5915864e9c565897d1575251612d811f01da03ac8e78944810301740404e9d8c1e2dba1e9c3d320a119ce33990de9d1b3ebc2078e8c9d3302dc22e4e958bbe19326dac0f71b692c6658c8c8490ef3634786805b1eb6363443b8f66846740fc1194e4f8026393a744c3011d113a3e55192569d130d841b2860322693a0691284949c432bec7104af78f121e0457b45e58bca49ca737c827152d39b697383110422070c1c3830e9cbf2a142b88b949bbf193c98189a4846708cc2e142efa4d6)) (q (ReplayFast.packedGroup 6 0x165c2c18245011a408c958821387c6084a09bc08d048903a66dc8e571861034e09b8e1a80ab05940b680d3009a15f41f1916f0b2e160c98583b300aa14cc3628a7917ae1c9c5d4405587c602640b6816b22de165c2c1930b02ca20a43d4836b065e0c5427782910ed64cbc07f8013094a24ec981878d0e4e247429982e50b8a4fac1c48dfd162e01540a4845717e22b5483840d38afa0f8c8b785970b064c2c1d9809902d61ea406980e9065e13bc3b585851bbe129449d878d069e147412291410b3103a606985250afa0f8c8b785970b064c2c1d9809902d60594026882904ae11ec252893b05f20cec24a879101d112561a7824512ce2354338434f81320d3c80c433b87c645bc2cb85832616026449d84a50a4a145c28c922705f2239c19d8cc513a911ee12b858307c6034c1ed8525013205ac8b785972616059425580f9092a146421f8d45161a1ed21edc78f0f26275414840d38afa0f8c8b785970b064c2c1d98013044213bc17c825701a50be630082f881a7004c277852507c602640b5916f0b2e160c9858165009a20a43d4867f0c8a191c4b783db11aa034c109823d120e11ec67140d38026259c4f780d30c4241ec09f8c7f1c6113be17a916e87671ea42c184ed09ea0eca267c1171dbd11ee280874b00f2107429941eda12614ec1074101844604040f6446182f6116e0878a64889b44ec1a0444b8f4e17543a586450cfa22bc5a343e5a27216021dece530a790ea610386ba870b093c36a837d19d10dfe1be847a86d318dc6084359822e048a093c081022e049a1abc3f107ea23521aac6531469009632589cd00490c361a3839a8603020408b4093822e020404942e58ba6187a036c2e500d9097601792c0816318e49e7800d246634ac2ef831307ee004c0588b990cce026412e8fd105e23c8a17ac2ef01620bd405d88cd251a035489d88f501462efc19381651b523ea217ac0b1026608dc11e8bf5193e37f45df82ad05ea346c2c7832504250bd60998f2718920a9c54b40b181620bbe34286228513003c00b8092816345d4058419d8cd20d0207ec06101f902c60ce80b1065e0ca406a8561256209646828843065a0c5c355836b24ba42cc38785950b1e25dc108847d04760b4420d867f0946452414486cf138e32cc3d8844b1cf636bc37489e905cf36b41f242898bb6237432886570da211143158daf09a213ac4dc828885a3210c2ed84ab0c9e4c0c4ea93370cbe12520cec0b106520cbc2c785950e1e0cb40ce86cf0d861d2c168867f0946271c65987b122ee1ba42a982be85a308540878095142e29920cec0b10b1e0064327841b11ba239452782be822300b458e40b18162044446680d503ae163c0c6832506220f8c32784a325e203ac0ce88571a7a31346d1419d91de26620c6c0d50b1e165c4bb8595119a341442180190ac208444aa8049068206346b283031b5e37bc0758ac4831b0c3c0a1876b183104460c682d1094619fc2c785970d0e02c400c811105de06741738de506b2237460c91e10f2a170c1d4822927f60afa173c58f0b2e0b9a0cec38527ee0672177c019016206341688111094619fc2c785970d0e0c346b282e785ce0afa088c67f0b2e1a1c2ee93fd0016265c3ca8f6523860442168c5950b1e00641b482f501620634168859505de163c32784ab0ea60d5c389830106a90d5e24082be86ab1d4c6c18ce685eb063405892df05a10bbe45293fd23c2002c4cb42d18b1e42cc10a8d65021e0d5c177418d85ea19fc34380b10b2e163c25183bd031a0c941888daf05a239046d78675003214ac28f852d072a379446e844112e62a5c4ef8de71c2e1f5469342d1a01e163c2ee93fd084a3d94006852b0a5a1e5442283950dd61b9c1a28aab1c72271454b88f705a238649cb8e04831b0ef417a84a30b1e02c400c8111031a0c368a993ce831b006405882f5077a04442c782150cfe1a1c6d7818d0a5a149c6d08dc1021e296a0c6c341042a063418683950e0a36dc4e48ea8861b0d0410a82ff106e05ec99e830c831b0d04295851f0a120e5429f814706aa0bfc36d837f057d044625185dd15fe1094088852b0a5a06341ca43bd85ea19fc251858f0b2e1a1c058838d070a0e3c8e291c327ee0c941ef83d51b5e237460c8837077a11344c389df1b564cf46e2444d8a3e142437784cf0f2a1db415f43bd983223741c785dd1682109428f8c3e86d30c942ef8dde85eb02c417a8357872238ec180c58f0a5a03ac48b8e171f2211d47b942f58162125c1b5858f05ea1e3c32a91df01d60c0419283111b5e4b7c1ab852b157a2b5c4ee88ba86af0dac1ca83691a9a354a180c655042a42cc6a8810f0bbe36bc52b89d714bd0bd62c7859701620bd4180832506220e2475c900f1b5e14cc14083570c9e0f8c1ec8ce706b61534255435789a22294274864f0c7218dc4e28e390e720b4470c866f1c250c0617a83251b5e16542c780b125be0e54382852b23c2229472042f58b1e02c410a90b3021e0bbc1c48281012a3d9c50b8f350bbe0c4c74782f118190bbe2ca83950e0a14ac8f088a501d629fa173d3fb08c10a666e480091a65067614d920b094d06361a0867f0d0e359471f8607168102c60588047064e1ed45e280d301aa49240ce816d053247140c683890a4a063a0c6c533031a0e5214cc23f0956193c98182911d01) (ReplayFast.packedGroup 6 0x2c0ae80ff2336456c4d6829d06e63edc43b42338026057619280b12276177c189826f0c96247c7048e03071a3812028c1e3190100861928313065618ac30f8391022e177c89d80b100423a446f18e871a9e39cc32a82d31d460bf4753846d1d5611ac74d805102b90086192861f016244ec2ef838f0722045c1c4832b062609bc1468d411a7e348469d82d307322bfc6a1802105ea11c46a4402186d6004c1198ae915ea287c0108afc851b0c9430f80b12276177c196832b1d0a0c4c1468ddb1bb23754348839915fe2fa46ed83910de23a146ee85fd23c6378426889cf0762348c389896b280e27e2146c65522760cac57f828c8cab0c9430f80b12276177c19586370722195472182f48cab0d647d48e7705a639c22fec5c70bf908ce7f686af04650e361cc838c8c973fb446e8232871b27e49d18ab3071a50122fec73f09be17f230fd13b0c560c94195861f01de004c325461f95fe0bd489d832b0c3e39e2325ce771d0639c46eb82d315f518ae1958aff1cf21c542ec913b13961a1430fcdd708e239f22fec6b92256238a22ec5fd1cca00b46af42978a66103482c88d4800b0e6c002829681f302cc07c845c827300e44dd92851ca22012069d32d0272034c67d4583882e160a30cc5c9186d096e3c8825a86e31e041b8435588420d5230bd1a701df004c077461383fa06a44c5454b8a96391a307ca011b3d17063ad874e891b06a430c406b8bf201aa1b8c78b06e103d625186650f66123424988c7048603d434f8aeb09ce144c971453f893e126c5ba451b85ea1a2a250d33b16990b265ce82c8874f199c1d382ec824f117c50e845881db03b429f411f8e560f64250876a816302c49e74115a08e359a077c64f04c6146c07785c101021ea408b8127023e163c23e872b022a1daa28dc64f0a36190c40c8aef0bba0afa29dc57f0a65146e28d8639059202d496891ac8a37020431c92930592146c131853a8a374a4c31c82c914da146c1318b9c8c0f015432745c18bb62bba139c63904e6174c33e92930b8212542fd872b19fe3f72300c4f723fd0d6604083588bfb00bc01c8d488be313741ed45c58f524b342cd45bb867e0e8c94e45b7923a4112109c64f0956084c06a45af8c9e12ac109891e85cf17ec17343eb80ca024a156c03f2491073e15685ef00b600bc13e87ff118a0a5c40087bd100a1f342e58be70106184c0e7879f07d5150623f92f0873f18dc2a08d7b073e007426692bb0b561d74343929a8b531a147c34461842a11822d1ccf1184d166611f83651b9d161698381df06c5160e13692ea8afb13ec82d42218352011c0b28482835306a4103804701ae035400e808109f605ba0d4c0bb105209ec6428221035215f4624803d194631f464d84df2586200c23488b1191a23ec43c873f190115f664d80bb105209ec110878d0f0e0cac198876b18fe4a3409983f307ea328c63e8c6b19020d1c1cc873f166506a60d4832b03861a020d4c8f903520a8a2a9c133050a0fd41f881c3147223f409f4221866e154c2be822106d61afc0b283350646160609983f307ea0fc463e8c81068e2a94553457d84420cbc09983f507e231fc08b8c49193e2efc50885ef1285154e1978c7e84431e343c383f7038628e438582210c4d13c6156880909e1112e2ed844b1ba1153e0d5899b271a4cb4031806120bd00962e986af0049153699c85d50d36249a093c0ef024d10263d9913684c31eac13084088a7b18dc45243c591d202243cf865b078a1c8429e86f50b7514f6390879f24d222cc46b86790df21d0a29dc18f173914763478c508a331e841bd881c8a131d8c27c8b6b183223743198d0725d913d64ff8b6f0936294a261c4c30a1d13be31a8724892b1a0c2e980130032415c6ba89630c49120e04081a7033e30ea23dc5d90c2d115e1578e9687c70acc476819707c511360258bc8883f1a3c0988707116235c40ab86b70f32065c20f441d8c4e3f4409f427f8b9e00bc157827e87c741bc04343db805a0acc337435187ce30dc21b928906a24b821d9c065069f00fc049433b8b960acc4ac8c0885f31b8c57242e78e2a4402172d1c10ed22c4a058c00d01622052168c5d927e50a9605b88b4852300fc907882f112e452a12bc5d50e1613e412b87408213042446c42578eb21d349f88b46820f0944083422187ea0cbc253813e839f016c152825c838f004c7e88097027d070e0d58116833b175c7e8418d884a109c2d38c028293165c046c03f0232452a02ac3e300aa45bc2cb8583042a084411e81c52312023400986450d0a23340c68b5105ea04fa046d16f0b06015410a8597042207148c481c708fa070c11e823b0132084c046857d0f52239c1ed822122b64b6446681491bbe16146f785d30bbe073c0f58343089a06741a9871c8293160c02a821522de088446692d90b2e08440e383db03864c0c0e29189047a084c046857d0f52176c3a589d5083a41143678081104614cc376825706d60cb40a482e71cf5095e12b88d50291095e46a8a28844345bc255821380aa45bc2cb858307c608440e2823d047608542528019044202343d482d12312377c2e9818c811b01548b785970b0618dc80a885080ab01548b78637202a165c2c1808d25e2084a046c22111ce01548b7848304421ea42c18369011a1e342f8408d80aa45bc31b901502da))) (q (q (ReplayFast.packedGroup 6 0x4aea1abc00525990d060028812867b00149cd4309800a4daa17dc0050d3d0bce002937485930014a0542ab800a452a0c1c00503050a9e0028d7481cf001407342a3800a1e52122c00504890a560028d68826f001409b4293800a1e9c3948d7484fb30f43a0427b849e310a121ca7515750906002904281a70014069423d86fa4dfa106c25f101907c6002820d1b2607c400989ff22ee126c6c78b6f08e2118c23793e71a4e36446ca86372562151c24a41f1841a364c5bf81f1024608de24f89fe83e308340f8864e841b08348bb8d8f0b1e365423a84691a4e364405792c725e2231c327420d80aa477453f820d1a4e030c23689ff01e23642106d19d1b1e11a46c880f101a907c66c9919d1b1e11bc2318d951b220b943b186db2561073e23f8292836f06dc08b8f15278e06da0dfc5310a5a1b420dbcdaf037e06dc15a82a91e2506fe6d78d6b1b2e0aac0dbc021277106a61a08021067903c631b80f122ae4bc4940417d81862962099c6c9176d045600282c880d71994035941681cb278c4f98a64814717bc278409d9f1217b47bb4051800a1d8c7244037a6ba16ac6de4007971233d2002c00718fe00840998c49000a0a9c0518c9e800b039465180050856312404e8037193e172c378800718fe04cc1fa83f1177e0e540c8892c806f001c63f80e51946001422683291e4e2fd40728ca3006e001411b823d1882014204ec037000e31fc0728ca3000a0fcc11b823d07e20274386832919023104534409d8266327c2f78c490b9600dc613800718fe0394651831718fa00e444d88010f7a18443ff88c5025e00142f08243046e0fc4215925d0e1e2efc2d28bf500b60a544a98abf13d6027490940e5989200dc6138039000a04cc2e780e5193e0a9c44d88031162045464b929f18fa1a440be86b709c64fe464d417d826631242e7800718fe05f40c881b5125a2efa0bec6f1000e31fc1fa83f1072904560998c4901ca327c1538037184e00e444d88050fc61ffc43e80050d1e137433784bb20aa1ce429a856903ae1d8464d40e5989200dc61385cf0072001c63f81330c12028c66c89bb177e1ffc40188c510fa22c40728c7d253e325c347813109ba19bc28e84b9250a1e6420f811500bd03966248037184e028c4dd8803116220143f187ff10fa04a44628133000e31fc66c8bbf00b618242e78039173e04bc348910f02fa325c26e866f0b0612ec93c90550a3a4a143cc81bf083e091c0f880e5086105f6099800718fe33645df805b189200dc61380a313761ffc00285d70b9e00e41f983f709d240b48158bf51e4e002c20a927d191a32249658413013a31aa051c005253223e201bc8290009001e0038c9f006e001457f8007193e028c651800506d628e461386f10266312415185cf13761ffc40181291162147464b929f196a31f2051c007193e1c2c0be4037806e0dac0028241046e4a640db8356806f28e4002400786d60014099824107e608dc11e83f10c120aac01b8c7d000e028c18e8c8118820c243628357085606da051c609006e31f40038c27253e325c0028ca30b8e1be428e88c3100e23b457f8c48800f0dac1fa83f103520c7c1918f27000d00de00280370a0e04cc1a382ab0c120dac1fa8ca315321be4557403782660d1c179836b000a309c0518037194624a42689295067d028e613813305560dac0e740378856001609983f3046e08f41fa83f1190a028c2a98c7f055600dc13d8bf5000a31f40d4928d068e309c635861f19460ccc6408399165e2ba41e483cb14d62ccc3b18210839f090411b83f5177e06dc5074037814604cc2a98c7f055608dc11e80bb039e00dc651833306420cdc1068580806f073c64280370aa631fc05185c902660bec4c78c7d115a4a7c18f885f0b46108a0e7cc85006e02ec05181330aa631fc15583f518923c9c13e88010f7a073c08b81910356309c0ad8c97253e31f41a38a90839f154c63f8c85014617240998bbf131e016c96e81ce8aa73214010855317ea11c464985fd1c7a0bd22fecc850042154c5fa847119260c0417a4553817617f208ec0130a35028e08e8c8102660a141f98793106e327c2a9827b026609041f9823707ea31ac5fa8c7d03520e640518c270042367463f81b7177e0d1c0cb8a2e8aa732142358471191a2ebc649405194ca0144613411d8aa6327c6428c27007604745fa827b01464a3463e8333004231ac6518d9d1e3631fc2e684e5252228845df411d990a11c464986850239154e64f81a917ea154c08ecc8508ea11ac64d8c8d0ed226aa003ca990239001609985ef190a09ec0038c49014600f444d81a90ffe30745fc88c5068e001230fc4e51251001e00385fd8352028a208c69b1b790f4e2fd86fe876309c449386671a620aea1c8c51117950e3e0cb88c0871b104402e88e086271444189438989ca382a189c4e7156a00745ed42fd85fa079c0f28e3285fb1de47e942d382620f4a146c1e31c2107c65f688d115c505761258cd48163079c0f18e5a80434f1c57f8325227602c4010815d1a4e078c6c6415d81620c4c196832b1a7902c605885df064a0cac137815d05ea44ec12c8055041a193c32888dd18321ecc31981f10e0a4404112423393ce126c561415da27602c403a83250656317a058d13b15fe01d42ef8325065a0cac0588233266e193c9818623279e) (ReplayFast.packedGroup 6 0x30d2001c00309a6136c06982c910fe21940f640d3985201e4069800485f70bec00240d386b6034c17d435b800a0c8c65c42fb8646207a001c00310b21eec43e941f03d9000e2c4858b05f612dc25a80030b3e108a17dc87f10ca0bec0f6c433023601e400281ed06b635e41808c210a02153a1adc079188e21d463482cb82322f3a0f6c11b03da2eec16583419af2001217dc87f10ca046c0f6800502260bec5f08d7917750bee089887f10ca046c00282fb10ce35e443a42fb822621fc432811b00f20bec1d98c6885f70bec00240799142163c5fb807908ea327219ec5d50e16450a17dc70b0d0a135401242a7854e1892107c57703920964107407985f60b0461a833d17ee00142c685890b160d041ad8cef03ca29f45418931094a128c2368ce508aa176c94d87570e5201e21adc58f06790d0619e858f06820b04677833d05f62fdc2c6858904b2083c0e48b7308fe11b46724341867a0bec002858d0b12015412c820f047607245b984a30c1d0cf600288e511290bee17d8c8680f312ac02a848100f22a0217dc50700090b2e21981ed17c10b2634a813509790b0647280048227044c83542a5808e4922129c06300c2184a056d0690035029e05780ad014d034e023820709f6120c0694217806200ec5da411b8b1a162c96440a798e6029c67240b389f60bec31984f30a26150c15140358ba61a1434c9303266e16da002c005191e00d40598bf708d6321a01ac005016600d408d82170dfa21d4236888310d5085e01a82ef1941046e38d82ef183500d64148c29194a02cc002803522ee4ff4008800d00162bfc2ee927323be22e408d8253042e315c2368c5c84a72f542368bde842f162440587ff10fa158c10b85890ffe21f42b1846d09d2345a08dc58d18162fbc5d8880b0ffe1eec4318437014e301c5f9863915de0b2c328872b086100d638d86fd08da22e44354005914218dc0598ca51752094c2ef85dd05822fdc6508c4b190e322c01a811b224a134426f8c99000a3272129c6370c9a19445fb801300aa247a10bc4e91a11046e00d8113a0d210ca05bc0b717720ad463040b785620abc5f040b3914202cc97884a5016d02ce4668c87191e02dc10b8ca50166044c2688c6d014e21bc819942708d232642738c9c8227044c08d858d04a612945b742538102137c12983a91939094e2728c28842f233437e8895016e0204652821709be1364272886b0df63c7c451421781661ccc053886f206621c44038ca5016e0204a1386fb08d221ac1728f1f117a228c01d889d22761c8a05bc0b70426228205bc0b30026228463680d51086052402a84a3271a23749788bc1088a323c64580a710da07b2059cca50166228407780ad148a1a5c34286171ade321c5e08c4b1942011c61484e5132502ce45080ef042501be963847f016602dc03741f780860faa0f6c58d0b1610d20e2c0b30549050e4ae81430545061e1af835b027d060e0e1841c82ff111c24381828293146416480810a3212ac0bf86670292061c2ca858f02ca149c298852d04a640ec0e28181133a4b9c1d2847d0429071625591770cce4fdc0f6833d0956015434282171b821b344bb851b08fa19c20bfc1c502ca14642c7825302fe08540c380810a5a149c2ca833d00aa0f74194839f09e907160b285190b1e05fc129820f030e07b42968a3f23da0afa0bfc52d233a05fc0fb81c50a32163c0b2918921fe0a8604082f482ff052428c858f030e059412980810956165402a830b06822674122813f02fe25dc15041498a32163c0b28253010208ec11f8be5041e197c0b285190b1e2f94129823b041e08fc184808109561654298814921e608344bb86670102146c5f583a6867b0cf42f784850956199c26441878a3205942c792d7030e14b40e485950a4e01540408d050b06155c2aa863f0946193a0c3c78b030e45aa28cc60702ca149c298852d00aa02046b185510a324f9c60c86b889934e7498484c88d7345dc26384530d432ce427a45198aa2358c8f981650a4e14c4296805501021824441827d187a131c59c8ac5170227fc5bd8b5f0daa094428c469f8df246fc59842c98946181a150c2c921720a82343c251275507e601f81f905551a061fc8af9079229ca33cd255005a19e22a3c2a30e52151a33cc43700ba4b9226ac7650132112a037c59700dd0e7e71b839f1cfe1354742462f9dfa079473344e3901600bc317439f9c6e135c2718f8e800b00141cf4673800a3c72334c0051169153e002854e804b001401245c5800a17122dbc0050b6d112e002844a8907001424143a9800a0ea2152c0050549197e002892a811b00140464509800a142212bc00504ad12560028494852300141484149800a0522182c0050609022e002808a845300141144217800a085a32bc0051bc919560028e488c9700145d14633800a34e20fac00503e918ae0028da08a9700142a545fd800a35522f7c005182d170600285c08b4b001456c4371800a0dc22d1c00517b1160e0028e4688f3001423c4581800a2bda100c0050401154e0028ab88a8f001457944f1800a2c3a238c005104911be0028ce680f3001403c406f800a01ba231c00518dd0c2e002830a889b00144e14431800a1b9220fc0051a5d106e0028d80882b00145a843f7800a318a1fac005134d0fce002841a87e300148f04395800a)) (q (ReplayFast.packedGroup 6 0x37f40e384eb0eee148c6bc838b00260a2428084f91b3a0ce4187924f1bfa0ce40e381b1071617dc3319409187a00fc344814301160234230403f9bfa0e2c009828906720c3c2fc803f0e5e0eb424a403f9bfa0e2c009828906720c3c0d8882f0032085c01f821f061603f4093806a843f0eac230421780260aac1d78494840b1b3c0b9cd791bfa10ac009870b0baa070c3bb8c3d038e20bc144827d0cc617dc149838b036217040b9830f0672052402181d5055507f67608f5b1cee24dc7b141f389120a720f8c2db0fd624d2000c0010c5107b600087f8835f000411741a180021f0a0c2c0010fed046e000877e8233000445341139ea239f404e8d931eee4a1c6078ca681eb0194406829a80d3129c301829f14de01a2069c4cd1671033e07480b7970607c2055cdb315da0e82054c0211d91005633f8785010618dc332936f002a421c82080130ca2177c0e2867d0cca198c3338013015202ac4db40a98cfa19946a386630cce004c33a80a901570a740db823281533b247c48f770676364a044c6671a6217fc09f40838c6e004c00c86470ed2020c332892708b24dbc74c9087097e00348158d848107191c31b8013003211bc36e844d0d1501e6415813e8097176c398404992da088c15c402789d62f2a002c71717ae1b8c58a400386a6129a000c00101560cf40024001800201e40028003004e497467040278002000c002802700920cbc61c404981ea00040018c551a0601240678cfd00963404270899280970014275869b2136009e00080030da607f400080031986340c02480f518aa009c61c84e118f1009e0008003000a012c275807925b6009c23482a519ed012e00080031a06012407a8c55022633f2001c08310ea0124160889501ea1c8c2e5804b0ede01d40448ab100f2001405486fb0822029c451812b032e0f8c3f080ff000502a606788a305f625d495c82c8810702a4041804b009201d407a80050b1a163c06981191a3a334c68c80b708ae134c623850108d2343423f8ad08233034c2c780a90106012464e8c990227134c4c940d38b1e02a4041804901ea01e4002858d0b12162c6308c5b18ba033c2698c1f008e14045b789a916f62df421f847f1b1502a6025804901ea162c0548c61189e144415a8ac68153012403a804b0152113c24540a98b16144456340a789d60e42041c04b009203d4002858b0582163c6798c53197e33bc159808319d613ac2888391089e132c632818519560d1c5564083858233cc02480f518a60acc2e5804b197e020c00282c1186a1404679804901ea314c40587ff10fa0b240f64083832e04c426b92848097012c02480f5000a020c39188750e1e0acc05388a3019e1bec34d84eb093a1384976886a814f0cbc00240838b1e020c68e807908d215046864083800a0cbc2c7870f0092029c64c80cf188a134c04140a780f200142c6858b09d614441c88b710a66003c00e84a502920342024c0a7009202a408940ab8002322a054c0011916228403c8119015206bc0d0830901550126000807900922f1c3b780d31985012605380490227221c0008bd10b1e2f7c03c84690a822f52024c00100921b4c033834f00f101260008079000a046c0248c390a024bec0d5825310f5012608980f50002029c08d8c5500f2046402488ed100a1f8c0f984e103fb163c68041f380f2046401f80d103ae05540c5c191022d046e06980788227000403c8d0310ea034c5f040a781ea000403c8005022610ac44a8ce118a6046403380a9014e4bec0da8871186a32fc40388ed19e5044e03c800524ba2f3207ac07919520012069c119009202aa067c4db2842238a055c119015602a2053c89500f2046405480a7015705249084027827a011c040937d040a07cc0fe80271276062c12240a980ce4e32041c00511c6216443e82c9062e30b2001c1d719f5000600080031931012e1608c8680070b040018c86809302a4055866880070014275804b00060124950842f0b1a162404187770c4e0a4c07a8b728107000c6504049800a1c2c6504003809210cc3dd88a90bda1824025800509d61a6c450842f00f200fc08c80030032034a024c049086621a440380050106044c5dc832f18462f1a041c04908661eec42c8869100e2284471880b0106307c270858f18b9020e2198869100e202c01880490f9e1724304800509d6162c191832f189e033c05b86f125c2064414b404988661eec454885910d2211c3e785c90096001427580790efa087c11687710b160ccc19683370642012410b81130846017408d8c2f1cee30b406782b50de2020c9708619254203fc0b8837d0e7235bc1e883991849046e21988690f9e22844c684e10b1e333a089c8a1176a044c270858f17bd012603c804904de10cc3dd88a90bda1824025800509d61a6c450842f0232000c069c61921a219d437884ab254201544a08cdb01a1012e2ed800480070ecc0db400180f200040258a2b000900060018001059630d2000c0d30006507c442887f0fca219408d8c650b1a162c1a08cf306b617b40c8800108750d6e2c68cf3086e045c5e640d38006134416580d309ae33bc2c788948597000c44a807906b60b2443f8865023631941af82cb17990d7e002858d0b160174944843b19e6179c3bb435b800a0c8c65541ed800a034c19185071955034e03c800518f6) (ReplayFast.packedGroup 6 0x136c26891731f163e1434d8085068a021c7bb805921d1021e2598511256a4b8c81e40859e8604bc7b68bb309a2052c8b9819712463e2c26d8f850d360ccc7b084e1005a324402b81530fbe20e41c180598de24bb202bc197005a04bc0f081db03c6015c3e387cb025220ec17b838316860e0202bc085010e015c02c81ec84030d1c7b689750ffe2314094805f170a3ddc6198f8483ff134499e90fd01d107d60fa81250ed209840408a3283eb19ac1ab87510eba07fc040801303ea1bb429d41ff8026174c99b819a824b01542c7857f1172049410088e70ed21d8c36d90b5042a07fc54580d519be020426687da842b1da485a87630db618dc8418cc7105a28b2092c0bb00aa247c45c858f0b26291c31b915702490806009805501aa24520ffcb0b14fe2d7c1e48c6683eb193c37184f105f10796746840f14a9071e237864e83370904153418d94362b9a008c5d71056004401a4189919a13a427b8121031214b42958601235e08c40c691f30026025c119819b038e280c50389e10f4210f44f841c7893629f45b98a410186159c03f8d3283372d7424d89fa831b260400693fc8313048427b800b118d0516a0b8665098500e67138e251c5600e46f4412189ee2334005851f0a5a14ac3008607028a479c10587970f0a50a49df80ff03122d945ba8b9314922e1c72f8aa113220df4201838502ee1b548c885b51636212c03a802d058a423409091451655062624c8b7916e229045ae8b770ae2369c1e681770daa091c1be884f232216d458d826502c3222c33c41458016051427b853d0469051629f89fd09322812065cf871f0a3e2c76480391cf902c6009897c8143032c48c820080fb051498e400b919a22e42ee882b001601f4050875f0ea60c1420f851708de199499b40a18bba20ac005917711ba147c223407d838e1774415800d15fe20a49eb900f22ee13440b0818d11ca02840c4819b00fa173ca1a873f0ffa230c337880711e234841598de280fb3a14058813102b21c1c40181e503ea01f459d85351692206a0facd37056639720f2d26111360b5472e419b91ca2bfc414816127ae071c0c680a1031245dc2688e770262066c71a8fd71b6207942e582b31959066e268816115fe00e46ad89d1203906260cd81891bd611b44a88d0b1db1066e6fc847308da3bec6858ef28313403c0c48e6b1ba6171c239846d0336342c73141898ffa171c6fb847308da3be46858ef08143105c2ee882b001a2bfc807917709a20a640508df51dba39a47828f03164604c434785c70fba21f42b184b90a6a142c5a481df1dde3adc04f845103110286807842f014239dc59e8fd51fa604c44dd866f0d1e173c3ff8803250a21f445885630972147438f92550dee438c44440a181423a148068e5b02623872050d00f085e173c0fa81310142233c3838e591006202a0fac2151bc20b5422d40a18d1e105c09890551646447c0ab82fd03c2304c72a819310160f6c3ff83cf10fa49dc2b184b90a6a49545a488911c9a02840c241c7831a3e340e3818d1c25071e0c6847308da071a0b0c1612259063628884e90319071e7bf8d0b1f09066e22e8e650ffa3b6a050c057014209e20c4c26923f105862eb85f908521894005852124f504ce340822a816f045c05b40fd8a5e14a4875406b80d6193a067c691007a41e2034c715080d00160b087ad019e004c00c836b000a16b407e8a9b07e218d431c922300d103f60b080cf002600641b585ad000a1eb44c280551682062425780fd0dc22f5c64191230dc60bb42ef8dcf24a201a41eb9227074604cc31581ff01d20dba0c4c0cf02c20dac30d8415000b045c1b58161019e015409f8aff0bba1eb44148b4118323ee431c882b067e003c00240cf819e05861b58985059d033e08b836b038e04fc2fd801300321c0c067861d06d6045c0e3813f002600640b0836b0e0618743d68117038e04fc2fd818918020f4a0c4c11706d6071c09f85fb0c3a1eb4600836b0e06187408b81c7027e17ec02a859915e240ea0b0c92706060ec2067c29b05762c9ca00824103364832045c11706d6071c09f84a9022e0dac0e3813f0bf6022c14d82bb164e500423c874904820dc4439408b82d6058430e80550116199c578862081170dac0098117038e04fc371870b02d617ec0b088eb02da1eb430e829d07a606240fa808b019d071e51c822d0f5a0dac57f81c6845b0dac11685d70026006451c94091fa20d9c65e823907ca14ca116c36b22ba235210fc0c30d0d085e2318672816b205405a801d001a18e498b8055042e087c231816e843f085c31c82c7102a02d427d8938842f085c02a8639058e205405a800d0c8620641ec92d107c24f3c1a193910d8a043c1b68994823f0f6408f88de842f03bc17a421381de456a09cc5c7056604e2102c6f10cea189c10280ff0c1a19d410985af1c2d0816306849f1f11018e7c482b51b2501860d5806100c607d20e3c70b0e060cfc1f8847082e73d446c98e7d1eda115c7c2414384a21fea07ec71717ae1b8c253408b802600640a3932b0cc2022a046c01300d7015406a4039807201aa045c54b0b060e542ac851312c101ae4dd88050fc61ffc43e866f0ac615a482a403f82e613e46fe842b002600fc148806b0d0a0f0a035c42b1bfa175438581c71af22aa201fc70b187a175410281730856)))) (q (q (q (ReplayFast.packedGroup 6 0x364c764827f1ea23db44ba808785ce0a0a033c6ab0056134401d8aff03f23e240478e7d09f607a46c280af1265010e0218aff00861aac01584d1007607e47c4808f0e9239f2021c8031162201442f86ab00563e14764804300ce023c73e84fb1f0e36140f4943510f23d82033c5cf0076364c0178803116220143f187ff10fa3e14347802b09a213fc27b8e7d17863e1a021c02b09a200ec6c98f891afa238c7b684ff09ee032a015cf850076364c0158f8b0d1e010c764802f0b9e019c73e813109ba021c3ff8805100621f43f188b1097605646b8853503ae15a439c85871f0d021e0338e7d00863b240158f8b0076364c13f89bb1ea235f41418715033a023a033c03b1b26010c76480671f12202c0338f8900563e2c7c2803b1b26201442f882917fa3db2033c03b1b26010c764802f00563e2c7c28a391eda13640338f43026a021c788828312f20e6c3ff834710fa3d4493c871525e5021e7c2802b1f16010c51c8f6d09b2021a02fc05f1d91021e51c8f6d00763b24173805e80cf3e140158f8b14723db426c804314723db4764803b062a017e5b6849c808700ac7c58f850076010c73e805f1eda13640fc87491f1101860998af880bf010c0ec8e7c808700ac0219295011d010e0158f8b1f0a137401d8f89252a07e2015cf85008600ac19b818b1cf900ae0158f511f0a00ec7648b6d00be39f40308a391eda0c8c7a189750ffe04a45c283471af23c42030c03d0a0e3db202fc03b1b263b24017802b16da3d440a5819702e644b47c488ed100a1f34970800b1eed00ae0218f850076364c1978e7d005a136c0988f6d0bc244b41949011062e3e24708802102b627047a18ec91afa30241368dff0b961ffc402828f0fa20e5c44c802b1efa4104965800b243d010e01d804300be00841418d791af9017e0218f850076364c7a88b6d00c60aa419b870b225a3c4473e8f6d032e0c842f18e93066e39f47a88f430d2a31c41998345174e0dd2021c0431cfa141c7b6849d066e3b2202dcf6d00763e240fc803c80873e14098803b1b2600b40218f51032e055c3ef87070f92200c02d8f891766202c7b692951d91016e01d833d010e364a021cf8500863db402d912d1f11016e0218f6d252a3b242f083171e861a5401d8d931016172c3ff931110fa056c281913d1f0e32c47be4043893a02a201dcdfd00764a6401d842b1f16010c76485cf038639f47a880451f1223b437c8803116214749598f848087179401dcf51038639f47b6805f007a3e24021805b1e8600ec7c5861f07d63c4201dc1c31cfa017c7b6803d0086045c04081b10076134426d91731f0a0a242a282aa80773db47c4803b03c2504c0bc405b838639f402f8f6d007a016c1908f8a80b73db40e18e7d00be3e2401e8043007613940f083eb02f1014627d8060807b00f421081c300cd00f621080671ca63b242e88f511b26016c01e8e11024636143a384fb01ae015410489c1232e09740c8800500a2260c14540d793be05f4839403d9ca610840338f891d9200f402380f301ae120c057857d03d103ce02a8207159e3e1c2b581e080b7364c02d805d1e223ddc80e84c50c0a01c42108067042a080404081a703022f143a3863701e6331c0bf8844842b36140f4804725e2185c8a342018842019c7298f891d9200f4210901d04021d1c1898f8503c2077c26c905906463e2a100c4fb05ca2f1410380471ec210148f780ef03ea04ec33640679ca6019c73e41f99eda364c304803100423d4403181e0810b02141a38f1083c33db40f08e7d0b92127476480211ea207e47c583211e8604bc51b8bb30322045c6c941f98df2216a0f0cf6d0b92108c24e885d1d9222c418f83371e863e2c348802119823d420edc7c511c5062e26d92951ed9056e70881e306523d82048c05f011e1c2c2ea8f6d02b63e12047c5d31f163e1402f8d931eda173404780910042056e76484db093a3f4414140919eda3e1426d81311b260e3c7a8408f8de21c540488f5080bf3db401d805f1f0a023c7c585cd02b61bc40c5894e82b7017c7c2808f1f163db426d83010076502408b882f032206c4169853508be07a43a381f911e5017e02f808f8e1600fc313405f9b3a3db47c584e50b9a37f47a883010076017c85f877b022e0a247a185fb02b5017e7648f6d1bfa3d446198f77029625d404787ff0b4e16c42d985fb118a3c44100805f1e860d140a384390ca1023e7648f6d12ea20143f187771f1613940478f85022e0644615812b025e3d0c0adc6a701fa4402047c18b02b5019e7648f6d12ea20140498067011d024e7c48f510f9a3b240a58d9302e6332c0cb898d122645cc7bb8f110a220c4c224408f9d923db44ba88031162024c7c5814b011e1bc40ed84d122e6136c7c2869b25d9076e24e8f6c811f3b247b68975100622c47c480931f1620043de87ff10fa17441de92ad25563e14285813109b612dc0478cad0b42159c3088f870cea2ffa049cf891ea23db476485d10df2147427283bd1f0a4ab466540679f123d447648f6d12ea200c45885d10076179c0338f8b0df21a7c27286b50cea1ce435740679d923db40ed8067022e024c0c8800f02b6029c7c241db8b663e247648f6d12ea201442f814b077a1bc483584d125da45ca043d2e11eed01667c48d93032e00b47a1812f02963db42e48bb31246) (ReplayFast.packedGroup 6 0x18dc0368845057a16ac2ed80850a5e12bc07e808703d62b12043c5fd2151021600982ad0c6e20bc22f8097035602142bb92d6810b2b3400980839a3601e64888e0680db191c03c806d108901e6009800d038a01e2036c665094644c2031c7a700261a34394866523f6018c22a80190d821b2c1498f2880c71e9c041876a80bf2f7456587b70cfe1a1428d840c80b71ca42bc883280b30f7ca1240579c1e349c70b8e0d1c320a1c2e38c37206e1d9a023c639220a0b1a021c0130c0d00f6725881080771ebc60a4037860214c404b40338ca637b40198e608057199c331866511b64dba013c7a10f3e2c12011c51f15b90076009840a8037125c0c440178cb6038408687d305c1003e0158027003e00ac00d84d1004e003c00b8f8b1eda139426f8e7d1f0e00740238023187a335c3a340239eda006c01584d1004e003c00b8f8b09ca39f426f8f870e224ecc059401d80363db401584d1004e003c00b8f8b09be3e1c2728e7d003a008c38887150a5202cc7a88fc11e3e022c104915d276e2704512402380363db401584d1004e003c00b8f8b09be3e1c2728e7d187a189ca0490fd0a86125200bc70b0eee09f48cc82930c4d003e015801d0a2a006c2688027006e003c0958023002e04f40a380c91cfa00eca0493df1eda45cc2728f8b0a9a095a00ec02b0036134401384cb007a003c095801d002e050409e803b0c4e5024299814900261ecc1ce912d01a235ec3a3403b8076364c73e802d1e86009c385871511a63e2c0218f5127ea3b245b6830d1e2100f600d84d10056132c013803b21d61a8c61e895b04821c5400f8088806f17e4288927d0882005c87585ab0d4630f44d78240804f006c01b8e7d004e00f402b8f8b09ca002c7b640578076364c7c48ec91cfa1344015880b100a1a6c053800f1456024c84d9172807b006c268802b004e14442658f43006e39f47c4803b1b26010c716832d1ea2113c0318084804f00dc7c4801b0076364c01e8043065a009c15a8f50808739f400d8f8b00b63732013c01b006e00f401d8d931f123ddc73e802d09a200ac648832d0bc63d440898197131a142c3e5802709961c1c0958f4302a60ccc7b081e303ce384402b9011068e0164788403d9cfa3e2476485cb04ce00ec6be8d931eee0174209802d005612b4648880b02c6138c3ff8805100209340a781930f761f343de87b906a20374052809f03d900de7c4801b09a200ac01d8d93009a3b246be802f00be3d4401e8f6d009e00dc7bb804300cf1be4967405f9f12013476485cb007635f46c981ad00be011c70881231426279c03b816b01ad017e1978f8b035a3e240268ec90b9600ec6be802b027a006c2688d9319220c9c18a816f1ec23d0c02a880b0d22200c458805f0a22019c359873d0e76202c40087bd128616742f485eb0001019e26886f10d6242cc570405f8076364c7c48ec9101620043de88050f9a1ffc3dd85cb005e099c6be802b095a32447bb809d02c6104c1f38437186e227c1a886f30dee19743168000808728ac7c5401b808639f400d805f009e00ac276842680bf3e2401d80668037010c73e803b1b2628e47b6803100da021c378870b1f16173402f801b063e21749748f42810f01b40218e7d1472017c2ec818280bf3db401d805e80db00ec6c980431cfa28e47b68031065e0cac7c58ec90d4a218440383271ec2430c44e849d1c223ce4141881901de01b2021c03b1b26010c0cb8f51004200ec6c98043032e3d44047802b1d9202447b68087093902460c884e9205a048c5c1408f8076364c02181971ea206540c9802b095a32447c480211d92023c04887071eee0274405816312861ffc3dd9289086e4914071888d11221f5c0c2812d021502460488f43005614447c4803b1b26010c0cb8f5103223b2404785cb1162332c27485330de21c3c9388f8a812300ac2888f890076132c274806783f2332a021c03b1b26019c76480911f16010c09c8f88808702bc015803b1b2600b4021870700ce055c0978f430256055405484cb0196149c50a40cb8d4e09d41418b6d0bf60d4c18885c3061e4374161890e81533b24015803b09d2139c7b68f87093a079c05440af80ce02447c58ec90076364c09c85d31f1102a65b683111ec102460338ec900861c1c01d8d93005a055c0aa812f1e860c5c5b6849d063a3db47b0925d0519019e02187070076364c01680670642055c0978f4280cf00ac01d805b03f23e242ec80670076364c0168f8b00b6006c42c87bb03f23e242ec8f6d00563ddc4918f430122132c521850b0a5241d47e88f10812300ec02d81f91f121764010852b0839010e021808f90ba200c015803b1b263b240478f8b09d61a6c04885e110163e243858bc90c4e1b44007877705264662048c6a51ed9023e764885d100600ec6c9802d137635f41418b6d0e2a067400d404390ba00ec6c9802d0056010c7c58e2d0037006c7b64067889e0b4409f87c080b738b401540438bc60cb401d804300b61c2c20e4043805613ac94a402b807600ac26880431f1613f403385e303f23e24385841d0042019e01d8d930056010c7c585011cfa00b427e84d100ce3e246be81e080cf00ac0218f8b0a0213f40488e7c808700ac01d8d930086019c764827f1ea2023c27f8e7d137635f414187150339023e0338043005600ec2688ccb0076)) (q (ReplayFast.packedGroup 6 0x8400e80ef0102125c1b582eb036e2b2c037817b07762aec24b8893094a196201ac043006901be5068a95166e2a3a036c30123364c0c6888263045100d68d99303245a193c00e80ef006a17cc14e4035836e110a018c03701aa45dc7058d270062006401a8e170b1e385415f806f1c1a01b4255836908ee386421b84df015901b60378e0d0b2a163c2cb8e0b0062385c2e4867f27ce316482088451ab2380c006809b00da09ac10b8e130156375c098838c8167163c70a8019006a385c2ca859709a214b428f80d10cfe4f9c06b88e515fe4f5c41484e9016638646f382871bae384c2b88cc881af0afc7058c5927f621146ac8245038a063c6938345030e076c2a38dfb11ba08a2068c4d1003200d470b84ab0c9e11dc39c80b3057e382c0e786371c1a19342ef8de714161a9442c88610f76201c21b8b311a4e45d470340b391ca2bfc9eb882909d238646f38d271bae17c470940998466003a029c0530f4e0a8404c87690739026602987a700e60e1c1508021029206b42a880810c8a191c3d380191e521a2c2d986c3246e0aec04c8307265606dc2bf9177167201840fe40738e2a113404e4053804202040a487b301ae125c1ce80d5035a22e40298527034a097c2a88019016610249f3890921521a2c17983f10cc6289c068811507721b6411d80f500e5035e0d6800f0a5a14c460c845322ee1544040858f09464cf427a40d19c123ecc68d40cf9496276c50982051491032e06a8e148193093c6948cd4815f416c268857d09fe02bc6fe871500420c9c59e8edd093a3f22057d05b09fe15f436486f109a23e947e28faf06360cc47cb80cf1da9014602892f8813b02cc065809d001e37f438a80c90042004c00c85d30cfa191424a80af255e0d5c61e82730e5203540bd8fa9024e366a065c09d0e2a06cc059867d015e1712064c7152812015479140b38e2a2e2a04cc099134902be2fb9100814f2e4c1be8b648123196c581407b81020b3a031c90d05620abc69a405f86fa05d41a487ed04f648f406d8cf4805b04943b5402380460154016856b159d00b6562802324fe193c0118acf005a1574418938b092e279c55d8ac301c6474454b402d959e00b42b58ac4805b2b3c011852b159a157400e80810026075c2b2805f1426090c1be8ac90a3e07240318091109e1fa444588cb158e2b2c0bb86d50a7249148178cf5005a41545de856280bf2b242958acd003a020428f8abb1426017c563406384aa0eec349405f8daa093c1be88c91102052c1dd85608047018c02f801d0102004c07f80c90c2a01ec5608a6315be286454e824b0f46370c0638023109e0b64295888b159a495436a86df0a720d34440407b80c6017c00e86150102004c07f80c90ae202bc52f8a0914ca14ac3cd8177159a1b5452b834b06fa093c8c889691102213c0b0800680bf296406480630ae227b401180c30a5627b4692855d159a017c8ff852d1582185450c86df0f4205dc053800703ba01ea02fcacd13da125c02f8ac10c2a1e848c280b3014f092405340c980c6349452d857115b502ce2968a18814f037c071837d01221b5429c884f10a6050c44081031116029c676925480f705dc1f48249035e214c04880b280c71ea42ae806323ce00742af406394b2159c564806319760bd4206406394b215b4562852d1426157452c856d0ace147c29680630e722aec56589e712922534563849f0f46030c0bb852b159a0b3c2ad86d5070a0dfc0848687000e214c305807b00ee03740a680a70f720fb2031cabb158a14b45098ac913ce14ac28f80c30192125c03182328193147c12587390a562b341be87a1158e1b5454b93a702ba0e144af82d9085a214c33780a6816714ac56640af8a3e2972054cdd707123862053c88f0fb21434113821b021502965aa8e44813f0174088409d8d0a46ca045c25b011500ce1aa8032812717647494091849e08f2047c11705010116022829881170ddc2d1408980224af2043c2ff0b09020e124810080db192c14a403f85fe0d8201bd3d7022e021c2688085010606ac6fe93c7007e00dc7a58e7511de045c0c88b09125e35cc0db8f53076616ec7974037806e020c0368676810f00dc0428083022e06ac0368dfd278e00fc8f680870cee1c22043c1170322021c04086cd16160d0c2dd82911e5d021e4778b390d9a39d47a58d731ea5021601b85d32766045c0d58081278e189ca0491010d0617dc47a8f23089a0fdc13984608107045c6fe85310106174c0e840838106052408b4083822e068c0368dfd01060ffc9e3803f0356020400c8a4d0cae0d0a041c1171bfa4f1c01f81ab010220bc14481a30362193c02a921101064c0c8bc805506860cfc1ec875f0ea60d7491982e90546451c0ea936f09561aa2041c055022e14c404093c7104e020c566406d9bfa1032032cb8f0c820ac4232403f810e004c08b81b5003200fc03680650856142447a8085039501b604383f3022e01942ed806d037d021e08b80650a5a01b432a40658bb6019408b81b5010e020404481be810f09c42d98087053d022603290e5076607dc3a58757083612243b280990ec6176c04b9175010e2aac23040878b721a74792406d860245d463a876501321b1422587630bb64f5c04b88f50356021c03682be810f2bbc2304085802606dc04b81a3036206ac417828927ae) (ReplayFast.packedGroup 6 0x44ec167815f02d20594875929500ae2c2c58080e9002a163c007405786d6015c5b380c100f1015e002836b002a4dcc007805100f2163c07480e480a3281c5968d1f150d00f601e82ce808f00fc2d2403d80620014040816506d6189c0198edf179e06da019cacd13ce2aec68d93a7153e1e8400a909c8063001433b836b059e189c0c88081030200dc9c7820d04be149c015848d01ee01340188d2d159a279c55d8d1b14b21e844af8e171c1a138c6f34031859e0204002801513f6127c5b2402b966a2a5a00ac2cf0292020400a867706d60034015837b159e296430a8da710a61fcc3ec85710186020c0f78107029600d2015cb9702922a1c282802a802b125c3d48055059e02041ce8575001a005424f802b800a2e4a00ac7a106f62964564843d152d00364f3837b140d002e124825114ed001600980190006007c3d980050ba619f40cd8085008e13ba002c01f001a004c002814901aa00cc005802b0a1d002e3d9800d092e00140a4801f000610340054005803e003424b8003081a1ecc009800501aa00c4005c68b0026247c06a800d092e002c0198a51002a0e4c5a54033892e1d1a018c01f001a125c015850f0e8d00ae006849700160512002c7b3001a125c0058dbb000a130c332850e800b004c006849723e6007c0058003282e00ac5e28005151500ae001840d001a125c9c5801300aa007c27a802b003247cc2848c190f6636ec018803322760b941a140338006103400684972716004c02a801f001613d400c91f30a12237460c87b31b7619d401985df044900ce12c803300fa131c07681370a261662019c03311de352c5c7864108ca0194039808a8063266c069402b80260064006849723e6142402a8c1927161ecc6dd801f0016000c206813f133641ec02884cd1692505c350400d801a128c007400d806e007c01585df01b2003489d800f0b1e418a015c00f0d0a000c76f8013152e279c206802b018a015404680b30061002e001803d2806015c01e800b13a500f601b866527ce000c2e9868303364abc31a8471007a407402bc01f027d002e00980190006191c00580570cca00dc09f8071123610c202bc00b0006500c01b813e808b27ec4f3837913b5010e0928ab680731e0c2898582805f006c0074029803e2ada013c7a3004e2c1a00dc01f00360c040788a7a803f2394004401b8006007425280812276010c17784cf016100462fb85f508de1aba004c8b900364f5c466800300de007c0088aff22ee4ff427480450046015c0048dcb1ac20ac46d2401f80364f5c46685dd22ee20ac274848e80372bfc8bb801b005e4f5c414800b119a000c26884e909ee4ff4006801f1daa2404011401fa01e00e400f8f0500523c1a01cce6b1cd200a615a8022803f065c00f8df31dfe3bac31782b5013d007e0cb8b4f05a63c0c29a853716923bc200dc02f10522334001912d003e220c2148aff0022134400d800d00523bec77a8ed31be2399477b819708da0b4c7768535169100be9eb800304ee00bc01c912d0022006c5b64039800600bc13b8900805f18c48bb802309ee006c017800300ba018c01c900d00224012031d0070022400202ecfc300223eea01cc68f0b9e13dc00d84d1005e20a4485827f0e72200c45886b70de200e48018eab0112065c942403989ee006c2ee85a90c9100be01788290016233400182b30b9601b4318917709a213dc033806300ba1a3c01c827f24ea330201cc2771cea00e405f931081170acc304802f113620043de859d014a1be408283e31d0901ce61b90e71152126c66e406d8566008a033cfc518f23a1202ec06300ba39d40338e9e80bb099c4dd805d0ffd018e7df80671fe5017620b8131169e1ee402e8fb480af018c5d6405381561b32025c1e51ce9011e2fd813e806b01d463b4021819245c402e879d07d24c7c92a83850daa171c61b85ed0d5a22a43de87bb113e0704455865d0235000e01a82f5006a011c02a891f00a600d40018047009614ac8bb862300422eac387852b00aa035404b836b016e0a1c0548023274e02bc7004053808e015401a80d50006003c029857f02423612029c04b006a000c3118057011e011c02a80d506d6014c067891f1c2e090c04a937326a5015e5d5804680a7035404b8b83122e039469a404b808e01543d48003006a006412f852d0c46239c8bb809b0a62166c29381ad0a1215d42638b3901aa245c0728e16808f000c327402b952e2aec4f38acf158608cc31e400380da00d49f38003036e026c04c400380e601b49f3940300060c943d98035012e011c08e86750cc202b4015804b01aa247c02b404780061ecc12c80470f1619fc04581fb23e5011e03687b30239000e04e803505ea00dc029802101a21ecc01a800f226e2424345800303e6011c015884302f63ea469384671b21034604d87b3006a41dc0db8098815b19fc007409b806a0bd2039c03522ea014a037c5dd0036109201ac07300420074040811701de004c01a835923de02ec021806f01361e2c1db93a31f662b2c55d8a9715660b5c84f8a9e813700740408117006a0d64466802100de0b8c021807301fe026c6d793a71b1a3b049d48f0c8137084c0408117006a004c1ac934123de4c0c1fa829c806b004c01a4073802600d4009864f06b20b944de406f8c4601b63418072806b00d4036803505de))) (q (q (ReplayFast.packedGroup 6 0xd4016403fa7661e9438182a30e521cac002895b00d2015436280370ba60d5c2958531084a07fc01f80611b19009e33a8026804b00140124067800a4e12032c00327b1018e001939080bf001496a405d800a3a5201cc78f00710046002801080b700141b44057800a419a028c0052101013e49c811e809703dc530400d800a14b400640218042001a024c003081900a600286228033331c00c8462804314fc24c80208027127c014400d80260032022c013008900fe0098b828033006407c403d803238a201dc01313b100c60098fa8805f004c4f240298026279a010c01313f9007600984aa8037004c06a40198026006200bc0050c99003611b8b7e801700145654007800e0034524801700362a149f5800a8037000c0eb801b0075005e0188b95001a29240038003003a2dfc00b8a8502a2091c2b7801b16ca42d41ea8b57078e00f43f8401b80622e5400e8b7f150a15bc588800d14921e74010802f0092281200bcb1100622e540068a49000e4fac5b2824f002e15dc0144017807e052c0068a49000e4fac5b2824f00622e543ce840310a6212412c8003003a2dfc4bb8d0f0a4a2d5c00d8b870a922e34107919d1a0a005a01fc00d1492001c9f58b65049e00c45ca879d0806213c01ec7e90a4a06640bb8b8680632c44858805517362d940068a49150a091c0038003003a2dfc2b680c7261e1fbc42683fb24de1b8c31185be801b14c4003400b96ca0de45654007801a2e4c0058b650f4200c45428003003a2dfc524806302a216f40038e75170e05d45a2930720b22d5c09d831b06460efc396804f1f3e137c7d3400d80622a14005800d16c9002e00190b500160f7c5ca40318292000c018915d00c500c65c9801d16fe000c5248055172a1ac4299803d216a2d941278ce900621b5c1e08b45260e2d5a01ec00300aa2e545c983bb006200ee2068b64806300745bf86b114920ff41278ce9109a1dcc45f856b0e8900a64b28b8c803b00c45ca857f00622e543d4802923ce0072014c01b003b28142958b9300762a1400e8b65006214b4031815d109e232c44587e9109629241258029171a06f49b983e909a2147c5c38177070a03248b884b1263e068403b80e30f7d00c600e8b6500762a140148b8d0ad200c201dc01d16ca0524524824f00522e3402a8b950a56018c4b28b10803b181c0148b11171a2a140058b950afe00742b380c7019500c612583cd05b900a6295803b0062002c5ca80550a5a15cc07f806300060354014403b8016016c5ca4031940a006c2058b650062082c5ca4031940a0204524802f0602006c4d9824f004209540e4857b02da02f410890271622130467c8031109e14ac5a287e9106a232c02f8b928043093c3ce873907f22a8420088530fe62a1401d803d00422dfa01ec56f261d0086542803b12060fe439c81cd049e1e745508401109620f442788cb106a222c3f48855136226d4268851f0ae62e1c2958b93014e14e4010924500fe12b402f924f059a36fc5ab403b8176125c54280c306b22812009c0130c9e006c00181f5137900d6167803b146500ce59c86cc80630334050402b800a006c035401793ea2f2c0254015800a193a006c00d07922c42006c00d26e6020450280c3213a461459580e3002a2dd2006c081140a14fc0068aca802b0fe40188081140a4dcc00a8223002d00560408a05002a412c902400d8102281412f937317260fe41bd800d01f600ac11181b9002a267497f402b8102281400bc52d16fe15b415c8b10802b487c24b821e801b2e4c5b2862726e6000c5b2837b010228140618081140a2cac0708b651b8e381c89d890080171ce4327400180560b3c0408031000a00040eb800d16ce2c945b289fb0f3e196c070800b02e1003600081d7059e02040188005002a4dcc028837b006500060068677059e06040408001006200141b58035002e00549b98149150a2784538803f050a429a00bc4a114ed003633b82cf030200f40188005001a00d400b8b6716ca29dc1e2805516d1005e01882cf000a020433b8181007a003401a82b7002a08340a48075150a27841288016806b2c94596837b153d003604080050cee0dac0068b2513ee00549b9803512bd00360408005001a2d94502801526e6347a006c081001a27ec24f8b90801b00545c8800c800300c433b836b0f121c643c5805709223a9402e930705fe1cac043836506c6205c11f828500c600045b38a4b002a093c1e5809080c700149bb40018f32000400a83cb0cf6087404840018cb60fbc5b086d5037600045ae84970925017624883ef1d4a1c64002867706d6018c02e8067014e0df432d879f169a0adc1e288170e522d8c8bf8841107e208408c82df0daa0a1465e8b6080af00142c080050cee02040c08057007a0dac032406796ce2e4c596821916b101963c4917b1aca1e2c0e34063947a292410c8a3a80af0b3c01e867706d600ac031805700ba268c17f803f0f1207dc51f83b480c70dac33b803d06320d840fb8c7680af0dac33b80050032018c018803d1ece015c0fb938f1b1a0ad40194057868a0dac5188f0d06423da402b85c70df2028c6c64063a812024c2ec8ad280af0d146ce81f70832015a02ed3a300aa2d6a02bc1b727ae3d9c7ae8f0d1eb639dc1b98920807b0dac33b91670062001401e831f066e41641b0847b00f6) (ReplayFast.packedGroup 4 0x64011852d0a62003c031800c801f000c511400d803e3612002c04d00520014001801f278e0044384800d001e00ac01040118006149c0a4825f081a007c002899f0a5a0ccc0738f491452080a002c36b003e10349e380050052267c12f85270a5a14c463b80e700ce014a002d3c7003e0014014836b081a149c296853118ee132c01940058352177c0028011006a004c01240358a621892002d3c706d6103400f800501d600a4296853118ee1b32014c0150027015400f801b00261d1c6c28e010c6e1da405c805d02f5004e2c7801f00aa006c15f80510026000c01a80208027015400d801f0ec6016c15f400b806e00a400240079b32363c26f91dc800b001c00f800f0006103489d800526d200042988044800b001424f800e800f000c0058edf0026003a002c005000d00f60028b10803b001400e4035881a00d2011c14900350086021801480173b7c0054019835a149c12f814902ce057c298819f0046163c2c8803f003216c42dc8553000a1bbc01e8021001d00f62d8863b007a11540ef8046807f008c2c7822117c61d1a01cc0050c4d008e014803f0a62008c8dd8000804700e45f181ab06620cd476f80e90046334201cc5270a6205a4265815f00724c8c01f840d0ced00fe1108be3156d00b601f80030a62016436287a517ae)) (q (ReplayFast.packedGroup 3 0xdc85a800114ca043c0268edf152a00bc54983bf01863822003c0050f520154395876b0036176c361800103e229940878939064608ec17884890fcd0016000800d0012001400591770eca015407480eb008200c4003400d800200145858005001645dc3b2801901d5002658580058d9e14ac000803d00060f84013805514ca006c296857f00161ea428f8009003a0014010818d199a00ea002c04b1b6a074c0274001805214b42988049000a0064000800300ca017c19f400180460034002831100ae00047978bfb1329003600c80050a4e008c0bd852d0a6218e4007800d0f5202d400b801d0bb61b6c6da400d800a) (ReplayFast.packedGroup 1 0x150016163c02a800700022994002800b0f52006c00180b5021e1cac98c8fec800f001c001c005005a00e402a80030036))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28445 : (runProg 6 (evenMask 217) (s28445,get4 s28445 0) p28445).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1.H4 := by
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 45] [30] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h24 h36 h38 h84 h86 h88 h90 h100 h102 h108 h112 h118
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u44 := (R u108 Z2242 108)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s28445 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3489,Z7819,(R u1 Z3 1)⟩,⟨Z711,(R (R Z4862 u36 36) u100 100),Z711,Z711⟩,⟨(R Z1630 u24 24),Z6062,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2634 113),Z6929,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R Z163 u36 36),Z3703,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z889 u26 26),(R (R Z5151 u36 36) u100 100),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z2006,(R (R Z6358 u24 24) u88 88),Z2006,Z2006⟩,⟨Z2891,(R (R Z7091 u24 24) u88 88),Z2891,Z2891⟩⟩,⟨⟨Z357,(R (R Z4012 u36 36) u100 100),Z357,Z357⟩,⟨(R u90 Z1264 90),(R (R (R Z5363 u36 36) u86 86) u100 100),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u108 Z2178 108),Z6587,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u108 Z3100 108),Z7282,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u79 Z544 79),Z4360,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R Z1415 u26 26),(R (R Z5772 u36 36) u100 100),(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨(R u112 Z2387 112),Z6785,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R u127 Z3248 127),(R (R Z7542 u24 24) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3540,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u15 Z731 15),(R Z4941 u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1712,Z6107,Z1712,Z1712⟩,⟨(R Z2695 u84 84),Z6974,(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨(R u1 Z207 1),Z3767,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z969,(R Z5214 u84 84),Z969,Z969⟩,⟨(R (R Z2055 u36 36) u48 48),(R (R Z6391 u24 24) u88 88),(R (R Z2055 u36 36) u48 48),(R (R Z2055 u36 36) u48 48)⟩,⟨(R u113 Z2953 113),Z7148,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z401,(R Z4122 u84 84),Z401,Z401⟩,⟨(R u90 Z1323 90),Z5436,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R u108 Z2271 108),Z6713,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u63 Z3128 63),Z7352,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z599,(R (R Z4516 u36 36) u100 100),Z599,Z599⟩,⟨Z1471,Z5903,Z1471,Z1471⟩,⟨(R u49 Z2515 49),Z6819,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3271 63),Z7635,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3594,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u79 Z752 79),(R (R Z5013 u36 36) u100 100),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1812 u100 100),Z6147,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2744 113),Z6998,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z261,Z3848,Z261,Z261⟩,⟨Z1048,(R Z5267 u84 84),Z1048,Z1048⟩,⟨Z2116,Z6458,Z2116,Z2116⟩,⟨Z2997,(R (R Z7204 u24 24) u88 88),Z2997,Z2997⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4192 u84 84) u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u90 Z1339 90),(R (R Z5611 u36 36) u100 100),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2326,Z6737,Z2326,Z2326⟩,⟨(R Z3198 u54 54),(R (R Z7491 u24 24) u88 88),(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R u15 Z634 15),Z4624,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1504,(R (R Z5975 u24 24) u88 88),Z1504,Z1504⟩,⟨(R u113 Z2538 113),Z6859,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3325,Z7677,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3641,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u79 Z792 79),(R Z5071 u84 84),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1923,Z6223,Z1923,Z1923⟩,⟨(R u127 Z2834 127),Z7043,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z308 15),Z3879,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1153 u24 24),(R Z5312 u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2154,Z6535,Z2154,Z2154⟩,⟨(R u127 Z3050 127),Z7249,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u90 Z491 90),(R Z4282 u86 86),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1388,(R (R Z5711 u36 36) u100 100),Z1388,Z1388⟩,⟨Z2354,Z6758,Z2354,Z2354⟩,⟨Z3219,(R (R Z7515 u24 24) u88 88),Z3219,Z3219⟩⟩,⟨⟨Z683,(R (R Z4758 u36 36) u100 100),Z683,Z683⟩,⟨Z1542,Z6019,Z1542,Z1542⟩,⟨(R u113 Z2575 113),Z6897,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3417,Z7747,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3498,Z7839,(R u1 Z18 1)⟩,⟨Z716,(R Z4904 u84 84),Z716,Z716⟩,⟨Z1655,Z6070,Z1655,Z1655⟩,⟨Z2647,(R (R Z6948 u24 24) u88 88),Z2647,Z2647⟩⟩,⟨⟨(R Z167 u36 36),Z3718,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z925,(R (R Z5156 u36 36) u100 100),Z925,Z925⟩,⟨Z2019,(R (R Z6366 u24 24) u88 88),Z2019,Z2019⟩,⟨Z2902,Z7108,Z2902,Z2902⟩⟩,⟨⟨(R Z376 u24 24),(R Z4058 u86 86),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨(R u90 Z1271 90),(R (R (R Z5374 u36 36) u86 86) u100 100),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2187,Z6607,Z2187,Z2187⟩,⟨(R u108 Z3109 108),(R (R Z7293 u24 24) u88 88),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4430 u36 36) u100 100),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u90 Z1424 90),(R (R Z5777 u36 36) u100 100),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6793 u24 24) u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3253 127),(R (R Z7549 u24 24) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨Z35,Z3555,Z35,Z35⟩,⟨(R u15 Z737 15),(R Z4951 u86 86),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z6115 u24 24) u88 88),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R (R Z2699 u84 84) u100 100),Z6979,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩⟩,⟨⟨(R u65 Z221 65),Z3793,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z978,(R (R (R Z5237 u36 36) u84 84) u100 100),Z978,Z978⟩,⟨(R u112 Z2076 112),Z6410,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2961,Z7162,Z2961,Z2961⟩⟩,⟨⟨(R Z405 u88 88),Z4138,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u90 Z1327 90),(R (R Z5466 u36 36) u100 100),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨(R u108 Z2278 108),Z6719,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u127 Z3153 127),Z7385,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z605,(R (R Z4562 u36 36) u100 100),Z605,Z605⟩,⟨Z1483,Z5919,Z1483,Z1483⟩,⟨(R u113 Z2526 113),Z6826,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 (R u112 Z3293 112) 127),Z7644,(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3613,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u15 Z760 15),(R (R Z5018 u36 36) u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1817,(R (R Z6178 u24 24) u88 88),Z1817,Z1817⟩,⟨(R u118 (R Z2800 u102 102) 118),Z7009,(R u118 (R Z2800 u102 102) 118),(R u118 (R Z2800 u102 102) 118)⟩⟩,⟨⟨Z268,Z3859,Z268,Z268⟩,⟨(R Z1072 u86 86),(R (R (R Z5272 u36 36) u84 84) u100 100),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2131,Z6467,Z2131,Z2131⟩,⟨(R u90 Z3007 90),(R (R Z7208 u24 24) u88 88),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨Z455,(R (R (R Z4213 u36 36) u84 84) u100 100),Z455,Z455⟩,⟨Z1355,Z5626,Z1355,Z1355⟩,⟨Z2330,Z6741,Z2330,Z2330⟩,⟨(R Z3203 u54 54),(R (R Z7501 u24 24) u88 88),(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R u79 Z648 79),Z4652,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1514,Z5986,Z1514,Z1514⟩,⟨(R u49 Z2544 49),Z6870,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3352,Z7693,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3651,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z5086 u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 Z1929 38),Z6283,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u127 Z2846 127),Z7049,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3885,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1174,(R Z5340 u86 86),Z1174,Z1174⟩,⟨(R u108 Z2164 108),Z6546,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u127 Z3061 127),Z7256,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u90 Z501 90),(R Z4290 u86 86),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1393,(R (R Z5716 u36 36) u100 100),Z1393,Z1393⟩,⟨Z2358,Z6764,Z2358,Z2358⟩,⟨(R u118 Z3223 118),(R (R Z7521 u24 24) u88 88),(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩,⟨⟨Z691,(R Z4777 u84 84),Z691,Z691⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6030,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2595 49),Z6905,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3434,Z7758,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3521,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z720,(R Z4926 u84 84),Z720,Z720⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6079,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2669,(R (R Z6952 u24 24) u88 88),Z2669,Z2669⟩⟩,⟨⟨(R Z189 u100 100),Z3724,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z935,(R (R Z5195 u84 84) u86 86),Z935,Z935⟩,⟨(R Z2027 u111 111),(R (R Z6373 u24 24) u88 88),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u49 Z2921 49),Z7125,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z380,Z4080,Z380,Z380⟩,⟨(R u90 Z1315 90),(R (R (R Z5379 u36 36) u86 86) u100 100),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R u108 Z2217 108),Z6639,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u108 Z3114 108),(R (R Z7313 u24 24) u88 88),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z565,Z4464,Z565,Z565⟩,⟨(R u90 Z1436 90),(R (R Z5782 u36 36) u100 100),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u112 (R u108 Z2492 108) 112),(R (R Z6798 u24 24) u88 88),(R u112 (R u108 Z2492 108) 112),(R u112 (R u108 Z2492 108) 112)⟩,⟨(R u127 Z3259 127),(R (R Z7561 u24 24) u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3561,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u79 Z742 79),Z4980,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1785,Z6127,Z1785,Z1785⟩,⟨(R u49 Z2719 49),Z6988,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3823,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z985,(R Z5247 u84 84),Z985,Z985⟩,⟨Z2095,Z6422,Z2095,Z2095⟩,⟨Z2977,(R (R Z7174 u24 24) u88 88),Z2977,Z2977⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4150 u36 36) u100 100),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u90 Z1331 90),Z5591,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R u112 (R u108 Z2287 108) 112),Z6724,(R u112 (R u108 Z2287 108) 112),(R u112 (R u108 Z2287 108) 112)⟩,⟨(R u127 Z3164 127),(R (R Z7400 u24 24) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u108 Z609 108),(R (R Z4577 u36 36) u100 100),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1494,Z5955,Z1494,Z1494⟩,⟨(R u113 Z2530 113),Z6838,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3297 127),Z7649,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3617,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u15 Z766 15),(R (R Z5057 u84 84) u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u38 Z1879 38),Z6194,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u118 (R (R Z2804 u86 86) u102 102) 118),Z7016,(R u118 (R (R Z2804 u86 86) u102 102) 118),(R u118 (R (R Z2804 u86 86) u102 102) 118)⟩⟩,⟨⟨(R Z295 u102 102),Z3864,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1082,(R Z5285 u84 84),Z1082,Z1082⟩,⟨Z2136,Z6482,Z2136,Z2136⟩,⟨Z3012,(R (R Z7214 u24 24) u88 88),Z3012,Z3012⟩⟩,⟨⟨Z472,(R Z4226 u84 84),Z472,Z472⟩,⟨Z1366,Z5661,Z1366,Z1366⟩,⟨Z2341,Z6747,Z2341,Z2341⟩,⟨(R u118 Z3211 118),(R (R Z7505 u24 24) u88 88),(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨(R u79 Z659 79),Z4698,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1522 u26 26),Z5995,(R Z1522 u26 26),(R Z1522 u26 26)⟩,⟨(R u49 Z2551 49),Z6882,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3378,Z7722,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3670,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z5128 u36 36) u100 100),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u38 Z1937 38),Z6310,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u127 Z2852 127),(R (R Z7068 u24 24) u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z335 79),Z3980,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1180 u88 88),(R Z5347 u86 86),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2168,Z6558,Z2168,Z2168⟩,⟨Z3071,Z7269,Z3071,Z3071⟩⟩,⟨⟨Z512,(R Z4306 u86 86),Z512,Z512⟩,⟨Z1401,(R (R Z5762 u36 36) u100 100),Z1401,Z1401⟩,⟨(R u38 Z2368 38),Z6768,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u63 Z3235 63),(R (R Z7527 u24 24) u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z697,(R (R (R Z4789 u36 36) u86 86) u100 100),Z697,Z697⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6042,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2607 49),Z6910,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3454,Z7770,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3531,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u15 Z726 15),(R Z4936 u84 84),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6090,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2673 u36 36),(R (R Z6958 u24 24) u88 88),(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z3741,(R (R Z193 u84 84) u100 100),(R (R Z193 u84 84) u100 100)⟩,⟨(R Z964 u84 84),(R (R Z5201 u84 84) u86 86),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u38 Z2033 38),(R (R Z6379 u24 24) u88 88),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u113 Z2943 113),Z7133,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z392,Z4098,Z392,Z392⟩,⟨(R u90 Z1319 90),(R Z5391 u86 86),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R u108 Z2224 108),Z6663,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3124,Z7336,Z3124,Z3124⟩⟩,⟨⟨(R Z588 u44 44),Z4490,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1452,Z5879,Z1452,Z1452⟩,⟨(R u112 (R u108 Z2499 108) 112),(R (R Z6805 u24 24) u88 88),(R u112 (R u108 Z2499 108) 112),(R u112 (R u108 Z2499 108) 112)⟩,⟨(R u63 Z3265 63),Z7582,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3582,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u79 Z747 79),Z4991,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1789 u36 36),Z6135,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6993,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨(R u65 Z239 65),Z3830,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1031,(R Z5257 u84 84),Z1031,Z1031⟩,⟨Z2107,Z6435,Z2107,Z2107⟩,⟨(R Z2990 u26 26),Z7185,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u65 Z437 65),Z4168,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u90 Z1335 90),Z5606,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2301,Z6731,Z2301,Z2301⟩,⟨Z3177,(R (R Z7404 u24 24) u88 88),Z3177,Z3177⟩⟩,⟨⟨Z618,(R (R Z4582 u36 36) u100 100),Z618,Z618⟩,⟨Z1499,Z5963,Z1499,Z1499⟩,⟨(R u113 Z2534 113),Z6847,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3317,Z7663,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3632,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u112 (R u79 Z788 79) 112),(R (R (R Z5063 u36 36) u84 84) u100 100),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨(R Z1918 u102 102),Z6207,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u63 Z2814 63),Z7031,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3874,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R (R Z1102 u24 24) u54 54),(R Z5296 u84 84),(R (R Z1102 u24 24) u54 54),(R (R Z1102 u24 24) u54 54)⟩,⟨Z2144,Z6498,Z2144,Z2144⟩,⟨(R u63 Z3030 63),Z7240,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R Z484 u26 26),(R Z4266 u86 86),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1376,(R (R Z5670 u36 36) u100 100),Z1376,Z1376⟩,⟨(R Z2345 u111 111),Z6752,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3215,(R (R Z7511 u24 24) u88 88),Z3215,Z3215⟩⟩,⟨⟨Z676,(R Z4735 u86 86),Z676,Z676⟩,⟨(R u90 Z1533 90),Z6006,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2571 113),Z6888,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3397,Z7741,Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z149,Z3689,Z149,Z149⟩,⟨(R Z885 u26 26),Z5141,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1978,Z6326,Z1978,Z1978⟩,⟨(R (R Z2881 u24 24) u54 54),(R (R Z7085 u24 24) u88 88),(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩⟩,⟨⟨(R u79 Z344 79),Z3992,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1257 u26 26),(R Z5356 u86 86),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R u108 Z2174 108),Z6575,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z3086,Z7275,Z3086,Z3086⟩⟩,⟨⟨(R u15 Z530 15),(R (R Z4330 u36 36) u100 100),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1411,(R (R Z5767 u36 36) u100 100),Z1411,Z1411⟩,⟨Z2380,Z6780,Z2380,Z2380⟩,⟨(R u63 Z3241 63),(R (R Z7533 u24 24) u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z706,(R (R Z4839 u36 36) u100 100),Z706,Z706⟩,⟨Z1606,Z6050,Z1606,Z1606⟩,⟨(R u113 Z2623 113),Z6916,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3464,Z7802,Z3464,Z3464⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3493,Z7827,(R u1 Z5 1)⟩,⟨Z712,(R (R Z4863 u36 36) u100 100),Z712,Z712⟩,⟨(R Z1631 u24 24),Z6063,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2635 113),(R (R Z6932 u24 24) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R Z164 u36 36),Z3704,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R (R Z913 u84 84) u86 86),(R (R Z5152 u36 36) u100 100),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z2007,(R (R Z6359 u24 24) u88 88),Z2007,Z2007⟩,⟨(R u118 Z2896 118),(R (R Z7092 u24 24) u88 88),(R u118 Z2896 118),(R u118 Z2896 118)⟩⟩,⟨⟨Z360,Z4020,Z360,Z360⟩,⟨(R u90 Z1265 90),(R Z5366 u86 86),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2179,Z6591,Z2179,Z2179⟩,⟨(R u108 Z3105 108),Z7287,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u79 Z545 79),Z4422,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R Z1418 u26 26),(R (R Z5773 u36 36) u100 100),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u112 Z2390 112),Z6789,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R u127 Z3249 127),(R (R Z7543 u24 24) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3542,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u15 Z732 15),(R (R (R Z4942 u36 36) u86 86) u100 100),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1736 u36 36),Z6110,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R (R Z2696 u84 84) u100 100),Z6975,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩⟩,⟨⟨(R u1 Z211 1),Z3771,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z972,(R Z5215 u84 84),Z972,Z972⟩,⟨(R u112 Z2064 112),(R (R Z6398 u24 24) u88 88),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u113 Z2955 113),Z7149,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z402 u88 88),(R Z4126 u86 86),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u90 Z1324 90),Z5447,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u108 Z2272 108),Z6714,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u63 Z3140 63),Z7359,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u108 Z600 108),Z4542,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1478,Z5907,Z1478,Z1478⟩,⟨(R u49 Z2518 49),Z6822,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3273 63),Z7636,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3595,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u79 Z754 79),(R (R Z5014 u36 36) u100 100),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1813 u100 100),Z6154,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2745 113),Z7000,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u38 Z262 38),Z3849,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1064,(R (R (R Z5269 u36 36) u84 84) u100 100),Z1064,Z1064⟩,⟨Z2121,Z6459,Z2121,Z2121⟩,⟨(R u90 Z2998 90),(R (R Z7205 u24 24) u88 88),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4206 u84 84),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u90 Z1340 90),(R (R Z5612 u36 36) u100 100),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨Z2327,Z6738,Z2327,Z2327⟩,⟨(R Z3199 u54 54),(R (R Z7494 u24 24) u88 88),(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨(R u79 Z645 79),Z4628,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1508,Z5978,Z1508,Z1508⟩,⟨(R u113 Z2540 113),Z6862,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3327,Z7682,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3642,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u112 (R u79 Z793 79) 112),(R Z5072 u84 84),(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨(R u38 Z1925 38),(R (R Z6238 u24 24) u88 88),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u127 Z2837 127),Z7045,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3880,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1154 u24 24),(R Z5316 u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2155,Z6538,Z2155,Z2155⟩,⟨(R u127 Z3051 127),Z7251,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z496,(R Z4284 u86 86),Z496,Z496⟩,⟨Z1389,(R (R Z5712 u36 36) u100 100),Z1389,Z1389⟩,⟨Z2355,Z6760,Z2355,Z2355⟩,⟨(R u118 Z3220 118),(R (R Z7516 u24 24) u88 88),(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩,⟨⟨Z688,Z4761,Z688,Z688⟩,⟨(R u90 Z1545 90),Z6025,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2576 113),Z6898,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3418,Z7750,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3500,Z7841,(R u65 Z19 65)⟩,⟨Z717,(R (R Z4911 u36 36) u100 100),Z717,Z717⟩,⟨(R Z1656 u88 88),Z6071,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2658,(R (R Z6949 u24 24) u88 88),Z2658,Z2658⟩⟩,⟨⟨Z172,Z3719,Z172,Z172⟩,⟨Z926,Z5166,Z926,Z926⟩,⟨Z2022,(R (R Z6367 u24 24) u88 88),Z2022,Z2022⟩,⟨(R Z2910 u88 88),Z7112,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R Z377 u24 24),(R Z4060 u86 86),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1273,(R (R (R Z5375 u36 36) u86 86) u100 100),Z1273,Z1273⟩,⟨Z2189,Z6615,Z2189,Z2189⟩,⟨(R u108 Z3111 108),(R (R Z7308 u24 24) u88 88),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4432 u36 36) u100 100),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1430,(R (R Z5778 u36 36) u100 100),Z1430,Z1430⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6794 u24 24) u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3254 127),(R (R Z7551 u24 24) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3557,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u15 Z738 15),Z4955,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R Z1762 u100 100),Z6118,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2700,Z6981,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z225 65),Z3794,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z979,(R Z5240 u84 84),Z979,Z979⟩,⟨(R (R Z2079 u100 100) u102 102),Z6411,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨Z2965,Z7167,Z2965,Z2965⟩⟩,⟨⟨Z406,Z4140,Z406,Z406⟩,⟨(R u90 Z1328 90),(R (R Z5470 u36 36) u100 100),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u112 (R u108 Z2280 108) 112),Z6720,(R u112 (R u108 Z2280 108) 112),(R u112 (R u108 Z2280 108) 112)⟩,⟨(R u127 Z3154 127),Z7387,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u108 Z606 108),(R (R Z4564 u36 36) u100 100),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1490,Z5931,Z1490,Z1490⟩,⟨(R u113 Z2527 113),Z6829,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3294 127),Z7645,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3614,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u15 Z761 15),(R (R Z5019 u36 36) u100 100),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u38 Z1873 38),(R (R Z6179 u24 24) u88 88),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u118 (R Z2801 u86 86) 118),Z7010,(R u118 (R Z2801 u86 86) 118),(R u118 (R Z2801 u86 86) 118)⟩⟩,⟨⟨Z275,Z3860,Z275,Z275⟩,⟨(R Z1074 u86 86),(R (R (R Z5274 u36 36) u84 84) u100 100),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2133,Z6470,Z2133,Z2133⟩,⟨Z3008,(R (R Z7209 u24 24) u88 88),Z3008,Z3008⟩⟩,⟨⟨Z459,(R (R (R Z4214 u36 36) u84 84) u100 100),Z459,Z459⟩,⟨Z1356,Z5636,Z1356,Z1356⟩,⟨Z2338,Z6742,Z2338,Z2338⟩,⟨(R u118 Z3208 118),(R (R Z7502 u24 24) u88 88),(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨(R u79 Z656 79),Z4664,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1515,Z5990,Z1515,Z1515⟩,⟨(R u49 Z2545 49),Z6871,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3355,Z7694,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3661,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z5115,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u38 Z1931 38),(R (R Z6294 u24 24) u88 88),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u127 Z2847 127),Z7050,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z328 79),Z3886,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1176 u88 88),(R Z5341 u86 86),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u108 Z2165 108),Z6547,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u127 Z3062 127),Z7259,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u90 Z502 90),(R Z4294 u86 86),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1394,Z5726,Z1394,Z1394⟩,⟨(R u38 Z2365 38),(R (R Z6765 u24 24) u88 88),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3226,(R (R Z7523 u24 24) u88 88),Z3226,Z3226⟩⟩,⟨⟨Z694,(R Z4782 u84 84),Z694,Z694⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6031,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2596 49),Z6906,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3437,Z7763,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3522,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z721,(R (R (R Z4927 u36 36) u84 84) u100 100),Z721,Z721⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6085,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2670 u36 36),(R (R Z6953 u24 24) u88 88),(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3733,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z939,(R (R Z5196 u84 84) u86 86),Z939,Z939⟩,⟨(R Z2028 u111 111),(R (R Z6374 u24 24) u88 88),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u49 Z2929 49),Z7127,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z383,(R (R Z4082 u36 36) u100 100),Z383,Z383⟩,⟨(R u90 Z1316 90),(R (R (R Z5380 u36 36) u86 86) u100 100),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u108 Z2218 108),Z6643,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u108 Z3116 108),(R (R Z7317 u24 24) u88 88),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z567,Z4470,Z567,Z567⟩,⟨Z1439,(R (R Z5786 u36 36) u100 100),Z1439,Z1439⟩,⟨(R u112 (R u108 Z2493 108) 112),(R (R Z6799 u24 24) u88 88),(R u112 (R u108 Z2493 108) 112),(R u112 (R u108 Z2493 108) 112)⟩,⟨(R u127 Z3261 127),(R (R Z7563 u24 24) u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3572,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u79 Z743 79),(R (R Z4981 u36 36) u100 100),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1786 u36 36),Z6130,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6989,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨(R u65 Z233 65),Z3826,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z986,(R (R (R Z5248 u36 36) u84 84) u100 100),Z986,Z986⟩,⟨Z2099,Z6423,Z2099,Z2099⟩,⟨(R Z2987 u26 26),Z7176,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4152 u36 36) u100 100),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u90 Z1332 90),Z5597,(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨(R u108 (R Z2292 u100 100) 108),Z6727,(R u108 (R Z2292 u100 100) 108),(R u108 (R Z2292 u100 100) 108)⟩,⟨(R u127 Z3165 127),(R (R Z7401 u24 24) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u108 Z610 108),(R (R Z4578 u36 36) u100 100),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1495,Z5958,Z1495,Z1495⟩,⟨(R u113 Z2531 113),Z6840,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 (R u112 Z3298 112) 127),Z7651,(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩⟩,⟨⟨⟨Z87,Z3618,Z87,Z87⟩,⟨(R u79 Z785 79),(R Z5060 u84 84),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1897,Z6195,Z1897,Z1897⟩,⟨(R u118 (R (R Z2805 u86 86) u102 102) 118),Z7018,(R u118 (R (R Z2805 u86 86) u102 102) 118),(R u118 (R (R Z2805 u86 86) u102 102) 118)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3866,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1084,(R Z5292 u84 84),Z1084,Z1084⟩,⟨Z2141,Z6483,Z2141,Z2141⟩,⟨Z3018,Z7231,Z3018,Z3018⟩⟩,⟨⟨(R Z480 u26 26),(R Z4247 u84 84),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1369,(R (R Z5665 u36 36) u100 100),Z1369,Z1369⟩,⟨(R Z2342 u111 111),Z6748,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u118 Z3212 118),(R (R Z7506 u24 24) u88 88),(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩,⟨⟨(R u79 Z660 79),Z4700,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1525 u26 26),Z5998,(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u118 (R u113 Z2568 113) 118),Z6884,(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,⟨Z3392,Z7727,Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z139,Z3680,Z139,Z139⟩,⟨(R u113 (R u65 Z856 65) 113),Z5131,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u38 Z1939 38),Z6311,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨Z2855,Z7079,Z2855,Z2855⟩⟩,⟨⟨(R u79 Z340 79),(R Z3982 u84 84),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1235,(R Z5350 u86 86),Z1235,Z1235⟩,⟨Z2169,Z6559,Z2169,Z2169⟩,⟨Z3073,Z7271,Z3073,Z3073⟩⟩,⟨⟨(R u15 Z517 15),(R Z4310 u86 86),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1402,(R (R Z5763 u36 36) u100 100),Z1402,Z1402⟩,⟨(R u112 Z2375 112),Z6776,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u63 Z3237 63),(R (R Z7528 u24 24) u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z702,(R Z4792 u86 86),Z702,Z702⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6043,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2610 49),Z6911,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3456,Z7783,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3536,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u15 Z727 15),(R Z4937 u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6091,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2678,Z6960,Z2678,Z2678⟩⟩,⟨⟨Z194,Z3756,Z194,Z194⟩,⟨(R Z965 u84 84),(R (R Z5206 u84 84) u86 86),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u38 Z2034 38),(R (R Z6386 u24 24) u88 88),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u113 Z2946 113),Z7134,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z394,Z4100,Z394,Z394⟩,⟨(R u90 Z1320 90),(R Z5398 u86 86),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u108 Z2225 108),Z6670,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u63 Z3125 63),Z7340,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R Z590 u44 44),Z4494,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1464,Z5883,Z1464,Z1464⟩,⟨(R u112 (R Z2504 u111 111) 112),Z6807,(R u112 (R Z2504 u111 111) 112),(R u112 (R Z2504 u111 111) 112)⟩,⟨(R u63 Z3266 63),Z7584,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3585,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u79 Z748 79),(R (R Z4992 u36 36) u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1791,Z6138,Z1791,Z1791⟩,⟨(R u113 Z2738 113),Z6994,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z247,Z3832,Z247,Z247⟩,⟨Z1032,(R (R (R Z5258 u36 36) u84 84) u100 100),Z1032,Z1032⟩,⟨Z2108,Z6438,Z2108,Z2108⟩,⟨(R Z2991 u26 26),(R (R Z7188 u24 24) u88 88),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u65 Z440 65),Z4172,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 Z1336 90),Z5607,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2316,Z6733,Z2316,Z2316⟩,⟨Z3184,(R (R Z7407 u24 24) u88 88),Z3184,Z3184⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4584 u36 36) u100 100),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1500,Z5967,Z1500,Z1500⟩,⟨(R u113 Z2535 113),Z6848,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3318,Z7669,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3633,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u79 Z789 79),(R Z5066 u84 84),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R Z1919 u102 102),Z6211,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u63 Z2815 63),Z7033,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z300,Z3875,Z300,Z300⟩,⟨Z1129,(R Z5297 u84 84),Z1129,Z1129⟩,⟨Z2145,Z6507,Z2145,Z2145⟩,⟨(R u63 Z3037 63),Z7241,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z485 u26 26),(R Z4270 u86 86),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1377,(R (R Z5671 u36 36) u100 100),Z1377,Z1377⟩,⟨(R Z2347 u111 111),Z6753,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3216,(R (R Z7512 u24 24) u88 88),Z3216,Z3216⟩⟩,⟨⟨Z677,(R (R Z4741 u36 36) u100 100),Z677,Z677⟩,⟨Z1536,Z6007,Z1536,Z1536⟩,⟨(R u118 (R u113 Z2572 113) 118),Z6890,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3399,Z7742,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z152,Z3690,Z152,Z152⟩,⟨(R Z886 u26 26),Z5146,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨Z1983,Z6334,Z1983,Z1983⟩,⟨(R (R Z2883 u24 24) u54 54),(R (R Z7087 u24 24) u88 88),(R (R Z2883 u24 24) u54 54),(R (R Z2883 u24 24) u54 54)⟩⟩,⟨⟨(R u79 Z346 79),Z3998,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1259 u26 26),(R Z5357 u86 86),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u108 Z2175 108),Z6578,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R Z3094 u44 44),Z7277,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4332 u36 36) u100 100),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1412,(R (R Z5768 u36 36) u100 100),Z1412,Z1412⟩,⟨Z2381,Z6781,Z2381,Z2381⟩,⟨(R u63 Z3242 63),(R (R Z7536 u24 24) u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z707,(R (R Z4849 u36 36) u100 100),Z707,Z707⟩,⟨(R Z1627 u24 24),Z6054,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2624 113),(R (R Z6918 u24 24) u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3465,Z7804,Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3495,Z7829,(R u1 Z9 1)⟩,⟨Z714,(R (R Z4865 u36 36) u100 100),Z714,Z714⟩,⟨(R Z1653 u88 88),Z6066,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2636 113),(R (R Z6946 u24 24) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R Z165 u36 36),Z3706,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z917,(R (R Z5154 u36 36) u100 100),Z917,Z917⟩,⟨Z2013,(R (R Z6362 u24 24) u88 88),Z2013,Z2013⟩,⟨(R u118 Z2897 118),(R (R Z7094 u24 24) u88 88),(R u118 Z2897 118),(R u118 Z2897 118)⟩⟩,⟨⟨Z366,Z4024,Z366,Z366⟩,⟨(R u90 Z1267 90),(R Z5370 u86 86),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2181,Z6598,Z2181,Z2181⟩,⟨(R u108 Z3107 108),Z7289,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u79 Z550 79),Z4424,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u90 Z1421 90),(R (R Z5774 u36 36) u100 100),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2393,Z6790,Z2393,Z2393⟩,⟨(R u127 Z3250 127),(R (R Z7546 u24 24) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3543,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u15 Z734 15),(R Z4944 u86 86),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R Z1759 u100 100) u102 102),Z6111,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R (R Z2697 u84 84) u100 100),Z6976,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩⟩,⟨⟨(R u1 Z212 1),Z3773,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z973,(R Z5235 u84 84),Z973,Z973⟩,⟨(R u112 Z2065 112),(R (R Z6399 u24 24) u88 88),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u113 Z2956 113),Z7159,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z403 u88 88),(R Z4128 u86 86),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u90 Z1325 90),(R (R Z5454 u36 36) u100 100),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨(R u112 (R u108 Z2274 108) 112),Z6715,(R u112 (R u108 Z2274 108) 112),(R u112 (R u108 Z2274 108) 112)⟩,⟨(R u127 Z3151 127),Z7361,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u108 Z601 108),Z4548,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1481,Z5911,Z1481,Z1481⟩,⟨(R u49 Z2524 49),Z6823,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3291 127),Z7639,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3602,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R u79 Z757 79) u111 111),(R (R Z5015 u36 36) u100 100),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R Z1814 u100 100),Z6155,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u118 Z2781 118),Z7006,(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨(R u38 Z263 38),Z3854,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R Z1070 u86 86),(R (R (R Z5270 u36 36) u84 84) u100 100),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2125,Z6462,Z2125,Z2125⟩,⟨(R u90 Z3004 90),(R (R Z7206 u24 24) u88 88),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4208 u84 84),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1341,(R (R Z5614 u36 36) u100 100),Z1341,Z1341⟩,⟨Z2328,Z6739,Z2328,Z2328⟩,⟨Z3200,(R (R Z7497 u24 24) u88 88),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z646 79),Z4632,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1509,Z5982,Z1509,Z1509⟩,⟨Z2541,Z6863,Z2541,Z2541⟩,⟨Z3328,Z7684,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3644,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u112 (R u79 Z794 79) 112),(R (R (R Z5078 u36 36) u86 86) u100 100),(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨(R u38 Z1926 38),Z6255,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u127 Z2840 127),Z7046,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 Z314 15),Z3881,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1167,(R (R (R Z5317 u36 36) u86 86) u100 100),Z1167,Z1167⟩,⟨Z2156,Z6539,Z2156,Z2156⟩,⟨(R u127 Z3056 127),Z7253,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u90 Z497 90),(R Z4286 u86 86),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1390,(R (R Z5714 u36 36) u100 100),Z1390,Z1390⟩,⟨(R u38 Z2356 38),Z6761,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u118 Z3221 118),(R (R Z7518 u24 24) u88 88),(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩,⟨⟨Z689,(R (R Z4768 u84 84) u86 86),Z689,Z689⟩,⟨(R Z1550 u86 86),Z6026,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2577 113),Z6900,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3420,Z7755,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3506,Z7850,(R u65 Z20 65)⟩,⟨Z718,(R (R Z4921 u84 84) u86 86),Z718,Z718⟩,⟨(R Z1657 u88 88),Z6075,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2665,(R (R Z6950 u24 24) u88 88),Z2665,Z2665⟩⟩,⟨⟨Z178,Z3721,Z178,Z178⟩,⟨Z927,Z5192,Z927,Z927⟩,⟨(R Z2024 u111 111),(R (R Z6370 u24 24) u88 88),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨Z2912,Z7114,Z2912,Z2912⟩⟩,⟨⟨(R Z378 u24 24),Z4072,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1280,(R (R (R Z5376 u36 36) u86 86) u100 100),Z1280,Z1280⟩,⟨(R Z2212 u44 44),Z6619,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3112,(R (R Z7309 u24 24) u88 88),Z3112,Z3112⟩⟩,⟨⟨(R u79 Z557 79),Z4444,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u90 Z1432 90),(R (R Z5780 u36 36) u100 100),(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6795 u24 24) u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3256 127),(R (R Z7553 u24 24) u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3559,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u15 Z739 15),(R (R Z4956 u36 36) u100 100),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1763 u102 102),Z6119,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2717 49),Z6982,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3799,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z980,(R Z5241 u84 84),Z980,Z980⟩,⟨Z2083,Z6414,Z2083,Z2083⟩,⟨Z2966,Z7169,Z2966,Z2966⟩⟩,⟨⟨(R u1 Z411 1),Z4142,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u90 Z1329 90),(R (R Z5471 u36 36) u100 100),(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨(R u112 (R u108 Z2281 108) 112),Z6721,(R u112 (R u108 Z2281 108) 112),(R u112 (R u108 Z2281 108) 112)⟩,⟨(R u127 Z3162 127),Z7396,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u108 Z607 108),(R (R Z4568 u36 36) u100 100),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1491,Z5939,Z1491,Z1491⟩,⟨(R u113 Z2528 113),Z6835,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3295 127),Z7646,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3615,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u15 Z763 15),(R (R Z5020 u36 36) u100 100),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u38 Z1874 38),Z6186,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u118 (R (R Z2802 u86 86) u102 102) 118),Z7012,(R u118 (R (R Z2802 u86 86) u102 102) 118),(R u118 (R (R Z2802 u86 86) u102 102) 118)⟩⟩,⟨⟨Z284,Z3861,Z284,Z284⟩,⟨Z1075,(R (R (R Z5275 u36 36) u84 84) u100 100),Z1075,Z1075⟩,⟨Z2134,Z6478,Z2134,Z2134⟩,⟨(R u90 Z3009 90),(R (R Z7211 u24 24) u88 88),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z460,(R (R (R Z4215 u36 36) u84 84) u100 100),Z460,Z460⟩,⟨Z1361,(R (R Z5653 u36 36) u100 100),Z1361,Z1361⟩,⟨Z2339,Z6744,Z2339,Z2339⟩,⟨Z3209,(R (R Z7503 u24 24) u88 88),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z657 79),Z4682,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1516,Z5991,Z1516,Z1516⟩,⟨(R u49 Z2549 49),Z6873,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3357,Z7696,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3663,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z5116,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 Z1933 38),(R (R Z6295 u24 24) u88 88),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u127 Z2849 127),Z7052,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z3934 u36 36) u100 100),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1177 u88 88),(R (R (R Z5342 u36 36) u86 86) u100 100),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u108 Z2166 108),Z6554,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u127 Z3063 127),Z7265,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u90 Z504 90),(R Z4296 u86 86),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1399,Z5736,Z1399,Z1399⟩,⟨(R u38 Z2366 38),Z6766,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u63 Z3232 63),(R (R Z7524 u24 24) u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z695,(R Z4783 u84 84),Z695,Z695⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6034,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2597 49),Z6907,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3451,Z7765,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3527,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z722,(R Z4930 u84 84),Z722,Z722⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6086,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2671 u36 36),(R (R Z6955 u24 24) u88 88),(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z3735,(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨Z940,(R (R Z5197 u84 84) u86 86),Z940,Z940⟩,⟨(R Z2029 u111 111),(R (R Z6375 u24 24) u88 88),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u49 Z2932 49),Z7129,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z386,(R (R Z4084 u36 36) u100 100),Z386,Z386⟩,⟨(R u90 Z1317 90),(R (R (R Z5381 u36 36) u86 86) u100 100),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u108 Z2219 108),Z6658,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u108 Z3117 108),Z7321,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z576,(R (R Z4474 u36 36) u100 100),Z576,Z576⟩,⟨(R Z1445 u84 84),(R (R Z5787 u36 36) u100 100),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u112 (R u108 Z2497 108) 112),(R (R Z6802 u24 24) u88 88),(R u112 (R u108 Z2497 108) 112),(R u112 (R u108 Z2497 108) 112)⟩,⟨(R u127 (R Z3263 u111 111) 127),(R (R Z7565 u24 24) u88 88),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3575,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u79 Z744 79),Z4984,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1787 u36 36),Z6131,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6991,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨(R u65 Z237 65),Z3828,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z990,(R Z5251 u84 84),Z990,Z990⟩,⟨Z2104,Z6426,Z2104,Z2104⟩,⟨(R Z2988 u26 26),Z7177,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u1 Z426 1),Z4160,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u90 Z1333 90),(R (R Z5598 u36 36) u100 100),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2295,Z6728,Z2295,Z2295⟩,⟨(R u127 Z3166 127),(R (R Z7402 u24 24) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u108 Z611 108),(R (R Z4579 u36 36) u100 100),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1496,Z5959,Z1496,Z1496⟩,⟨(R u113 Z2532 113),Z6842,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3299 127),Z7656,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨Z88,Z3619,Z88,Z88⟩,⟨(R u79 Z786 79),(R Z5061 u84 84),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1911,Z6199,Z1911,Z1911⟩,⟨Z2806,Z7021,Z2806,Z2806⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3868,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1093,(R Z5293 u84 84),Z1093,Z1093⟩,⟨Z2142,Z6494,Z2142,Z2142⟩,⟨(R u63 Z3024 63),Z7234,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z482 u26 26),(R Z4256 u86 86),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1371,(R (R Z5666 u36 36) u100 100),Z1371,Z1371⟩,⟨(R Z2343 u111 111),Z6749,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨Z3213,(R (R Z7508 u24 24) u88 88),Z3213,Z3213⟩⟩,⟨⟨Z669,Z4722,Z669,Z669⟩,⟨(R u90 Z1527 90),Z5999,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u113 Z2569 113),Z6886,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3394,Z7729,Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z141,Z3682,Z141,Z141⟩,⟨(R u113 (R u65 Z857 65) 113),Z5136,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u38 Z1942 38),Z6314,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z2859,(R (R Z7083 u24 24) u88 88),Z2859,Z2859⟩⟩,⟨⟨(R u79 Z341 79),(R Z3984 u84 84),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1248,(R Z5352 u86 86),Z1248,Z1248⟩,⟨Z2172,Z6566,Z2172,Z2172⟩,⟨Z3080,Z7272,Z3080,Z3080⟩⟩,⟨⟨(R u15 Z518 15),Z4320,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1403,(R (R Z5765 u36 36) u100 100),Z1403,Z1403⟩,⟨(R u112 Z2377 112),Z6778,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u63 Z3238 63),(R (R Z7530 u24 24) u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z704,(R Z4797 u86 86),Z704,Z704⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z6046 u24 24) u88 88),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2621 113),Z6913,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3458,Z7797,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3538,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u15 Z728 15),(R Z4939 u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6098,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2684,Z6971,Z2684,Z2684⟩⟩,⟨⟨(R u1 Z200 1),Z3763,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z966 u84 84),(R (R Z5207 u84 84) u86 86),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2040,(R (R Z6387 u24 24) u88 88),Z2040,Z2040⟩,⟨(R u113 Z2947 113),Z7136,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z397,Z4110,Z397,Z397⟩,⟨(R u90 Z1321 90),(R Z5403 u86 86),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R Z2241 u111 111),Z6691,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u63 Z3126 63),Z7343,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z594,Z4502,Z594,Z594⟩,⟨Z1465,Z5887,Z1465,Z1465⟩,⟨(R u49 Z2509 49),Z6814,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3268 63),Z7585,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3589,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u79 Z749 79),(R (R Z5002 u36 36) u100 100),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1808,Z6139,Z1808,Z1808⟩,⟨(R u113 Z2739 113),Z6995,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z255,Z3842,Z255,Z255⟩,⟨Z1045,(R Z5261 u84 84),Z1045,Z1045⟩,⟨Z2109,Z6454,Z2109,Z2109⟩,⟨Z2992,(R (R Z7202 u24 24) u88 88),Z2992,Z2992⟩⟩,⟨⟨(R u65 Z441 65),Z4180,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u90 Z1337 90),(R (R Z5609 u36 36) u100 100),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2318,(R (R Z6734 u24 24) u88 88),Z2318,Z2318⟩,⟨Z3190,(R (R Z7408 u24 24) u88 88),Z3190,Z3190⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4586 u36 36) u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1502,Z5970,Z1502,Z1502⟩,⟨(R u113 Z2536 113),Z6852,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3320,Z7670,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3637,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u79 Z790 79),(R Z5067 u84 84),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R Z1920 u102 102),Z6219,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u63 Z2820 63),Z7035,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u15 Z302 15),Z3876,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1141,(R Z5302 u84 84),Z1141,Z1141⟩,⟨Z2146,Z6519,Z2146,Z2146⟩,⟨(R u127 Z3045 127),Z7244,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z486,(R (R (R Z4274 u36 36) u86 86) u100 100),Z486,Z486⟩,⟨Z1382,(R (R Z5709 u36 36) u100 100),Z1382,Z1382⟩,⟨Z2348,Z6756,Z2348,Z2348⟩,⟨(R u118 Z3217 118),(R (R Z7513 u24 24) u88 88),(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨Z678,Z4744,Z678,Z678⟩,⟨(R u90 Z1538 90),Z6014,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u118 (R u113 Z2573 113) 118),Z6891,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,⟨Z3412,Z7744,Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z155,Z3697,Z155,Z155⟩,⟨Z887,(R (R Z5149 u36 36) u100 100),Z887,Z887⟩,⟨Z2001,(R (R Z6350 u24 24) u88 88),Z2001,Z2001⟩,⟨(R u118 Z2886 118),(R (R Z7088 u24 24) u88 88),(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨Z349,Z4002,Z349,Z349⟩,⟨(R Z1260 u26 26),(R Z5360 u86 86),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u108 Z2176 108),Z6579,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R Z3096 u44 44),Z7279,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 Z539 79),Z4340,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1413,(R (R Z5769 u36 36) u100 100),Z1413,Z1413⟩,⟨Z2384,Z6782,Z2384,Z2384⟩,⟨(R u63 Z3244 63),(R (R Z7539 u24 24) u88 88),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z708,(R (R Z4860 u36 36) u100 100),Z708,Z708⟩,⟨(R Z1628 u24 24),Z6058,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2632 113),Z6920,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3467,Z7814,Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3496,Z7837,(R u1 Z12 1)⟩,⟨Z715,(R (R Z4866 u36 36) u100 100),Z715,Z715⟩,⟨(R Z1654 u88 88),Z6067,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2645,(R (R Z6947 u24 24) u88 88),Z2645,Z2645⟩⟩,⟨⟨(R Z166 u36 36),Z3716,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z922,(R (R Z5155 u36 36) u100 100),Z922,Z922⟩,⟨Z2016,(R (R Z6363 u24 24) u88 88),Z2016,Z2016⟩,⟨(R u118 Z2899 118),Z7104,(R u118 Z2899 118),(R u118 Z2899 118)⟩⟩,⟨⟨(R Z374 u24 24),Z4050,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u90 Z1268 90),(R Z5371 u86 86),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2182,Z6603,Z2182,Z2182⟩,⟨Z3108,Z7291,Z3108,Z3108⟩⟩,⟨⟨(R u79 Z551 79),Z4428,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u90 Z1423 90),(R (R Z5776 u36 36) u100 100),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R Z2399 u102 102),Z6792,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u127 Z3252 127),(R (R Z7548 u24 24) u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3553,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u15 Z735 15),(R Z4947 u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R Z6114 u24 24) u88 88),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R (R Z2698 u84 84) u100 100),Z6978,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩⟩,⟨⟨(R u1 Z213 1),Z3774,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z974,(R Z5236 u84 84),Z974,Z974⟩,⟨Z2066,Z6406,Z2066,Z2066⟩,⟨(R u113 Z2958 113),Z7160,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z404 u88 88),Z4132,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u90 Z1326 90),Z5463,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R u112 (R u108 Z2275 108) 112),(R (R Z6717 u24 24) u88 88),(R u112 (R u108 Z2275 108) 112),(R u112 (R u108 Z2275 108) 112)⟩,⟨(R u127 Z3152 127),Z7376,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u108 Z604 108),(R (R Z4560 u36 36) u100 100),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1482,Z5915,Z1482,Z1482⟩,⟨(R u113 Z2525 113),Z6825,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3292 127),Z7642,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3604,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u15 Z759 15),(R (R Z5016 u36 36) u100 100),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1815 u100 100),Z6159,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u118 Z2790 118),Z7008,(R u118 Z2790 118),(R u118 Z2790 118)⟩⟩,⟨⟨(R u38 Z267 38),Z3858,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R Z1071 u86 86),(R (R (R Z5271 u36 36) u84 84) u100 100),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2130,Z6466,Z2130,Z2130⟩,⟨(R u90 Z3006 90),(R (R Z7207 u24 24) u88 88),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4210 u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1343,(R (R Z5615 u36 36) u100 100),Z1343,Z1343⟩,⟨Z2329,Z6740,Z2329,Z2329⟩,⟨(R Z3201 u54 54),(R (R Z7498 u24 24) u88 88),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u79 Z647 79),Z4640,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1510,Z5983,Z1510,Z1510⟩,⟨(R u49 Z2543 49),Z6866,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3351,Z7689,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3647,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z5081 u86 86),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u38 Z1928 38),Z6267,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u127 Z2841 127),Z7047,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u15 Z317 15),Z3882,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1168,(R Z5325 u86 86),Z1168,Z1168⟩,⟨(R u108 Z2163 108),Z6543,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u127 Z3057 127),Z7254,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u90 Z499 90),(R Z4288 u86 86),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1392,(R (R Z5715 u36 36) u100 100),Z1392,Z1392⟩,⟨(R u38 Z2357 38),Z6763,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3222,(R (R Z7519 u24 24) u88 88),Z3222,Z3222⟩⟩,⟨⟨Z690,(R (R (R Z4774 u36 36) u84 84) u100 100),Z690,Z690⟩,⟨Z1553,Z6027,Z1553,Z1553⟩,⟨Z2594,(R (R Z6903 u24 24) u88 88),Z2594,Z2594⟩,⟨Z3432,Z7756,Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3517,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z719,(R Z4924 u84 84),Z719,Z719⟩,⟨Z1659,Z6078,Z1659,Z1659⟩,⟨(R Z2668 u36 36),(R (R Z6951 u24 24) u88 88),(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R Z188 u84 84),Z3722,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z934,(R (R Z5193 u84 84) u86 86),Z934,Z934⟩,⟨(R Z2025 u111 111),(R (R Z6371 u24 24) u88 88),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u49 Z2920 49),Z7117,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z379 u24 24),Z4074,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1287,(R (R (R Z5377 u36 36) u86 86) u100 100),Z1287,Z1287⟩,⟨(R Z2214 u44 44),Z6631,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u108 Z3113 108),(R (R Z7311 u24 24) u88 88),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z562,Z4458,Z562,Z562⟩,⟨(R u90 Z1433 90),(R (R Z5781 u36 36) u100 100),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u112 (R u108 Z2491 108) 112),(R (R Z6796 u24 24) u88 88),(R u112 (R u108 Z2491 108) 112),(R u112 (R u108 Z2491 108) 112)⟩,⟨(R u127 Z3257 127),(R (R Z7556 u24 24) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3560,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u15 Z741 15),Z4979,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1765,Z6123,Z1765,Z1765⟩,⟨(R u49 Z2718 49),Z6984,(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3800,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z984,(R Z5245 u84 84),Z984,Z984⟩,⟨Z2084,Z6418,Z2084,Z2084⟩,⟨Z2968,Z7171,Z2968,Z2968⟩⟩,⟨⟨(R u1 Z414 1),Z4146,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1330 90),Z5587,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u108 Z2284 108),Z6723,(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨(R u127 Z3163 127),(R (R Z7399 u24 24) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z608,(R (R Z4572 u36 36) u100 100),Z608,Z608⟩,⟨Z1492,Z5954,Z1492,Z1492⟩,⟨(R u113 Z2529 113),Z6836,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 (R u112 Z3296 112) 127),Z7648,(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3616,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u15 Z764 15),Z5030,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u38 Z1875 38),Z6187,(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u118 (R (R Z2803 u86 86) u102 102) 118),Z7015,(R u118 (R (R Z2803 u86 86) u102 102) 118),(R u118 (R (R Z2803 u86 86) u102 102) 118)⟩⟩,⟨⟨(R Z294 u86 86),Z3863,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1081,(R (R (R Z5276 u36 36) u84 84) u100 100),Z1081,Z1081⟩,⟨Z2135,Z6479,Z2135,Z2135⟩,⟨(R u90 Z3010 90),(R (R Z7212 u24 24) u88 88),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨Z463,(R (R (R Z4216 u36 36) u84 84) u100 100),Z463,Z463⟩,⟨Z1364,Z5656,Z1364,Z1364⟩,⟨Z2340,Z6745,Z2340,Z2340⟩,⟨Z3210,(R (R Z7504 u24 24) u88 88),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z658 79),Z4684,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1520,Z5994,Z1520,Z1520⟩,⟨(R u49 Z2550 49),Z6880,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3359,Z7706,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3666,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z5125,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u38 Z1935 38),Z6307,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u127 Z2850 127),Z7057,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z334 79),Z3978,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1179 u88 88),(R Z5345 u86 86),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2167,Z6555,Z2167,Z2167⟩,⟨Z3068,Z7268,Z3068,Z3068⟩⟩,⟨⟨Z507,(R Z4302 u86 86),Z507,Z507⟩,⟨Z1400,(R (R Z5761 u36 36) u100 100),Z1400,Z1400⟩,⟨Z2367,Z6767,Z2367,Z2367⟩,⟨(R u63 Z3234 63),(R (R Z7525 u24 24) u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z696,(R Z4788 u86 86),Z696,Z696⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6035,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2598 49),Z6909,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3452,Z7767,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3528,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z723,(R Z4935 u84 84),Z723,Z723⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6087,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2672 u36 36),(R (R Z6956 u24 24) u88 88),(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z3739,(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨Z941,(R (R (R (R Z5198 u36 36) u84 84) u86 86) u100 100),Z941,Z941⟩,⟨Z2030,(R (R Z6378 u24 24) u88 88),Z2030,Z2030⟩,⟨(R u113 Z2940 113),Z7131,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z390,Z4092,Z390,Z390⟩,⟨(R u90 Z1318 90),(R Z5390 u86 86),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u108 Z2223 108),Z6659,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3119,Z7333,Z3119,Z3119⟩⟩,⟨⟨Z579,(R (R Z4476 u36 36) u100 100),Z579,Z579⟩,⟨Z1447,(R (R Z5788 u36 36) u100 100),Z1447,Z1447⟩,⟨(R u112 (R u108 Z2498 108) 112),(R (R Z6803 u24 24) u88 88),(R u112 (R u108 Z2498 108) 112),(R u112 (R u108 Z2498 108) 112)⟩,⟨Z3264,Z7574,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3579,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u79 Z745 79),Z4989,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1788 u36 36),Z6134,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6992,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨(R u65 Z238 65),Z3829,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1025,(R Z5256 u84 84),Z1025,Z1025⟩,⟨Z2105,Z6434,Z2105,Z2105⟩,⟨(R Z2989 u26 26),Z7184,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u65 Z434 65),Z4164,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u90 Z1334 90),Z5601,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2300,Z6730,Z2300,Z2300⟩,⟨Z3175,(R (R Z7403 u24 24) u88 88),Z3175,Z3175⟩⟩,⟨⟨Z612,(R (R Z4580 u36 36) u100 100),Z612,Z612⟩,⟨Z1497,Z5962,Z1497,Z1497⟩,⟨(R u113 Z2533 113),Z6844,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 (R u112 Z3300 112) 127),Z7660,(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3620,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u79 Z787 79),(R Z5062 u84 84),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1912,Z6203,Z1912,Z1912⟩,⟨(R u63 Z2808 63),Z7026,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3873,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R (R Z1100 u24 24) u54 54),(R Z5295 u84 84),(R (R Z1100 u24 24) u54 54),(R (R Z1100 u24 24) u54 54)⟩,⟨Z2143,Z6495,Z2143,Z2143⟩,⟨(R u63 Z3025 63),Z7235,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z483 u26 26),(R Z4262 u86 86),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1375,(R (R Z5669 u36 36) u100 100),Z1375,Z1375⟩,⟨(R Z2344 u111 111),(R (R Z6750 u24 24) u88 88),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u118 Z3214 118),(R (R Z7509 u24 24) u88 88),(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨Z671,Z4733,Z671,Z671⟩,⟨(R u90 Z1532 90),Z6003,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2570 113),(R (R Z6887 u24 24) u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3395,Z7731,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z146,Z3684,Z146,Z146⟩,⟨Z864,(R (R Z5138 u36 36) u100 100),Z864,Z864⟩,⟨Z1977,Z6323,Z1977,Z1977⟩,⟨(R Z2880 u54 54),(R (R Z7084 u24 24) u88 88),(R Z2880 u54 54),(R Z2880 u54 54)⟩⟩,⟨⟨(R u79 Z343 79),(R Z3986 u86 86),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1256 u26 26),(R (R (R Z5353 u36 36) u86 86) u100 100),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u108 Z2173 108),Z6571,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3082,Z7274,Z3082,Z3082⟩⟩,⟨⟨(R u15 Z519 15),Z4324,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1404,(R (R Z5766 u36 36) u100 100),Z1404,Z1404⟩,⟨(R u112 Z2378 112),(R (R Z6779 u24 24) u88 88),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u63 Z3239 63),(R (R Z7532 u24 24) u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z705,(R (R Z4803 u36 36) u100 100),Z705,Z705⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z6047 u24 24) u88 88),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2622 113),Z6914,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3460,Z7799,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3539,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u15 Z730 15),(R Z4940 u86 86),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6103,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2694 u100 100),Z6972,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R u1 Z201 1),Z3765,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z967 u84 84),(R (R (R Z5212 u36 36) u84 84) u100 100),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u38 Z2046 38),(R (R Z6390 u24 24) u88 88),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u113 Z2952 113),Z7141,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z400 u88 88),Z4116,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u90 Z1322 90),(R Z5407 u86 86),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u112 (R u108 Z2269 108) 112),Z6698,(R u112 (R u108 Z2269 108) 112),(R u112 (R u108 Z2269 108) 112)⟩,⟨(R u63 Z3127 63),Z7350,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u108 Z595 108),Z4506,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1470,(R (R Z5899 u24 24) u88 88),Z1470,Z1470⟩,⟨(R u49 Z2511 49),Z6817,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3269 63),Z7633,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3591,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u79 Z751 79),Z5010,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1809,Z6143,Z1809,Z1809⟩,⟨(R u113 Z2743 113),Z6997,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u38 Z256 38),Z3847,(R u38 Z256 38),(R u38 Z256 38)⟩,⟨Z1046,(R Z5266 u84 84),Z1046,Z1046⟩,⟨Z2115,Z6455,Z2115,Z2115⟩,⟨(R u90 Z2995 90),(R (R Z7203 u24 24) u88 88),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4190 u84 84) u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u90 Z1338 90),(R (R Z5610 u36 36) u100 100),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2319,Z6735,Z2319,Z2319⟩,⟨Z3196,(R (R Z7490 u24 24) u88 88),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z633 15),(R (R Z4588 u36 36) u100 100),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1503,(R (R Z5974 u24 24) u88 88),Z1503,Z1503⟩,⟨(R u113 Z2537 113),Z6855,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3324,Z7674,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3639,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u112 (R u79 Z791 79) 112),(R Z5070 u84 84),(R u112 (R u79 Z791 79) 112),(R u112 (R u79 Z791 79) 112)⟩,⟨(R Z1922 u102 102),Z6222,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u63 Z2826 63),(R (R Z7039 u24 24) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z305 15),Z3878,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R Z1151 u24 24),(R Z5311 u84 84),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2153,Z6534,Z2153,Z2153⟩,⟨(R u127 Z3049 127),Z7245,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u90 Z488 90),(R (R (R Z4276 u36 36) u86 86) u100 100),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1387,(R (R Z5710 u36 36) u100 100),Z1387,Z1387⟩,⟨(R u38 Z2353 38),Z6757,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u118 Z3218 118),(R (R Z7514 u24 24) u88 88),(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩,⟨⟨Z682,(R Z4751 u84 84),Z682,Z682⟩,⟨(R u90 Z1539 90),Z6015,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u118 (R u113 Z2574 113) 118),Z6895,(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩,⟨Z3413,Z7745,Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z158,Z3699,Z158,Z158⟩,⟨(R Z888 u26 26),(R (R Z5150 u36 36) u100 100),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2004,(R (R Z6354 u24 24) u88 88),Z2004,Z2004⟩,⟨(R u118 Z2888 118),(R (R Z7089 u24 24) u88 88),(R u118 Z2888 118),(R u118 Z2888 118)⟩⟩,⟨⟨Z353,Z4006,Z353,Z353⟩,⟨(R u90 Z1262 90),(R Z5361 u86 86),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u108 Z2177 108),Z6586,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3099,Z7280,Z3099,Z3099⟩⟩,⟨⟨(R u79 Z543 79),Z4344,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1414,(R (R Z5771 u36 36) u100 100),Z1414,Z1414⟩,⟨(R u112 Z2386 112),Z6783,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R u63 Z3247 63),(R (R Z7540 u24 24) u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z710,(R (R Z4861 u36 36) u100 100),Z710,Z710⟩,⟨Z1629,Z6059,Z1629,Z1629⟩,⟨(R u113 Z2633 113),Z6921,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3488,Z7816,Z3488,Z3488⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28445 ok28445)
