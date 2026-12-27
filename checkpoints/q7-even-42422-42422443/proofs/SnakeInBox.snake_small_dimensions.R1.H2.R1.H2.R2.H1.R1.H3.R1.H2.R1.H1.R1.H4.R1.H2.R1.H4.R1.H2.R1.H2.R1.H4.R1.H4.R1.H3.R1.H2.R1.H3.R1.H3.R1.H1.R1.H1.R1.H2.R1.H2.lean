import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s34722 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3547567) (lf 891806189405683750) (lf 90117)) (node (lf 12953329809) (lf 8265105194513416765456) (lf 12953329809) (lf 12953329809)) (node (lf 8634058124478159274122) (lf 900825484228100160) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943787) (lf 1062964973599031378) (lf 16040943787) (lf 16040943787))) (node (node (lf 24740957921293) (lf 3260777) (lf 129753781469226) (lf 24740957921293)) (node (lf 133602945179827) (lf 131951865233436) (lf 133602945179827) (lf 133602945179827)) (node (lf 48933972369477) (lf 8855446074954330406990) (lf 48933972369477) (lf 48933972369477)) (node (lf 16577880243) (lf 882808885621522440) (lf 16577880243) (lf 16577880243))) (node (node (lf 5704425491) (lf 107214866432044) (lf 1062968266563715128) (lf 5704425491)) (node (lf 138001394393259) (lf 1117012562409111596) (lf 138001394393259) (lf 138001394393259)) (node (lf 123159866687688) (lf 12818939916) (lf 123159866687688) (lf 123159866687688)) (node (lf 16846119099) (lf 1098955282677284876) (lf 16846119099) (lf 16846119099))) (node (node (lf 85837127663781805736280084) (lf 702640709660016656) (lf 1062957271447568452) (lf 85837127663781805736280084)) (node (lf 918844288368394372) (lf 918833285667848244) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1153045214564942040) (lf 516152) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3490065) (lf 945837291111497748) (lf 3490065) (lf 3490065)))) (node (node (node (lf 873778601320824964) (lf 3293515) (lf 990895278289027110) (lf 873778601320824964)) (node (lf 32438747504683) (lf 1116978477548273692) (lf 32438747504683) (lf 32438747504683)) (node (lf 112713566560397) (lf 8265105220901695832128) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507057823949) (lf 9395339272) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 918813498284261508) (lf 3424627) (lf 8707709977384637136946) (lf 918813498284261508)) (node (lf 33538661834773) (lf 1008905279020367916) (lf 33538661834773) (lf 33538661834773)) (node (lf 51132995510293) (lf 16107044948) (lf 51132995510293) (lf 51132995510293)) (node (lf 136905641205941) (lf 972886377069330440) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 188423) (lf 927848737299611694) (lf 7748524327043827548220) (lf 188423)) (node (lf 35738221977645) (lf 102266258800686) (lf 35738221977645) (lf 35738221977645)) (node (lf 120410684874907) (lf 122605479067668) (lf 120410684874907) (lf 120410684874907)) (node (lf 2056439) (lf 9395699724) (lf 2056439) (lf 2056439))) (node (node (lf 103914386137229) (lf 79170474704912) (lf 9003074066341757288518) (lf 103914386137229)) (node (lf 127007083520135) (lf 864791189650931766) (lf 127007083520135) (lf 127007083520135)) (node (lf 1990887) (lf 1004418178241675324) (lf 1990887) (lf 1990887)) (node (lf 3408159) (lf 9932570644) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2617368583) (lf 3408215) (lf 15838576678) (lf 2617368583)) (node (lf 59927477723179) (lf 7084387479601361141788) (lf 59927477723179) (lf 59927477723179)) (node (lf 12322848423038629232654) (lf 113263120072776) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16175194343) (lf 1062930883167813640) (lf 16175194343) (lf 16175194343))) (node (node (lf 13892706439) (lf 3359103) (lf 909830483788398648) (lf 13892706439)) (node (lf 1098981675319574676) (lf 12482723884) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 119311441649815) (lf 105013292728328) (lf 119311441649815) (lf 119311441649815)) (node (lf 16712130743) (lf 1062968266563715080) (lf 16712130743) (lf 16712130743))) (node (node (lf 5973155861) (lf 900827140340645946) (lf 9003002003250161090620) (lf 5973155861)) (node (lf 1581247) (lf 11677630510) (lf 1581247) (lf 1581247)) (node (lf 53332555702301) (lf 129757338239014) (lf 53332555702301) (lf 53332555702301)) (node (lf 8657838145) (lf 7748515293456293724172) (lf 8657838145) (lf 8657838145))) (node (node (lf 188431) (lf 6863008529720864587792) (lf 14496366680) (lf 188431)) (node (lf 57729259986953) (lf 1116992771199762486) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443547845) (lf 1098986074036666436) (lf 16443547845) (lf 16443547845)) (node (lf 3391789) (lf 882786897804951572) (lf 3391789) (lf 3391789)))) (node (node (node (lf 5033517067) (lf 3318163) (lf 93465468141610) (lf 5033517067)) (node (lf 1974447) (lf 109961632350236) (lf 1974447) (lf 1974447)) (node (lf 63227623530515) (lf 136352864600136) (lf 63227623530515) (lf 63227623530515)) (node (lf 1657395039200706664) (lf 882803388063301640) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 5570207763) (lf 9663963152) (lf 13288128568) (lf 5570207763)) (node (lf 4362543157) (lf 963882476215304236) (lf 4362543157) (lf 4362543157)) (node (lf 5973401673) (lf 129755190755336) (lf 5973401673) (lf 5973401673)) (node (lf 136905775554777) (lf 7969660049559096819724) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 12550643867) (lf 1080977173353726030) (lf 120959433146436) (lf 12550643867)) (node (lf 614467) (lf 9150404814656219037748) (lf 614467) (lf 614467)) (node (lf 794719) (lf 1062954526829281322) (lf 794719) (lf 794719)) (node (lf 3318163) (lf 120955675049996) (lf 3318163) (lf 3318163))) (node (node (lf 1564815) (lf 900799095949033488) (lf 1098993765584797778) (lf 1564815)) (node (lf 99739700883462732043010058) (lf 105565599039546) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13282160193960349040712) (lf 14967046232) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3359031) (lf 7969939277134040809492) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 155659) (lf 3260741) (lf 11945787430) (lf 155659)) (node (lf 319523) (lf 9150593946049359642640) (lf 319523) (lf 319523)) (node (lf 42336231399437) (lf 109964048269376) (lf 42336231399437) (lf 42336231399437)) (node (lf 9224444023324234301610) (lf 1062972122102333528) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 42334217805837) (lf 3195245) (lf 972870984980430890) (lf 42334217805837)) (node (lf 102816619585683) (lf 918829986595848236) (lf 102816619585683) (lf 102816619585683)) (node (lf 64327672045651) (lf 981902372551442516) (lf 64327672045651) (lf 64327672045651)) (node (lf 9224480056519836713138) (lf 990895278289027080) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5704687637) (lf 112155286855724) (lf 1098999263142838328) (lf 5704687637)) (node (lf 7010609527555859234970) (lf 1117024657037197356) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 136354476007624) (lf 1004418175020449804) (lf 136354476007624) (lf 136354476007624)) (node (lf 1056879) (lf 9002776796880513089548) (lf 1056879) (lf 1056879))) (node (node (lf 86322065875085) (lf 7379400270195359711248) (lf 115462009143366) (lf 86322065875085)) (node (lf 1630279) (lf 12080283700) (lf 1630279) (lf 1630279)) (node (lf 1153045214564909216) (lf 115461539381304) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3293461) (lf 6567806583544469602324) (lf 3293461) (lf 3293461)))) (node (node (node (lf 4630585349) (lf 3408207) (lf 945863679390810150) (lf 4630585349)) (node (lf 90068884532266470469812234) (lf 8855220867485170778140) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 130306960629957) (lf 119859653066816) (lf 130306960629957) (lf 130306960629957)) (node (lf 131957302051020) (lf 76972793364488) (lf 131957302051020) (lf 131957302051020))) (node (node (lf 1171471) (lf 3309941) (lf 882803390479368242) (lf 1171471)) (node (lf 64325524332597) (lf 864791188308672556) (lf 64325524332597) (lf 64325524332597)) (node (lf 102762974726248130400518164) (lf 123159664394326) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1117027414004498612) (lf 13556596744) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 5838921751) (lf 900827139937992756) (lf 115461338054716) (lf 5838921751)) (node (lf 106115557187765) (lf 8265006131814288850990) (lf 106115557187765) (lf 106115557187765)) (node (lf 9224371956933029675162) (lf 9932890132) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2023663) (lf 1062926485121597452) (lf 2023663) (lf 2023663))) (node (node (lf 6936696433977169445004) (lf 9664036880) (lf 13556842570) (lf 6936696433977169445004)) (node (lf 127008023044231) (lf 105565330604086) (lf 127008023044231) (lf 127008023044231)) (node (lf 1990851) (lf 1099000917242314812) (lf 1990851) (lf 1990851)) (node (lf 3522847) (lf 7231970434992514236436) (lf 3522847) (lf 3522847)))) (node (node (node (lf 108861718642823) (lf 3539287) (lf 118754235842598) (lf 108861718642823)) (node (lf 1351139265865949226) (lf 102265050841116) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 113813078204559) (lf 1080973869248577608) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040943791) (lf 118753161691144) (lf 16040943791) (lf 16040943791))) (node (node (lf 9346855575561) (lf 3539327) (lf 990895278289027128) (lf 9346855575561)) (node (lf 93696104730989123407855638) (lf 105558753935404) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798002144061571270) (lf 105015306240008) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577781943) (lf 129749620686856) (lf 16577781943) (lf 16577781943))) (node (node (lf 10330573015638220111880) (lf 13087752250) (lf 108864805060676) (lf 10330573015638220111880)) (node (lf 1581121) (lf 123156980039726) (lf 1581121) (lf 1581121)) (node (lf 12839352759550854397980) (lf 882810541734133802) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 17248952545) (lf 8707745985290935238668) (lf 17248952545) (lf 17248952545))) (node (node (lf 1319067) (lf 9150404794865009737744) (lf 129757136912476) (lf 1319067)) (node (lf 57730333745161) (lf 119858981978166) (lf 57730333745161) (lf 57730333745161)) (node (lf 7986815079) (lf 13556768842) (lf 7986815079) (lf 7986815079)) (node (lf 3522861) (lf 8117459186528457113620) (lf 3522861) (lf 3522861)))) (node (node (node (lf 13624254603) (lf 3473761) (lf 103365502009386) (lf 13624254603)) (node (lf 1974417) (lf 112160655638556) (lf 1974417) (lf 1974417)) (node (lf 102158438020456222141603906) (lf 13690896460) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1990771) (lf 972875381952888840) (lf 1990771) (lf 1990771))) (node (node (lf 10403094675) (lf 878297595318222876) (lf 1062960569982206008) (lf 10403094675)) (node (lf 11511308769138242404404) (lf 13690830892) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 5973385289) (lf 860268902083624972) (lf 5973385289) (lf 5973385289)) (node (lf 1153058410315284696) (lf 9002677717688710758412) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 12550627467) (lf 136352529055828) (lf 7969939303522319876164) (lf 12550627467)) (node (lf 1663171) (lf 7527136372163099492404) (lf 1663171) (lf 1663171)) (node (lf 1843423) (lf 882810542271004722) (lf 1843423) (lf 1843423)) (node (lf 3211529) (lf 7969939272735994298380) (lf 3211529) (lf 3211529))) (node (node (lf 2214830097) (lf 918813494458548240) (lf 1098997064119681112) (lf 2214830097)) (node (lf 120410416455883) (lf 8265060181606887161914) (lf 120410416455883) (lf 120410416455883)) (node (lf 1925227) (lf 1564776) (lf 1925227) (lf 1925227)) (node (lf 3178809) (lf 8117540251321749930004) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1204357) (lf 3211591) (lf 118753161838630) (lf 1204357)) (node (lf 1876149) (lf 136349106503696) (lf 1876149) (lf 1876149)) (node (lf 59929625468997) (lf 8855365002464456196160) (lf 59929625468997) (lf 59929625468997)) (node (lf 62129722662957) (lf 134153237332072) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 86321394720907) (lf 3342701) (lf 846774590507515954) (lf 86321394720907)) (node (lf 1089973376620331187) (lf 11677319212) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 64327135158293) (lf 1008926169741606996) (lf 64327135158293) (lf 64327135158293)) (node (lf 66528305913909) (lf 13153894408) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 810733704834072708) (lf 117660831105068) (lf 107764756545596) (lf 810733704834072708)) (node (lf 9224227823600260169882) (lf 7379508373079091216430) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 104576584825608357357961242) (lf 1062954524816015372) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 974959) (lf 7305712370893166362636) (lf 974959) (lf 974959))) (node (node (lf 121506572230797) (lf 8855139796094808195088) (lf 129755660517446) (lf 121506572230797)) (node (lf 98531217785703672605851654) (lf 131953475846196) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 942183) (lf 129755190755384) (lf 942183) (lf 942183)) (node (lf 3490073) (lf 7969759133148945661972) (lf 3490073) (lf 3490073)))) (node (node (node (lf 10000375941) (lf 3539279) (lf 972886377069330470) (lf 10000375941)) (node (lf 129204361715851) (lf 7379508363183486566428) (lf 129204361715851) (lf 129204361715851)) (node (lf 1062970472097464516) (lf 9150666030031676768320) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7584211051) (lf 81367618715656) (lf 7584211051) (lf 7584211051))) (node (node (lf 5301739535) (lf 3375481) (lf 120958225186866) (lf 5301739535)) (node (lf 103915996995733) (lf 1008906378532012076) (lf 103915996995733) (lf 103915996995733)) (node (lf 103367511432038939215151174) (lf 123159932829786) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8121147447) (lf 14764703752) (lf 8121147447) (lf 8121147447))) (node (node (lf 14429642887) (lf 878304194132918326) (lf 129754989428796) (lf 14429642887)) (node (lf 105565801365684) (lf 7527172397661583638574) (lf 105565801365684) (lf 105565801365684)) (node (lf 53332555817045) (lf 105013293416468) (lf 53332555817045) (lf 53332555817045)) (node (lf 1958079) (lf 103363488743436) (lf 1958079) (lf 1958079))) (node (node (lf 8117414155484147122316) (lf 6715425569931664982032) (lf 1062960569982451786) (lf 8117414155484147122316)) (node (lf 8486466154191170060422) (lf 8855337975369133785142) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7852597349) (lf 14966882372) (lf 7852597349) (lf 7852597349)) (node (lf 3309863) (lf 8707709960891962720276) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9740205138888510980100) (lf 3359067) (lf 6936777505910978658346) (lf 9740205138888510980100)) (node (lf 1433647) (lf 8265006121918684200988) (lf 1433647) (lf 1433647)) (node (lf 1071978770998018190) (lf 9150548940839411433544) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 8855513644349823500462) (lf 93462246801416) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1224996691971784712) (lf 878301992559493136) (lf 909834881834975288) (lf 1224996691971784712)) (node (lf 135252682399922) (lf 12885426220) (lf 135252682399922) (lf 135252682399922)) (node (lf 9076798001593970114710) (lf 122608163454984) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528440295513) (lf 6567707499954620760076) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1946378259) (lf 963880284506996808) (lf 8707755023276515573828) (lf 1946378259)) (node (lf 11806492703664705601568) (lf 7084369478396991160372) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 121510733389981) (lf 12819185706) (lf 121510733389981) (lf 121510733389981)) (node (lf 3162371) (lf 891789699013197836) (lf 3162371) (lf 3162371))) (node (node (lf 1826977) (lf 102264245534736) (lf 134156257230956) (lf 1826977)) (node (lf 118760746303684) (lf 9150666024534118629430) (lf 118760746303684) (lf 118760746303684)) (node (lf 16040911047) (lf 1062960575552520266) (lf 16040911047) (lf 16040911047)) (node (lf 3506479) (lf 8117477200926966628372) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13624369291) (lf 3162467) (lf 107763548586026) (lf 13624369291)) (node (lf 32439284441139) (lf 1080949679992766492) (lf 32439284441139) (lf 32439284441139)) (node (lf 120410953375891) (lf 131955086458956) (lf 120410953375891) (lf 120410953375891)) (node (lf 8255332435) (lf 103358120001544) (lf 8255332435) (lf 8255332435))) (node (node (lf 14161207443) (lf 927848736091652124) (lf 852024) (lf 14161207443)) (node (lf 67624059232299) (lf 117653516222508) (lf 67624059232299) (lf 67624059232299)) (node (lf 8120967257) (lf 1004400582834143244) (lf 8120967257) (lf 8120967257)) (node (lf 2056315) (lf 846753699786440716) (lf 2056315) (lf 2056315))) (node (node (lf 1286173) (lf 14362894422) (lf 9002956971651933814852) (lf 1286173)) (node (lf 97926681115943860034904130) (lf 8855301945472603127860) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1843297) (lf 1004423675128807474) (lf 1843297) (lf 1843297)) (node (lf 3178765) (lf 9002983962463372509196) (lf 3178765) (lf 3178765))) (node (node (lf 532513) (lf 8043708236831480463376) (lf 9003074078436385194076) (lf 532513)) (node (lf 120410282221707) (lf 119859250413626) (lf 120410282221707) (lf 120410282221707)) (node (lf 7449960523) (lf 15839518828) (lf 7449960523) (lf 7449960523)) (node (lf 3522875) (lf 990873288862040084) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1597575) (lf 3162443) (lf 891816085010481190) (lf 1597575)) (node (lf 10846928735012479320070) (lf 900805692213264412) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12249124504285601153036) (lf 981890277923520576) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 13429734148749316948012) (lf 801717702841434120) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 112709673787525) (lf 3457393) (lf 7305757427780161077298) (lf 112709673787525)) (node (lf 1482805) (lf 918833285130780716) (lf 1482805) (lf 1482805)) (node (lf 64327403610181) (lf 1080987063388209236) (lf 64327403610181) (lf 64327403610181)) (node (lf 112434528969722038816768052) (lf 107759119400968) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 810733704834072708) (lf 878300895061114926) (lf 8707746011679214305340) (lf 810733704834072708)) (node (lf 35738222026781) (lf 8264961095818015064110) (lf 35738222026781) (lf 35738222026781)) (node (lf 121510733439131) (lf 860280997248581652) (lf 121510733439131) (lf 121510733439131)) (node (lf 2105591) (lf 846753699786588172) (lf 2105591) (lf 2105591))) (node (node (lf 121506840682645) (lf 819734300642869264) (lf 9002956972751445442630) (lf 121506840682645)) (node (lf 127007486189767) (lf 102266795671606) (lf 127007486189767) (lf 127007486189767)) (node (lf 1925349) (lf 12819333180) (lf 1925349) (lf 1925349)) (node (lf 3440925) (lf 8117369114535909539860) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13221666949) (lf 3342675) (lf 14093533222) (lf 13221666949)) (node (lf 128654538793098) (lf 7084369465202851627036) (lf 128654538793098) (lf 128654538793098)) (node (lf 8707854107422429315212) (lf 8265060189303468556360) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449960527) (lf 9932275720) (lf 7449960527) (lf 7449960527))) (node (node (lf 13892722831) (lf 3539321) (lf 972875383026942002) (lf 13892722831)) (node (lf 134702322573461) (lf 900822184887795756) (lf 134702322573461) (lf 134702322573461)) (node (lf 119311441748167) (lf 136354475212896) (lf 119311441748167) (lf 119311441748167)) (node (lf 113038991888536552793096246) (lf 990907372917112840) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 3825393673) (lf 963877534855512118) (lf 8117540273311982485564) (lf 3825393673)) (node (lf 532543) (lf 8265060175009817395246) (lf 532543) (lf 532543)) (node (lf 51133398294557) (lf 122609103093798) (lf 51133398294557) (lf 51133398294557)) (node (lf 8658034785) (lf 9002857861673805905932) (lf 8658034785) (lf 8658034785))) (node (node (lf 270351) (lf 810727103401459728) (lf 14093713490) (lf 270351)) (node (lf 57729259987013) (lf 112162400469046) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852564549) (lf 1004423676336767044) (lf 7852564549) (lf 7852564549)) (node (lf 3244331) (lf 107762072190996) (lf 3244331) (lf 3244331)))) (node (node (node (lf 5033271307) (lf 3178845) (lf 846770192461004842) (lf 5033271307)) (node (lf 16040452267) (lf 7527172387765978988572) (lf 16040452267) (lf 16040452267)) (node (lf 63227757764691) (lf 9150593976835685220424) (lf 63227757764691) (lf 63227757764691)) (node (lf 13577380161132323242088) (lf 990885382684229640) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 87970662170764) (lf 79170474631184) (lf 990899676335603768) (lf 87970662170764)) (node (lf 66524279136309) (lf 1008916274136809516) (lf 66524279136309) (lf 66524279136309)) (node (lf 5973401685) (lf 1564680) (lf 5973401685) (lf 5973401685)) (node (lf 66528305946681) (lf 7305577262904345001996) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 3959644179) (lf 13422362691) (lf 8707773037675025088580) (lf 3959644179)) (node (lf 1153027620231151776) (lf 7896026217641687826484) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 123160135155868) (lf 1004418177033715754) (lf 123160135155868) (lf 123160135155868)) (node (lf 3227907) (lf 8707773006888699510796) (lf 3227907) (lf 3227907))) (node (node (lf 1826971) (lf 8855301925681393827856) (lf 990907373722501202) (lf 1826971)) (node (lf 50033081294923) (lf 7527136375461634375738) (lf 50033081294923) (lf 50033081294923)) (node (lf 66528037642341) (lf 14093639762) (lf 66528037642341) (lf 66528037642341)) (node (lf 3227955) (lf 120956211920916) (lf 3227955) (lf 3227955)))) (node (node (node (lf 15944059559947) (lf 3342691) (lf 115460130095146) (lf 15944059559947)) (node (lf 92487031301390908245950482) (lf 119857237147676) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1089988771729391762) (lf 1117005965339295822) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16846332147) (lf 118753161838600) (lf 16846332147) (lf 16846332147))) (node (node (lf 7748434236364146507923) (lf 13087506460) (lf 990907372917112888) (lf 7748434236364146507923)) (node (lf 103916399648939) (lf 688172) (lf 103916399648939) (lf 103916399648939)) (node (lf 136904298930391) (lf 1004406080392364044) (lf 136904298930391) (lf 136904298930391)) (node (lf 16846315739) (lf 945832893064986636) (lf 16846315739) (lf 16846315739))) (node (node (lf 51131384569877) (lf 15033172035) (lf 9002983993249698086980) (lf 51131384569877)) (node (lf 97926681115943859833552900) (lf 7600959377255090946100) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 12987084341976450695200) (lf 105015977410616) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3375377) (lf 1098955282677825548) (lf 3375377) (lf 3375377))) (node (node (lf 6510092321) (lf 981863889644453904) (lf 6510092321) (lf 6510092321)) (node (lf 8634058124478226456770) (lf 9150666026733141884986) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16846266603) (lf 16376389748) (lf 16846266603) (lf 16846266603)) (node (lf 3440961) (lf 1098959680724336660) (lf 3440961) (lf 3440961)))))) (node (node (node (node (node (lf 155653) (lf 3178821) (lf 11408850982) (lf 155653)) (node (lf 15100813457) (lf 8855401004873196158992) (lf 15100813457) (lf 15100813457)) (node (lf 1679437) (lf 8265042170506912530496) (lf 1679437) (lf 1679437)) (node (lf 16846250187) (lf 1062972121699680338) (lf 16846250187) (lf 16846250187))) (node (node (lf 42333143965709) (lf 3309929) (lf 134151828045866) (lf 42333143965709)) (node (lf 102816485367955) (lf 136349911810076) (lf 102816485367955) (lf 102816485367955)) (node (lf 64327403610195) (lf 9150593980134220103758) (lf 64327403610195) (lf 64327403610195)) (node (lf 16846315731) (lf 12616957960) (lf 16846315731) (lf 16846315731))) (node (node (lf 1946329093) (lf 109955995164716) (lf 1098997064119550008) (lf 1946329093)) (node (lf 102816351084699) (lf 14630469676) (lf 102816351084699) (lf 102816351084699)) (node (lf 136354476007638) (lf 9396019212) (lf 136354476007638) (lf 136354476007638)) (node (lf 1130536563082215610) (lf 6567806579146423091212) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 85837127663781805736280076) (lf 6420169578360718196752) (lf 1098986069003403332) (lf 85837127663781805736280076)) (node (lf 8412634141899923931268) (lf 112162266251316) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1013431976714764448) (lf 1564728) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3522833) (lf 990873288056291348) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1089541) (lf 3342667) (lf 1062952873400696870) (lf 1089541)) (node (lf 25841543503883) (lf 10469343260) (lf 25841543503883) (lf 25841543503883)) (node (lf 130306960629963) (lf 8855401031261475225664) (lf 130306960629963) (lf 130306960629963)) (node (lf 1080994218402152652) (lf 945832893064773640) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 918820095555379338) (lf 3178869) (lf 7305793456577180106802) (lf 918820095555379338)) (node (lf 64325524299827) (lf 1080962874132037676) (lf 64325524299827) (lf 64325524299827)) (node (lf 64327672045589) (lf 16643981396) (lf 64327672045589) (lf 64327672045589)) (node (lf 136355885498596) (lf 108858631045128) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 450583) (lf 1080971124630487086) (lf 7969885255928744820796) (lf 450583)) (node (lf 35738221977629) (lf 7527136368864564609070) (lf 35738221977629) (lf 35738221977629)) (node (lf 138003407855771) (lf 1004406080929234964) (lf 138003407855771) (lf 138003407855771)) (node (lf 2056431) (lf 972854491232010252) (lf 2056431) (lf 2056431))) (node (node (lf 121506572181645) (lf 963849490866208784) (lf 115462277578826) (lf 121506572181645)) (node (lf 127008023109831) (lf 8265006136212335362102) (lf 127008023109831) (lf 127008023109831)) (node (lf 1892547) (lf 972880879511134268) (lf 1892547) (lf 1892547)) (node (lf 3440927) (lf 945837291111645204) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4765048839) (lf 3424599) (lf 16375513126) (lf 4765048839)) (node (lf 59926403964941) (lf 7379535384781250838556) (lf 59926403964941) (lf 59926403964941)) (node (lf 12322920488879339945998) (lf 963880277192114248) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16175194319) (lf 1098959680723648520) (lf 16175194319) (lf 16175194319))) (node (node (lf 13892968591) (lf 3383707) (lf 12616958008) (lf 13892968591)) (node (lf 1499191) (lf 900825483422728236) (lf 1499191) (lf 1499191)) (node (lf 135804116164807) (lf 6375653384) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577880279) (lf 1098997064119549960) (lf 16577880279) (lf 16577880279))) (node (node (lf 3825475593) (lf 927848738104918074) (lf 1062952873401057340) (lf 3825475593)) (node (lf 1564859) (lf 117659421818926) (lf 1564859) (lf 1564859)) (node (lf 51132995575837) (lf 134155384815654) (lf 51132995575837) (lf 51132995575837)) (node (lf 17249018097) (lf 7969876222341210996748) (lf 17249018097) (lf 17249018097))) (node (node (lf 778263) (lf 7084369458605781860368) (lf 129756868477016) (lf 778263)) (node (lf 57730333745221) (lf 12214501430) (lf 57730333745221) (lf 57730333745221)) (node (lf 2007269) (lf 1099000917779185732) (lf 2007269) (lf 2007269)) (node (lf 3440941) (lf 8707745989688981749780) (lf 3440941) (lf 3440941)))) (node (node (node (lf 9597722763) (lf 3375457) (lf 1062942977796014122) (lf 9597722763)) (node (lf 16174669969) (lf 918820091528314908) (lf 16174669969) (lf 16174669969)) (node (lf 63228026216531) (lf 8265069198701746569292) (lf 63228026216531) (lf 63228026216531)) (node (lf 16175194349) (lf 891810587452260360) (lf 16175194349) (lf 16175194349))) (node (node (lf 5570453523) (lf 9664225296) (lf 1062958370958917688) (lf 5570453523)) (node (lf 66524816023605) (lf 1008918473160097836) (lf 66524816023605) (lf 66524816023605)) (node (lf 8120901719) (lf 129757338238984) (lf 8120901719) (lf 8120901719)) (node (lf 141303956283609) (lf 8117234002149041668108) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 14698127515) (lf 13826023502) (lf 13154189380) (lf 14698127515)) (node (lf 680003) (lf 100067638165556) (lf 680003) (lf 680003)) (node (lf 778331) (lf 1099000916034355242) (lf 778331) (lf 778331)) (node (lf 3326211) (lf 9396092940) (lf 3326211) (lf 3326211))) (node (node (lf 8191210140627507527822) (lf 8265042144118633463824) (lf 9003074072938827055186) (lf 8191210140627507527822)) (node (lf 99740291179273090748661770) (lf 7527172404258653405242) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13282196222757368004680) (lf 14765514844) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3424567) (lf 8117513229723985657876) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293509) (lf 1062947375842476070) (lf 77978150488493595035746308)) (node (lf 352291) (lf 123154966773776) (lf 352291) (lf 352291)) (node (lf 59929625469003) (lf 9150503900445091135552) (lf 59929625469003) (lf 59929625469003)) (node (lf 1941613) (lf 1099000919121363032) (lf 1941613) (lf 1941613))) (node (node (lf 81000833945388945089052676) (lf 3244397) (lf 9002983978956046925866) (lf 81000833945388945089052676)) (node (lf 133603213631667) (lf 927837185984806956) (lf 133603213631667) (lf 133603213631667)) (node (lf 51132995624981) (lf 1008923970718318676) (lf 51132995624981) (lf 51132995624981)) (node (lf 2007157) (lf 103361072824328) (lf 2007157) (lf 2007157))) (node (node (lf 83418980840616371454885892) (lf 113254932701228) (lf 129749620686904) (lf 83418980840616371454885892)) (node (lf 9224227824150620029098) (lf 16107044908) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 51133398278219) (lf 1004421473555382284) (lf 51133398278219) (lf 51133398278219)) (node (lf 1056863) (lf 801717703244398604) (lf 1056863) (lf 1056863))) (node (node (lf 103914386186389) (lf 7600761199080276983824) (lf 118760544075846) (lf 103914386186389)) (node (lf 47834058006599) (lf 117659824472116) (lf 47834058006599) (lf 47834058006599)) (node (lf 843877) (lf 122609640030264) (lf 843877) (lf 843877)) (node (lf 3326229) (lf 765693304271880212) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1409392645) (lf 3440975) (lf 972885277557686310) (lf 1409392645)) (node (lf 90068884532267569981440010) (lf 9150368772665060474908) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 121509793800333) (lf 8855446067257749012544) (lf 121509793800333) (lf 121509793800333)) (node (lf 130307833233612) (lf 1062926485121237000) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 1140973579) (lf 3342709) (lf 891810589734125618) (lf 1140973579)) (node (lf 64325255864341) (lf 900819985864507436) (lf 64325255864341) (lf 64325255864341)) (node (lf 1761367) (lf 9150666042126304673878) (lf 1761367) (lf 1761367)) (node (lf 134706416615604) (lf 945866977925742600) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 12282159251) (lf 12080021539) (lf 118759872987196) (lf 12282159251)) (node (lf 106115557187741) (lf 8855301942174068244526) (lf 106115557187741) (lf 106115557187741)) (node (lf 9224371956933029609626) (lf 14966489108) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2023647) (lf 1098955282677432332) (lf 2023647) (lf 2023647))) (node (node (lf 8117288054694580748428) (lf 6715398548333900709904) (lf 129755928952906) (lf 8117288054694580748428)) (node (lf 8486466157489772093634) (lf 7527172402059630149686) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1089999768121016514) (lf 1004413780731969604) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3162407) (lf 103364025614356) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1140924423) (lf 3178841) (lf 1062970465587003430) (lf 1140924423)) (node (lf 1351139264859291660) (lf 7379562406379015110684) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 1071978770998051014) (lf 1117002666804412488) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16040911055) (lf 129749620146184) (lf 16040911055) (lf 16040911055))) (node (node (lf 10035172900632860393480) (lf 1597475) (lf 103361072824376) (lf 10035172900632860393480)) (node (lf 93696104730989123407757334) (lf 1008911876090232876) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8191327264458147414166) (lf 97862910623752) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577650871) (lf 134148204068872) (lf 16577650871) (lf 16577650871))) (node (node (lf 10330573028833030750228) (lf 13087801408) (lf 7748524331441874059332) (lf 10330573028833030750228)) (node (lf 11806208975238779568160) (lf 9150666020136072118318) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 12839366271999003951132) (lf 1004410480452206634) (lf 12839366271999003951132) (lf 12839366271999003951132)) (node (lf 17248952513) (lf 9002893890470824935436) (lf 17248952513) (lf 17248952513))) (node (node (lf 1319063) (lf 100065222246416) (lf 134155183489116) (lf 1319063)) (node (lf 119310502125765) (lf 8855446061760190873654) (lf 119310502125765) (lf 119310502125765)) (node (lf 7047274567) (lf 14966931530) (lf 7047274567) (lf 7047274567)) (node (lf 3359023) (lf 891794097059708948) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11476787339) (lf 3490145) (lf 7748479281151949111338) (lf 11476787339)) (node (lf 16174817425) (lf 927827290783072284) (lf 16174817425) (lf 16174817425)) (node (lf 102158438002440724053245970) (lf 117661435084876) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7852679251) (lf 97863514603528) (lf 7852679251) (lf 7852679251))) (node (node (lf 12013707411) (lf 878301993364799516) (lf 14093533240) (lf 12013707411)) (node (lf 1531963) (lf 113255335444524) (lf 1531963) (lf 1531963)) (node (lf 8120901717) (lf 1004384090159480844) (lf 8120901717) (lf 8120901717)) (node (lf 136905708437720) (lf 765688905285812236) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 14698111115) (lf 1597524) (lf 8117513256112264724548) (lf 14698111115)) (node (lf 1728707) (lf 7600923348458071916596) (lf 1728707) (lf 1728707)) (node (lf 1827035) (lf 1004410480989077554) (lf 1827035) (lf 1827035)) (node (lf 3227913) (lf 8117513225325939146764) (lf 3227913) (lf 3227913))) (node (node (lf 4362346525) (lf 8265060158517142978576) (lf 9003074076237361938520) (lf 4362346525)) (node (lf 129206509478091) (lf 112162668904506) (lf 129206509478091) (lf 129206509478091)) (node (lf 8255283307) (lf 852063) (lf 8255283307) (lf 8255283307)) (node (lf 3359035) (lf 972858890352525332) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1597573) (lf 3227975) (lf 120952453529638) (lf 1597573)) (node (lf 1876101) (lf 810733698323677212) (lf 1876101) (lf 1876101)) (node (lf 51132458639373) (lf 9150512907644345892928) (lf 51132458639373) (lf 51132458639373)) (node (lf 62129722466349) (lf 1099008066416705644) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 112709673787531) (lf 3285391) (lf 11945836594) (lf 112709673787531)) (node (lf 1089971177462849682) (lf 819754091852234796) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 51133264076869) (lf 1080983764853276756) (lf 51133264076869) (lf 51133264076869)) (node (lf 13724918087124272316500) (lf 945863679390810120) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 85771907383428) (lf 136347495268387) (lf 7748515319844572790844) (lf 85771907383428)) (node (lf 1548349) (lf 98967723868206) (lf 1548349) (lf 1548349)) (node (lf 104576584825608357357895706) (lf 1062972117002059788) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 909407) (lf 97865930522636) (lf 909407) (lf 909407))) (node (node (lf 121508719730843) (lf 9150287701274697891856) (lf 134153707094086) (lf 121508719730843)) (node (lf 98531217821732469624815622) (lf 136351522422836) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 942187) (lf 129757338239032) (lf 942187) (lf 942187)) (node (lf 3522841) (lf 765693307493105684) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1155205) (lf 3162451) (lf 1062958370958917670) (lf 1155205)) (node (lf 129205167022219) (lf 8264952078723155656732) (lf 129205167022219) (lf 129205167022219)) (node (lf 990904631520952460) (lf 131954281152576) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7584211047) (lf 846758097832804360) (lf 7584211047) (lf 7584211047))) (node (node (lf 5301985295) (lf 3424633) (lf 11946229810) (lf 5301985295)) (node (lf 134702859460787) (lf 1116992771199516716) (lf 134702859460787) (lf 134702859460787)) (node (lf 103366625961301253300994070) (lf 136354072559706) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7986896951) (lf 851976) (lf 7986896951) (lf 7986896951))) (node (node (lf 14429905047) (lf 900827140072210486) (lf 134153036005436) (lf 14429905047)) (node (lf 105565801365660) (lf 7600959373956556062766) (lf 105565801365660) (lf 105565801365660)) (node (lf 53332555817037) (lf 1062954525352886292) (lf 53332555817037) (lf 53332555817037)) (node (lf 9445859000902036996286) (lf 7748479264659274694668) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 8117414157133615890572) (lf 7084360451406527102992) (lf 9003074068540780544074) (lf 8117414157133615890572)) (node (lf 8486466157489704943750) (lf 9150485880549023481910) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7047258181) (lf 945863686705791044) (lf 7047258181) (lf 7047258181)) (node (lf 3326247) (lf 9002857866071852417044) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1138699) (lf 3391835) (lf 7231925411090868355114) (lf 1138699)) (node (lf 11142328850567594852366) (lf 8855301932278463594524) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8781650092016033906830) (lf 117661166649416) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1974385) (lf 846770192460890120) (lf 1974385) (lf 1974385))) (node (node (lf 1224996691971768328) (lf 878304191582781456) (lf 13153894456) (lf 1224996691971768328)) (node (lf 1107989974220161174) (lf 918844280247222316) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1777753) (lf 107764957872136) (lf 1777753) (lf 1777753)) (node (lf 66528440295481) (lf 666609714423037964) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1946378251) (lf 981894683016511560) (lf 9002902928456405270596) (lf 1946378251)) (node (lf 11806492703664705568800) (lf 7379517383576880857140) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 123709890863261) (lf 11409285162) (lf 123709890863261) (lf 123709890863261)) (node (lf 3187075) (lf 9002902897670079692812) (lf 3187075) (lf 3187075))) (node (node (lf 1269911) (lf 7379562399781945344016) (lf 8117540285406610391122) (lf 1269911)) (node (lf 14497161414) (lf 131953610063926) (lf 14497161414) (lf 14497161414)) (node (lf 16577781959) (lf 1062972121162809418) (lf 16577781959) (lf 16577781959)) (node (lf 3522863) (lf 8707773011286746021908) (lf 3522863) (lf 3522863)))) (node (node (node (lf 13624500363) (lf 3195235) (lf 882798992432857130) (lf 13624500363)) (node (lf 63225878437907) (lf 1116978477548601372) (lf 63225878437907) (lf 63225878437907)) (node (lf 133605092909203) (lf 136353133035596) (lf 133605092909203) (lf 133605092909203)) (node (lf 7718199347) (lf 107756703383560) (lf 7718199347) (lf 7718199347))) (node (node (lf 12013756563) (lf 107212853379100) (lf 15838576696) (lf 12013756563)) (node (lf 94902964506261946789871642) (lf 119852807913516) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 8120901705) (lf 105012756152332) (lf 8120901705) (lf 8120901705)) (node (lf 8255332411) (lf 882782497342275596) (lf 8255332411) (lf 8255332411))) (node (node (lf 15944730714125) (lf 1008926176385433690) (lf 8117540277710028996676) (lf 15944730714125)) (node (lf 97926090784102505085681668) (lf 9150449850652492824628) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 12987084341976450695256) (lf 1062954527366152242) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3244301) (lf 8707854071681992327180) (lf 3244301) (lf 3244301))) (node (node (lf 794657) (lf 8265069165716397735952) (lf 1099008059235991656) (lf 794657)) (node (lf 129206375243915) (lf 8855446063959214129210) (lf 129206375243915) (lf 129206375243915)) (node (lf 8255266891) (lf 16375513151) (lf 8255266891) (lf 8255266891)) (node (lf 3350935) (lf 8707854076080038838292) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204363) (lf 3195211) (lf 12616957990) (lf 1204363)) (node (lf 10847144907794593103878) (lf 85767544471580) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12249124504285601103884) (lf 1008911876090396736) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 13429720636300764741676) (lf 846753699786227720) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 112710479126669) (lf 3482023) (lf 103366038880306) (lf 112710479126669)) (node (lf 33538930286643) (lf 927840484519739436) (lf 33538930286643) (lf 33538930286643)) (node (lf 48933972254741) (lf 1117015860944044116) (lf 48933972254741) (lf 48933972254741)) (node (lf 13724904574675183108148) (lf 1062957271447273480) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 98966516703364) (lf 878301994572759086) (lf 9002893916859104002108) (lf 98966516703364)) (node (lf 33539064504365) (lf 9150404811357684154414) (lf 33539064504365) (lf 33539064504365)) (node (lf 138003542139083) (lf 1004396185324437524) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105583) (lf 882782497342423052) (lf 2105583) (lf 2105583))) (node (node (lf 103914654638221) (lf 864770297587662864) (lf 972886378143219782) (lf 103914654638221)) (node (lf 113812943986823) (lf 7379562420672666271798) (lf 113812943986823) (lf 113812943986823)) (node (lf 1990885) (lf 12617244732) (lf 1990885) (lf 1990885)) (node (lf 3490077) (lf 8707664924895688933396) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1613957) (lf 3391829) (lf 14496235558) (lf 1613957)) (node (lf 128655344099466) (lf 8855256896282189807644) (lf 128655344099466) (lf 128655344099466)) (node (lf 1062970472097415308) (lf 9150503904843137646664) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 7449927759) (lf 945837291111350280) (lf 7449927759) (lf 7449927759))) (node (node (lf 11745222795) (lf 3187075) (lf 1062947375842918450) (lf 11745222795)) (node (lf 12685058197) (lf 102260219002924) (lf 12685058197) (lf 12685058197)) (node (lf 135804250415315) (lf 136355548954736) (lf 135804250415315) (lf 135804250415315)) (node (lf 16712130803) (lf 1062964968028782600) (lf 16712130803) (lf 16712130803))) (node (node (lf 5972877321) (lf 981891933365026870) (lf 972880880585080892) (lf 5972877321)) (node (lf 516155) (lf 927837186387722286) (lf 516155) (lf 516155)) (node (lf 51133398229021) (lf 1564710) (lf 51133398229021) (lf 51133398229021)) (node (lf 8658034753) (lf 7305793435686459179020) (lf 8658034753) (lf 8658034753))) (node (node (lf 778273) (lf 8264952072126085890064) (lf 129756465823826) (lf 778273)) (node (lf 40136939708425) (lf 113261912113206) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443613413) (lf 107764958167108) (lf 16443613413) (lf 16443613413)) (node (lf 3309867) (lf 7748515297854340235284) (lf 3309867) (lf 3309867)))) (node (node (node (lf 2885804043) (lf 3244381) (lf 882798990016839722) (lf 2885804043)) (node (lf 1071961176664260750) (lf 900805693018800156) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 47834460741651) (lf 123158724870216) (lf 47834460741651) (lf 47834460741651)) (node (lf 1657386792662171752) (lf 1062942977795899400) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1204243) (lf 963877532305375248) (lf 107759119401016) (lf 1204243)) (node (lf 4362543159) (lf 1117002666804314156) (lf 4362543159) (lf 4362543159)) (node (lf 66526963769431) (lf 778248) (lf 66526963769431) (lf 66526963769431)) (node (lf 66527500640313) (lf 7453151215494289850380) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 6107389979) (lf 13423370312) (lf 9002920942854914785348) (lf 6107389979)) (node (lf 1597507) (lf 8043600170231632674868) (lf 1597507) (lf 1597507)) (node (lf 1008927827197264028) (lf 1004421475568648234) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3260675) (lf 9002920912068589207564) (lf 3260675) (lf 3260675))) (node (node (lf 1237135) (lf 9150449830861283524624) (lf 8707854110164899299410) (lf 1237135)) (node (lf 58829174317131) (lf 8265006138411358617658) (lf 58829174317131) (lf 58829174317131)) (node (lf 66528037642313) (lf 14966997074) (lf 66528037642313) (lf 66528037642313)) (node (lf 3277107) (lf 9932963860) (lf 3277107) (lf 3277107)))) (node (node (node (lf 24740152582155) (lf 3178857) (lf 118758665027626) (lf 24740152582155)) (node (lf 92487031319405306755432466) (lf 9150593952646429409308) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1089990970752647314) (lf 13825114190) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16443662547) (lf 120952453529608) (lf 16443662547) (lf 16443662547))) (node (node (lf 1220629) (lf 107214061027372) (lf 1062964968028782648) (lf 1220629)) (node (lf 103916399648923) (lf 1008923970718318636) (lf 103916399648923) (lf 103916399648923)) (node (lf 136903762043081) (lf 882810539720867852) (lf 136903762043081) (lf 136903762043081)) (node (lf 16846315707) (lf 972854491231862796) (lf 16846315707) (lf 16846315707))) (node (node (lf 51131384569869) (lf 15033983072) (lf 990899677141106756) (lf 51131384569869)) (node (lf 125907840344261) (lf 900818887158333492) (lf 125907840344261) (lf 125907840344261)) (node (lf 12987084341976450662432) (lf 107764957872184) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3408145) (lf 9003074034455920082956) (lf 3408145) (lf 3408145))) (node (node (lf 10805813393) (lf 1008885487811330064) (lf 10805813393) (lf 10805813393)) (node (lf 8043708269824413548682) (lf 131953878499386) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15906726091) (lf 1004421478253002834) (lf 15906726091) (lf 15906726091)) (node (lf 3473729) (lf 93462246801446) (lf 3473729) (lf 3473729)))))) (node (node (node (node (node (lf 90119) (lf 3195205) (lf 990885382684229670) (lf 90119)) (node (lf 15101075617) (lf 117657408552976) (lf 15101075617) (lf 15101075617)) (node (lf 51132458688581) (lf 8855337980866691924032) (lf 51132458688581) (lf 51132458688581)) (node (lf 16846250155) (lf 1099000918718709842) (lf 16846250155) (lf 16846250155))) (node (node (lf 42334217707533) (lf 3342697) (lf 7969939289228668715050) (lf 42334217707533)) (node (lf 133603213615283) (lf 810743593928343596) (lf 133603213615283) (lf 133603213615283)) (node (lf 48933972369429) (lf 9150666037728258162766) (lf 48933972369429) (lf 48933972369429)) (node (lf 16846315699) (lf 945859281344233480) (lf 16846315699) (lf 16846315699))) (node (node (lf 3557007381) (lf 109964249595948) (lf 120953259130936) (lf 3557007381)) (node (lf 138001260109995) (lf 1117015860944044076) (lf 138001260109995) (lf 138001260109995)) (node (lf 136354006221000) (lf 14966423564) (lf 136354006221000) (lf 136354006221000)) (node (lf 1056891) (lf 765688906225369100) (lf 1056891) (lf 1056891))) (node (node (lf 85837127663780156267462668) (lf 6641530507245635469328) (lf 9003074065242245660740) (lf 85837127663780156267462668)) (node (lf 1026930679425286276) (lf 113261777895476) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9445746397716005191840) (lf 778296) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3522835) (lf 1062930883167961108) (lf 3522835) (lf 3522835)))) (node (node (node (lf 872488965) (lf 3391821) (lf 1098981670956531750) (lf 872488965)) (node (lf 58827831894059) (lf 6715398554930970476572) (lf 58827831894059) (lf 58827831894059)) (node (lf 121509793849485) (lf 117660629778496) (lf 121509793849485) (lf 121509793849485)) (node (lf 131957302051044) (lf 972854491231649800) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 918820095354028164) (lf 3195253) (lf 107764085456946) (lf 918820095354028164)) (node (lf 64324987412501) (lf 12080021548) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327135043605) (lf 8855446079352376918102) (lf 64327135043605) (lf 64327135043605)) (node (lf 1117027414004498612) (lf 1062958370958917640) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 712727) (lf 13087653934) (lf 9002902924058358759484) (lf 712727)) (node (lf 35738221912093) (lf 7600923345159537033262) (lf 35738221912093) (lf 35738221912093)) (node (lf 9224371956933029675210) (lf 882810540257738772) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056415) (lf 990868890009927692) (lf 2056415) (lf 2056415))) (node (node (lf 121508719730837) (lf 1008885487811002384) (lf 118760812511306) (lf 121508719730837)) (node (lf 118211393151111) (lf 8855301946572114755638) (lf 118211393151111) (lf 118211393151111)) (node (lf 1990891) (lf 105015977771068) (lf 1990891) (lf 1990891)) (node (lf 3473695) (lf 990873288056438804) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13355835527) (lf 3473751) (lf 1062964968028782630) (lf 13355835527)) (node (lf 59927477723149) (lf 8855274910680699322396) (lf 59927477723149) (lf 59927477723149)) (node (lf 12322920488879339913230) (lf 981894675970031688) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16175194287) (lf 93461307244552) (lf 16175194287) (lf 16175194287))) (node (node (lf 7600842263877932630150) (lf 3408255) (lf 945859281344233528) (lf 7600842263877932630150)) (node (lf 31339772796967) (lf 918839882200645676) (lf 31339772796967) (lf 31339772796967)) (node (lf 118211661586583) (lf 105014769303560) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577880247) (lf 1062970465587003400) (lf 16577880247) (lf 16577880247))) (node (node (lf 5973155849) (lf 963877535123947578) (lf 1098981670956892220) (lf 5973155849)) (node (lf 1564855) (lf 119858445107246) (lf 1564855) (lf 1564855)) (node (lf 12839366271999406669900) (lf 105014769418282) (lf 12839366271999406669900) (lf 12839366271999406669900)) (node (lf 17249018081) (lf 8117450174931155845132) (lf 17249018081) (lf 17249018081))) (node (node (lf 778255) (lf 819734302656217104) (lf 134154915053656) (lf 778255)) (node (lf 48933166948361) (lf 8265105215404137693238) (lf 48933166948361) (lf 48933166948361)) (node (lf 1876165) (lf 13288333382) (lf 1876165) (lf 1876165)) (node (lf 3457325) (lf 9002893894868871446548) (lf 3457325) (lf 3457325)))) (node (node (node (lf 10403029131) (lf 3408225) (lf 1098971775351849002) (lf 10403029131)) (node (lf 1581201) (lf 8043699236229295472668) (lf 1581201) (lf 1581201)) (node (lf 50033618214931) (lf 113263388508236) (lf 50033618214931) (lf 50033618214931)) (node (lf 17248952557) (lf 11945787400) (lf 17248952557) (lf 17248952557))) (node (node (lf 82814444134824463330082835) (lf 13087408144) (lf 13556596792) (lf 82814444134824463330082835)) (node (lf 8120639541) (lf 1080976068271767596) (lf 8120639541) (lf 8120639541)) (node (lf 66526963769429) (lf 134153237331976) (lf 66526963769429) (lf 66526963769429)) (node (lf 1153058410315284696) (lf 666609717644263436) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 12550627475) (lf 117660831105108) (lf 129755526299716) (lf 12550627475)) (node (lf 1614019) (lf 102266661453876) (lf 1614019) (lf 1614019)) (node (lf 778327) (lf 105015306289202) (lf 778327) (lf 778327)) (node (lf 3350935) (lf 129751768203276) (lf 3350935) (lf 3350935))) (node (node (lf 1318945) (lf 9150485859658302554128) (lf 9003002018643323879512) (lf 1318945)) (node (lf 99740291233316286277107722) (lf 900822185693216826) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 13282196226605860044872) (lf 14764728412) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3506487) (lf 945837292588253204) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1106053) (lf 3342661) (lf 103358120001574) (lf 1106053)) (node (lf 417827) (lf 9150666003643397701648) (lf 417827) (lf 417827)) (node (lf 51132458688525) (lf 112163071557696) (lf 51132458688525) (lf 51132458688525)) (node (lf 62129722712141) (lf 1099000919389798492) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 81000834017446539126980612) (lf 3260781) (lf 1098971775352242218) (lf 81000834017446539126980612)) (node (lf 133603213598867) (lf 95663149137964) (lf 133603213598867) (lf 133603213598867)) (node (lf 64327135158341) (lf 1117010363385823316) (lf 64327135158341) (lf 64327135158341)) (node (lf 66528306159701) (lf 1062952873400696840) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 99516339626131) (lf 113262784528428) (lf 134148204068920) (lf 99516339626131)) (node (lf 9224227824150620029082) (lf 16643981356) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 67626072694859) (lf 76972793782284) (lf 67626072694859) (lf 67626072694859)) (node (lf 1007735) (lf 6936777489418304241676) (lf 1007735) (lf 1007735))) (node (node (lf 121506572230805) (lf 702640712344371216) (lf 120959567364166) (lf 121506572230805)) (node (lf 56630687948871) (lf 119858847760436) (lf 56630687948871) (lf 56630687948871)) (node (lf 876645) (lf 122610311200824) (lf 876645) (lf 876645)) (node (lf 3375385) (lf 6936741465019331723284) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4630618117) (lf 3457359) (lf 1098986069003108390) (lf 4630618117)) (node (lf 102816082649227) (lf 95667980976156) (lf 102816082649227) (lf 102816082649227)) (node (lf 130305886822541) (lf 9150593972437638709312) (lf 130305886822541) (lf 130305886822541)) (node (lf 131957302001868) (lf 1098955282677071880) (lf 131957302001868) (lf 131957302001868))) (node (node (lf 1140973575) (lf 3252619) (lf 8707755013380910923826) (lf 1140973575)) (node (lf 64325524299797) (lf 100061195714604) (lf 64325524299797) (lf 64325524299797)) (node (lf 48934106587207) (lf 131955757547606) (lf 48934106587207) (lf 48934106587207)) (node (lf 136355885383860) (lf 14093533192) (lf 136355885383860) (lf 136355885383860))) (node (node (lf 14429642899) (lf 12080144436) (lf 120958896275516) (lf 14429642899)) (node (lf 103916399665309) (lf 9150449847353957941294) (lf 103916399665309) (lf 103916399665309)) (node (lf 9224371956382669815962) (lf 945860935041040404) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2023615) (lf 7231970430594467725324) (lf 2023615) (lf 2023615))) (node (node (lf 8117414157133615939732) (lf 9150368766067990708240) (lf 134153975529546) (lf 8117414157133615939732)) (node (lf 7896134315035445444742) (lf 900819986669961270) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1876069) (lf 13154902084) (lf 1876069) (lf 1876069)) (node (lf 3211559) (lf 7969840197942238478356) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1140924421) (lf 3211609) (lf 129749620686886) (lf 1140924421)) (node (lf 11068532865973856059404) (lf 7600923335263932383260) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 999912930287337614) (lf 13422461000) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16040911023) (lf 134148203528200) (lf 16040911023) (lf 16040911023))) (node (node (lf 1224988445433233416) (lf 107212047745040) (lf 1062952873400696888) (lf 1224988445433233416)) (node (lf 135801968418967) (lf 1080969471201902636) (lf 135801968418967) (lf 135801968418967)) (node (lf 9076798002144061571222) (lf 12818251784) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9150697582724241866934) (lf 1099008059235991560) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10330573028833030750216) (lf 927851487487967304) (lf 7969885260326791331908) (lf 10330573028833030750216)) (node (lf 11806492703664705601592) (lf 131953073193006) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 123709890977997) (lf 1004411579963850794) (lf 123709890977997) (lf 123709890977997)) (node (lf 17248821441) (lf 108861046964236) (lf 17248821441) (lf 17248821441))) (node (node (lf 1319055) (lf 837748701165731856) (lf 15838576744) (lf 1319055)) (node (lf 118760746303684) (lf 9150593966940080570422) (lf 118760746303684) (lf 118760746303684)) (node (lf 7047274535) (lf 1004418179181199434) (lf 7047274535) (lf 7047274535)) (node (lf 3408175) (lf 8707754996888236507156) (lf 3408175) (lf 3408175)))) (node (node (node (lf 13624270987) (lf 3514795) (lf 846770195413827626) (lf 13624270987)) (node (lf 131954281660560) (lf 8855364982673246896156) (lf 131954281660560) (lf 131954281660560)) (node (lf 102158438020455122562727954) (lf 119860458373196) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7852679219) (lf 1062947375842476040) (lf 7852679219) (lf 7852679219))) (node (node (lf 14161191059) (lf 878304192388087836) (lf 14496235576) (lf 14161191059)) (node (lf 33539064487979) (lf 1117005965339246636) (lf 33539064487979) (lf 33539064487979)) (node (lf 66526963769417) (lf 122604942049292) (lf 66526963769417) (lf 66526963769417)) (node (lf 140754200477912) (lf 801717702841647116) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 14698373275) (lf 981902379597906006) (lf 945863680867319876) (lf 14698373275)) (node (lf 1613893) (lf 864790090139303988) (lf 1613893) (lf 1613893)) (node (lf 1827031) (lf 11946156082) (lf 1827031) (lf 1827031)) (node (lf 3293449) (lf 9002956940865608237068) (lf 3293449) (lf 3293449))) (node (node (lf 6509830173) (lf 112159850332176) (lf 1062970465587101788) (lf 6509830173)) (node (lf 113813212455051) (lf 113262180548666) (lf 113813212455051) (lf 113813212455051)) (node (lf 7315742795) (lf 1826920) (lf 7315742795) (lf 7315742795)) (node (lf 3391803) (lf 8707836061681529323540) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1138823) (lf 3293511) (lf 129749620293670) (lf 1138823)) (node (lf 15302295684) (lf 819740897712635932) (lf 15302295684) (lf 15302295684)) (node (lf 59928551661581) (lf 113262583201856) (lf 59928551661581) (lf 59928551661581)) (node (lf 13429734148749317144620) (lf 666609712007053320) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 112710479093899) (lf 3375473) (lf 1062947375842525234) (lf 112710479093899)) (node (lf 1089973376486105234) (lf 864790088797028396) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 64327672078421) (lf 1117012562409111636) (lf 64327672078421) (lf 64327672078421)) (node (lf 13724918087124272316468) (lf 972885277557686280) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 98966516703378) (lf 136347495456812) (lf 7969876248729490063420) (lf 98966516703378)) (node (lf 35738222026805) (lf 7084369475098456277038) (lf 35738222026805) (lf 35738222026805)) (node (lf 121510733439179) (lf 1098983321835044876) (lf 121510733439179) (lf 121510733439179)) (node (lf 115457138689183988937637950) (lf 801717706465624076) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 88521223348365) (lf 85771570872336) (lf 8117513257211776352326) (lf 88521223348365)) (node (lf 98531217821735768159698950) (lf 7084387493895012302902) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 106994141370981130044981282) (lf 134153237332024) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3375389) (lf 7231925398996240449556) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13221601413) (lf 3227987) (lf 13556596774) (lf 13221601413)) (node (lf 102266259726474) (lf 8855247889082935050268) (lf 102266259726474) (lf 102266259726474)) (node (lf 1062962225558880396) (lf 136352327729216) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7584211023) (lf 882786895388639240) (lf 7584211023) (lf 7584211023))) (node (node (lf 9731956875) (lf 3449251) (lf 129754318340146) (lf 9731956875)) (node (lf 12148170901) (lf 12214255660) (lf 12148170901) (lf 12148170901)) (node (lf 103367511432038939215151126) (lf 9150666047623862812768) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986798679) (lf 15838576648) (lf 7986798679) (lf 7986798679))) (node (node (lf 963870385950048390) (lf 927848737836482614) (lf 7969939299124273365052) (lf 963870385950048390)) (node (lf 103916332548252) (lf 900815588623450158) (lf 103916332548252) (lf 103916332548252)) (node (lf 53332555816989) (lf 1099000914557960212) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105473) (lf 846753702739410956) (lf 2105473) (lf 2105473))) (node (node (lf 270363) (lf 7379508356586416799760) (lf 118761349382226) (lf 270363)) (node (lf 1646665) (lf 109963377180726) (lf 1646665) (lf 1646665)) (node (lf 7852630117) (lf 1004418178778546244) (lf 7852630117) (lf 7852630117)) (node (lf 3162411) (lf 7305793440084505690132) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1812045835) (lf 3440987) (lf 7305712387385840779306) (lf 1812045835)) (node (lf 11142328850567594819598) (lf 9150449837458353291292) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1728595) (lf 119860189937736) (lf 1728595) (lf 1728595)) (node (lf 62129856946281) (lf 11408850952) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9731956877) (lf 900827137522073616) (lf 945863679390810168) (lf 9731956877)) (node (lf 135252682399894) (lf 109956800512044) (lf 135252682399894) (lf 135252682399894)) (node (lf 53332287348821) (lf 122608700391432) (lf 53332287348821) (lf 53332287348821)) (node (lf 66528306077785) (lf 6936642381429482881036) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 3959660571) (lf 1080973874818842696) (lf 111063828348996) (lf 3959660571)) (node (lf 12953559201) (lf 7527091336166825705524) (lf 12953559201) (lf 12953559201)) (node (lf 123160135155916) (lf 14966669354) (lf 123160135155916) (lf 123160135155916)) (node (lf 3195139) (lf 111060070252556) (lf 3195139) (lf 3195139))) (node (node (lf 1269903) (lf 864770298930003984) (lf 8707836095766389784658) (lf 1269903)) (node (lf 14497161412) (lf 136351656640566) (lf 14497161412) (lf 14497161412)) (node (lf 135255904018630) (lf 1099000918181838922) (lf 135255904018630) (lf 135255904018630)) (node (lf 3162419) (lf 115458653700116) (lf 3162419) (lf 3162419)))) (node (node (node (lf 7453250302387237781643) (lf 3260771) (lf 108863060230186) (lf 7453250302387237781643)) (node (lf 92484965266054652776169490) (lf 10469670940) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1089990970954113218) (lf 981897974504915022) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 111830139851395719213236274) (lf 458760) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 14161240211) (lf 981891931620196380) (lf 16375513144) (lf 14161240211)) (node (lf 94905178124558541550665754) (lf 123151745450028) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 103972048137830297584173128) (lf 122604942196748) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 8255266875) (lf 891789696731234316) (lf 8255266875) (lf 8255266875))) (node (node (lf 33537050976269) (lf 14631329882) (lf 972885278631592004) (lf 33537050976269)) (node (lf 97926681079912863791333380) (lf 105565196386356) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 12986944728738600517664) (lf 1062972119552196658) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3293453) (lf 9003001976861882023948) (lf 3293453) (lf 3293453))) (node (node (lf 4362346513) (lf 113259361976336) (lf 4362346513) (lf 4362346513)) (node (lf 129207314800843) (lf 9150593969139103825978) (lf 129207314800843) (lf 129207314800843)) (node (lf 7181262891) (lf 16376127604) (lf 7181262891) (lf 7181262891)) (node (lf 3375425) (lf 9003001981259928535060) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1597579) (lf 3244363) (lf 945859281344233510) (lf 1597579)) (node (lf 10847144912192639614982) (lf 1008892084880769052) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 121509793849541) (lf 1116998268757901376) (lf 121509793849541) (lf 121509793849541)) (node (lf 13429734148748914294828) (lf 882782497342062600) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 112710479093893) (lf 3506545) (lf 7969840214434912895026) (lf 112710479093893)) (node (lf 31339638579221) (lf 98961684070444) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327403610133) (lf 15033172052) (lf 64327403610133) (lf 64327403610133)) (node (lf 13724918087123332661300) (lf 1098986069003108360) (lf 13724918087123332661300) (lf 13724918087123332661300))) (node (node (lf 1237015) (lf 878304193596047406) (lf 7453376421863937851452) (lf 1237015)) (node (lf 33539064504349) (lf 100067235512366) (lf 33539064504349) (lf 33539064504349)) (node (lf 121510733373595) (lf 1004400583371014164) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105567) (lf 891789696731381772) (lf 2105567) (lf 2105567))) (node (node (lf 121506840682637) (lf 900799095143497744) (lf 1062958370959196230) (lf 121506840682637)) (node (lf 127008023060679) (lf 7527136373262611120182) (lf 127008023060679) (lf 127008023060679)) (node (lf 1876163) (lf 14966816828) (lf 1876163) (lf 1876163)) (node (lf 3522845) (lf 846758097833099284) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2617319431) (lf 3424597) (lf 14764703782) (lf 2617319431)) (node (lf 1053944579064422538) (lf 9150404801462079504412) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 1695823) (lf 112163608428616) (lf 1695823) (lf 1695823)) (node (lf 7449731119) (lf 990873288056143880) (lf 7449731119) (lf 7449731119))) (node (node (lf 13892706443) (lf 3219847) (lf 882808885621522488) (lf 13892706443)) (node (lf 16443220149) (lf 1080966172666970156) (lf 16443220149) (lf 16443220149)) (node (lf 119311441748119) (lf 105012755791880) (lf 119311441748119) (lf 119311441748119)) (node (lf 16712130791) (lf 1098993765584617480) (lf 16712130791) (lf 16712130791))) (node (node (lf 3825377289) (lf 1008913531129298998) (lf 9002983988851651575868) (lf 3825377289)) (node (lf 516151) (lf 8265069182209072152622) (lf 516151) (lf 516151)) (node (lf 53332555767885) (lf 122609640030246) (lf 53332555767885) (lf 53332555767885)) (node (lf 8657969249) (lf 7453367388276404027404) (lf 8657969249) (lf 8657969249))) (node (node (lf 221207) (lf 8855247882485865283600) (lf 134154512400466) (lf 221207)) (node (lf 57730333745223) (lf 1008906378532257846) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906676933) (lf 1062957277017636932) (lf 15906676933) (lf 15906676933)) (node (lf 3326251) (lf 7969876226739257507860) (lf 3326251) (lf 3326251)))) (node (node (node (lf 2885902347) (lf 3277149) (lf 11408965674) (lf 2885902347)) (node (lf 1581231) (lf 8265042150715703230492) (lf 1581231) (lf 1581231)) (node (lf 63228026200147) (lf 9150666034429723279432) (lf 63228026200147) (lf 63228026200147)) (node (lf 1657395039200723052) (lf 1098971775351734280) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 1812111379) (lf 981891930814890000) (lf 1062957271447273528) (lf 1812111379)) (node (lf 66524816023607) (lf 13422362668) (lf 66524816023607) (lf 66524816023607)) (node (lf 6510288983) (lf 1826824) (lf 6510288983) (lf 6510288983)) (node (lf 113643749955258445950812216) (lf 81373255860236) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10537361555) (lf 13691805772) (lf 115461874925636) (lf 10537361555)) (node (lf 565315) (lf 8264961099116549947444) (lf 565315) (lf 565315)) (node (lf 121510666272924) (lf 1004423674591936554) (lf 121510666272924) (lf 121510666272924)) (node (lf 3285391) (lf 115458116829196) (lf 3285391) (lf 3285391))) (node (node (lf 1564823) (lf 105562780467216) (lf 9003002015344788996178) (lf 1564823)) (node (lf 58829979639883) (lf 8855301948771138011194) (lf 58829979639883) (lf 58829979639883)) (node (lf 108807751488355205487820872) (lf 14497079384) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3309875) (lf 129752305074196) (lf 3309875) (lf 3309875)))) (node (node (node (lf 42332338626571) (lf 3211625) (lf 120957688315946) (lf 42332338626571)) (node (lf 102816619602099) (lf 123155772080156) (lf 102816619602099) (lf 102816619602099)) (node (lf 8929206034056095482002) (lf 117661569302606) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16443662515) (lf 129749620293640) (lf 16443662515) (lf 16443662515))) (node (node (lf 1946329107) (lf 107214463729708) (lf 1098993765584617528) (lf 1946329107)) (node (lf 138001394393267) (lf 1117010363385823276) (lf 138001394393267) (lf 138001394393267)) (node (lf 136904298930377) (lf 1004410478438940684) (lf 136904298930377) (lf 136904298930377)) (node (lf 16846250203) (lf 76972793577484) (lf 16846250203) (lf 16846250203))) (node (node (lf 85835946946058649289785356) (lf 16107724912) (lf 8707854102468317904964) (lf 85835946946058649289785356)) (node (lf 112713432342661) (lf 8265042163909842763828) (lf 112713432342661) (lf 112713432342661)) (node (lf 141302345474265) (lf 122608700391480) (lf 141302345474265) (lf 141302345474265)) (node (lf 3440913) (lf 882786895388786708) (lf 3440913) (lf 3440913))) (node (node (lf 12953329821) (lf 1116971880478834704) (lf 12953329821) (lf 12953329821)) (node (lf 8634004080183119200394) (lf 136351925076026) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15906726059) (lf 1004423677276291154) (lf 15906726059) (lf 15906726059)) (node (lf 3506497) (lf 846770192460890150) (lf 3506497) (lf 3506497)))))) (node (node (node (node (node (lf 155655) (lf 3227973) (lf 1098971775351734310) (lf 155655)) (node (lf 1008911880453062800) (lf 119856431841296) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 59928551710789) (lf 9150485886046581620800) (lf 59928551710789) (lf 59928551710789)) (node (lf 15772246187) (lf 1004423677678944344) (lf 15772246187) (lf 15772246187))) (node (node (lf 24740957888517) (lf 3178861) (lf 8117540263416377835562) (lf 24740957888517)) (node (lf 133602810945683) (lf 864786790262095916) (lf 133602810945683) (lf 133602810945683)) (node (lf 51132995625029) (lf 136353267253326) (lf 51132995625029) (lf 51132995625029)) (node (lf 16309182643) (lf 972880879511109640) (lf 16309182643) (lf 16309182643))) (node (node (lf 5704491029) (lf 112155286667299) (lf 1062970465587003448) (lf 5704491029)) (node (lf 138001260044443) (lf 15033172012) (lf 138001260044443) (lf 138001260044443)) (node (lf 1117015867454570696) (lf 945860934504169484) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 1056887) (lf 93467883945996) (lf 1056887) (lf 1056887))) (node (node (lf 85837127663781805736230924) (lf 7084252365015470014480) (lf 7748542346939895201862) (lf 85837127663781805736230924)) (node (lf 1026932878448541828) (lf 1008905279020630068) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1153045214564941984) (lf 1826872) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3178773) (lf 1098959680723795988) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1409359877) (lf 3359055) (lf 13153894438) (lf 1409359877)) (node (lf 58827026554891) (lf 7600842270470639566876) (lf 58827026554891) (lf 58827026554891)) (node (lf 130305886871693) (lf 8265123235300205346880) (lf 130305886871693) (lf 130305886871693)) (node (lf 1080994218402152652) (lf 990868890009567240) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 918820095555379332) (lf 3277173) (lf 7969876243231931924530) (lf 918820095555379332)) (node (lf 33538930286613) (lf 837769590141796396) (lf 33538930286613) (lf 33538930286613)) (node (lf 102762089264516544363790356) (lf 9150593984532266614870) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 136355885498548) (lf 1098987168514752520) (lf 136355885498548) (lf 136355885498548))) (node (node (lf 5838659603) (lf 878304193998700596) (lf 111063291478076) (lf 5838659603)) (node (lf 33538661785629) (lf 864786791604420654) (lf 33538661785629) (lf 33538661785629)) (node (lf 8191345281055680184474) (lf 12819005460) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2056383) (lf 76972793724940) (lf 2056383) (lf 2056383))) (node (node (lf 121508719730829) (lf 1116971880478507024) (lf 120959835799626) (lf 121508719730829)) (node (lf 127007486173319) (lf 9150449851752004452406) (lf 127007486173319) (lf 127007486173319)) (node (lf 1925315) (lf 1062954528037240892) (lf 1925315) (lf 1925315)) (node (lf 3490079) (lf 1098959680723943444) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13355901063) (lf 3490135) (lf 1098993765584617510) (lf 13355901063)) (node (lf 1351112876580225036) (lf 9150422815860589019164) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 131405532717255) (lf 1008916274136907848) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040943823) (lf 311304) (lf 16040943823) (lf 16040943823))) (node (node (lf 1187857) (lf 3506559) (lf 972880879511109688) (lf 1187857)) (node (lf 65424633258007) (lf 927847081589604396) (lf 65424633258007) (lf 65424633258007)) (node (lf 135804116066455) (lf 122606955347976) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577781975) (lf 1098999263142838280) (lf 16577781975) (lf 16577781975))) (node (node (lf 10330428900450144256008) (lf 1080971125435793466) (lf 9003074060844199149628) (lf 10330428900450144256008)) (node (lf 1564847) (lf 9150593962542034059310) (lf 1564847) (lf 1564847)) (node (lf 105180088500219139439820828) (lf 122606955462698) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 17249018049) (lf 882782499758440460) (lf 17249018049) (lf 17249018049))) (node (node (lf 86441664369572614215221262) (lf 8855256889685120040976) (lf 14764802140) (lf 86441664369572614215221262)) (node (lf 57729259970569) (lf 8855401025763917086774) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892455) (lf 1004421477447696454) (lf 1892455) (lf 1892455)) (node (lf 3506477) (lf 108861583835156) (lf 3506477) (lf 3506477)))) (node (node (node (lf 11476770955) (lf 3440993) (lf 7231970447087142141994) (lf 11476770955)) (node (lf 1974465) (lf 8265060165114212745244) (lf 1974465) (lf 1974465)) (node (lf 63228026183699) (lf 981896874993287244) (lf 63228026183699) (lf 63228026183699)) (node (lf 140753663541484) (lf 945853783786012680) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 10134659219) (lf 107212853051420) (lf 990902974870536248) (lf 10134659219)) (node (lf 8120705081) (lf 1117004865827602476) (lf 8120705081) (lf 8120705081)) (node (lf 6510288981) (lf 134155384815624) (lf 6510288981) (lf 6510288981)) (node (lf 140754200477940) (lf 8707529812508821061644) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 14698111123) (lf 123158389325908) (lf 134153572876356) (lf 14698111123)) (node (lf 1630403) (lf 7379562419573154644020) (lf 1630403) (lf 1630403)) (node (lf 778319) (lf 860290894866645042) (lf 778319) (lf 778319)) (node (lf 3178761) (lf 134149814779916) (lf 3178761) (lf 3178761))) (node (node (lf 270365) (lf 109960827043856) (lf 1062968266563846232) (lf 270365)) (node (lf 99740291233317385788735498) (lf 109963645616186) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13282196226605860028488) (lf 14967079004) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3522871) (lf 9002956945263654748180) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1138821) (lf 3162439) (lf 458790) (lf 1138821)) (node (lf 1482885) (lf 131951059927056) (lf 1482885) (lf 1482885)) (node (lf 59928551710733) (lf 927847081992372288) (lf 59928551710733) (lf 59928551710733)) (node (lf 62129722712109) (lf 129755190755432) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 81000834017453136196747268) (lf 3309933) (lf 9003074050948594499626) (lf 81000834017453136196747268)) (node (lf 837769598330101906) (lf 1116988373152940076) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 46734814781461) (lf 14362001492) (lf 46734814781461) (lf 46734814781461)) (node (lf 66528306045013) (lf 891820483057057800) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 99516339626117) (lf 117653516083244) (lf 1099008059235991608) (lf 99516339626117)) (node (lf 9224227824150619963546) (lf 6715425586424339398702) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 67626072694811) (lf 105012756545548) (lf 67626072694811) (lf 67626072694811)) (node (lf 1007727) (lf 7231925394598193938444) (lf 1007727) (lf 1007727))) (node (node (lf 103914386186381) (lf 8264843985735028801552) (lf 13288407110) (lf 103914386186381)) (node (lf 98531217821735768226848834) (lf 123157382692916) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 942181) (lf 12818645048) (lf 942181) (lf 942181)) (node (lf 3424537) (lf 93468420816916) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4630683653) (lf 3490127) (lf 13288128550) (lf 4630683653)) (node (lf 129205167055019) (lf 7084360458003596869660) (lf 129205167055019) (lf 129205167055019)) (node (lf 130306960629901) (lf 123158187999296) (lf 130306960629901) (lf 130306960629901)) (node (lf 1957999) (lf 765693303332175880) (lf 1957999) (lf 1957999))) (node (node (lf 3154255887) (lf 3277175) (lf 115460666966066) (lf 3154255887)) (node (lf 12685058227) (lf 963870381587218476) (lf 12685058227) (lf 12685058227)) (node (lf 65426915254343) (lf 9150593986731289870426) (lf 65426915254343) (lf 65426915254343)) (node (lf 8121147479) (lf 14496235528) (lf 8121147479) (lf 8121147479))) (node (node (lf 12282159239) (lf 13087703092) (lf 12617318460) (lf 12282159239)) (node (lf 106115557138589) (lf 105564793733166) (lf 106115557138589) (lf 106115557138589)) (node (lf 1810525) (lf 1004423673115541524) (lf 1810525) (lf 1810525)) (node (lf 1958111) (lf 7305757406889440149516) (lf 1958111) (lf 1958111))) (node (node (lf 8117414157133615939724) (lf 95667175669776) (lf 8707854105766852788298) (lf 8117414157133615939724)) (node (lf 8486430125394151096454) (lf 8265042165009354391606) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315726437) (lf 13154115652) (lf 7315726437) (lf 7315726437)) (node (lf 3260711) (lf 846758100785922068) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4899086345) (lf 3277145) (lf 1099008059235991590) (lf 4899086345)) (node (lf 1351139265865949196) (lf 864776895999770652) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 1071978770998050958) (lf 8265105225299742343240) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16040714415) (lf 801734195516096520) (lf 16040714415) (lf 16040714415))) (node (node (lf 1224996691971784716) (lf 878297594512916496) (lf 1098981670956531768) (lf 1224996691971784716)) (node (lf 104465887019158) (lf 1116998268757737516) (lf 104465887019158) (lf 104465887019158)) (node (lf 9076798002144061472918) (lf 105015977410568) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2039929) (lf 666609713215078412) (lf 2039929) (lf 2039929))) (node (node (lf 1269787) (lf 109964249694280) (lf 8117459212916736180292) (lf 1269787)) (node (lf 96718788228421268288241696) (lf 136351119769646) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 123709890977949) (lf 1004413778987139114) (lf 123709890977949) (lf 123709890977949)) (node (lf 1157561459784024256) (lf 7748524300655548481548) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 1564833) (lf 9150422809263519252496) (lf 16375513192) (lf 1564833)) (node (lf 13490503876) (lf 123157516910646) (lf 13490503876) (lf 13490503876)) (node (lf 6912794663) (lf 1004421477716131914) (lf 6912794663) (lf 6912794663)) (node (lf 3457327) (lf 111060607123476) (lf 3457327) (lf 3457327)))) (node (node (node (lf 11476885643) (lf 3539297) (lf 9002857878166480322602) (lf 11476885643)) (node (lf 1466419) (lf 1008892084881096732) (lf 1466419) (lf 1466419)) (node (lf 133605361377491) (lf 123158993305676) (lf 133605361377491) (lf 133605361377491)) (node (lf 7986896947) (lf 1098976173398310920) (lf 7986896947) (lf 7986896947))) (node (node (lf 12013723795) (lf 900827138327379996) (lf 14764703800) (lf 12013723795)) (node (lf 33539064422427) (lf 13825065004) (lf 33539064422427) (lf 33539064422427)) (node (lf 6510288969) (lf 860285394758287372) (lf 6510288969) (lf 6510288969)) (node (lf 140754200461528) (lf 76969572352012) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 8043618171440365453450) (lf 1080981571400237142) (lf 8707809066472044118084) (lf 8043618171440365453450)) (node (lf 46734412161093) (lf 8265006135112823734324) (lf 46734412161093) (lf 46734412161093)) (node (lf 1827023) (lf 1004418177570586674) (lf 1827023) (lf 1827023)) (node (lf 3326217) (lf 972854492306014220) (lf 3326217) (lf 3326217))) (node (node (lf 270353) (lf 927820693713305616) (lf 1098999263142936668) (lf 270353)) (node (lf 129207314784459) (lf 12482936890) (lf 129207314784459) (lf 129207314784459)) (node (lf 7315742763) (lf 15838576735) (lf 7315742763) (lf 7315742763)) (node (lf 3506491) (lf 9002983966861419020308) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1204359) (lf 3342663) (lf 882808885621522470) (lf 1204359)) (node (lf 56628540203047) (lf 864776894657429532) (lf 56628540203047) (lf 56628540203047)) (node (lf 59929625468941) (lf 963875879145603136) (lf 59929625468941) (lf 59929625468941)) (node (lf 110016382146554406048989228) (lf 76968364179464) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 86321394720901) (lf 3441009) (lf 7231970451485188653106) (lf 86321394720901)) (node (lf 1089973376620322962) (lf 900818886352863276) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 51133264076821) (lf 14630469716) (lf 51133264076821) (lf 51133264076821)) (node (lf 13724918087124272185396) (lf 990899676335603720) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 98966046916740) (lf 1597484) (lf 882808888037507132) (lf 98966046916740)) (node (lf 35738222026797) (lf 819750795330633774) (lf 35738222026797) (lf 35738222026797)) (node (lf 138003542139091) (lf 1099000914021089292) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105595) (lf 8707664920497642422284) (lf 2105595) (lf 2105595))) (node (node (lf 103914654638229) (lf 810727101253910544) (lf 8707809067571555745862) (lf 103914654638229)) (node (lf 118211393167559) (lf 9150422830154240180278) (lf 118211393167559) (lf 118211393167559)) (node (lf 1892581) (lf 134155384815672) (lf 1892581) (lf 1892581)) (node (lf 3391773) (lf 97866467393556) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1220741) (lf 3277139) (lf 945866977925742630) (lf 1220741)) (node (lf 128655344124075) (lf 98966515908636) (lf 128655344124075) (lf 128655344124075)) (node (lf 1062970472097464460) (lf 8043699260418551283784) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7584210991) (lf 891794094777597960) (lf 7584210991) (lf 7584210991))) (node (node (lf 9731956871) (lf 3506553) (lf 134152364916786) (lf 9731956871)) (node (lf 16443154611) (lf 864793387331960876) (lf 16443154611) (lf 16443154611)) (node (lf 103367511432038939215052822) (lf 131956428636256) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7986667575) (lf 16375513096) (lf 7986667575) (lf 7986667575))) (node (node (lf 1543675913) (lf 107214598209590) (lf 9002956967253887303740) (lf 1543675913)) (node (lf 105565801316508) (lf 109962840309806) (lf 105565801316508) (lf 105565801316508)) (node (lf 51133398294605) (lf 122608700391462) (lf 51133398294605) (lf 51133398294605)) (node (lf 8658034801) (lf 8707709956493916209164) (lf 8658034801) (lf 8658034801))) (node (node (lf 270359) (lf 7527082309176361648144) (lf 120960372670546) (lf 270359)) (node (lf 48933166964805) (lf 9150503894947532996662) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315693637) (lf 1004421477313478724) (lf 7315693637) (lf 7315693637)) (node (lf 3195179) (lf 7453367392674450538516) (lf 3195179) (lf 3195179)))) (node (node (node (lf 2885787659) (lf 3490139) (lf 801734199140040746) (lf 2885787659)) (node (lf 11745452175) (lf 105563585773596) (lf 11745452175) (lf 11745452175)) (node (lf 50033618231379) (lf 8855446071655795523656) (lf 50033618231379) (lf 50033618231379)) (node (lf 70926084186217) (lf 972870983906312200) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 10805715085) (lf 927848735286345744) (lf 972885277557686328) (lf 10805715085)) (node (lf 3825655861) (lf 963880277192015916) (lf 3825655861) (lf 3825655861)) (node (lf 66526426882133) (lf 122609103093768) (lf 66526426882133) (lf 66526426882133)) (node (lf 66528306077753) (lf 7231790286609372577804) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 6107144219) (lf 13422362659) (lf 8117477227315245695044) (lf 6107144219)) (node (lf 17248559293) (lf 819754093865517108) (lf 17248559293) (lf 17248559293)) (node (lf 1008927827197264028) (lf 945860936517435434) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3219847) (lf 8117477196528920117260) (lf 3219847) (lf 3219847))) (node (node (lf 1564827) (lf 8265006115321614434320) (lf 9002984000946279481426) (lf 1564827)) (node (lf 1663051) (lf 7379562422871689527354) (lf 1663051) (lf 1663051)) (node (lf 66528037642343) (lf 14094426194) (lf 66528037642343) (lf 66528037642343)) (node (lf 3195187) (lf 118757188632596) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1155085) (lf 3309923) (lf 111062083518506) (lf 1155085)) (node (lf 92487031319406406334308386) (lf 8265105201110486532124) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 981902380672499858) (lf 1008919572671791182) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577896691) (lf 115454224302088) (lf 16577896691) (lf 16577896691))) (node (node (lf 14161436819) (lf 1008913529384468508) (lf 972892974139195448) (lf 14161436819)) (node (lf 94905178124558541550600218) (lf 136347495596076) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 123709622509769) (lf 860290892316508172) (lf 123709622509769) (lf 123709622509769)) (node (lf 8255135803) (lf 9395552268) (lf 8255135803) (lf 8255135803))) (node (node (lf 51129237020685) (lf 1117015865977405536) (lf 8707836088069808390212) (lf 51129237020685)) (node (lf 97926681115941660810297348) (lf 7527172400960118521908) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 106390194929471084095537184) (lf 1099000916571226162) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3326221) (lf 1062926485121990668) (lf 3326221) (lf 3326221))) (node (node (lf 6509830161) (lf 963849490866536464) (lf 6509830161) (lf 6509830161)) (node (lf 129206509461643) (lf 123157785346106) (lf 129206509461643) (lf 129206509461643)) (node (lf 16040960235) (lf 16375513183) (lf 16040960235) (lf 16040960235)) (node (lf 3408193) (lf 1062930883168501780) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1597587) (lf 3260747) (lf 972880879511109670) (lf 1597587)) (node (lf 1400875) (lf 1080949679992438812) (lf 1400875) (lf 1400875)) (node (lf 130305886871749) (lf 12885590080) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057873101) (lf 891789696731021320) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 702640716170477700) (lf 3539313) (lf 8117414167024857743410) (lf 702640716170477700)) (node (lf 64325255864371) (lf 981883680853491756) (lf 64325255864371) (lf 64325255864371)) (node (lf 64327672045637) (lf 1117024657037197396) (lf 64327672045637) (lf 64327672045637)) (node (lf 136905641320629) (lf 13288128520) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 188435) (lf 900827139535339566) (lf 108864268189756) (lf 188435)) (node (lf 33539064438813) (lf 9150422825756193669166) (lf 33539064438813) (lf 33539064438813)) (node (lf 138003407855819) (lf 105013293023252) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105535) (lf 909804095509299212) (lf 2105535) (lf 2105535))) (node (node (lf 121508719763613) (lf 918813493921415184) (lf 1098987168515031110) (lf 121508719763613)) (node (lf 118210990497927) (lf 7600923349557583544374) (lf 118210990497927) (lf 118210990497927)) (node (lf 1925351) (lf 945860937725395004) (lf 1925351) (lf 1925351)) (node (lf 3359007) (lf 882786895388934164) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4764803079) (lf 3359063) (lf 852006) (lf 4764803079)) (node (lf 33538124898317) (lf 100066027552796) (lf 33538124898317) (lf 33538124898317)) (node (lf 61028197556295) (lf 927851480038883400) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175194347) (lf 81370839941128) (lf 16175194347) (lf 16175194347))) (node (node (lf 11745222791) (lf 3416479) (lf 891816085010481208) (lf 11745222791)) (node (lf 16443154581) (lf 1116994970222805036) (lf 16443154581) (lf 16443154581)) (node (lf 135804250415303) (lf 122604941836296) (lf 135804250415303) (lf 135804250415303)) (node (lf 16712130775) (lf 118754235842568) (lf 16712130775) (lf 16712130775))) (node (node (lf 5972860937) (lf 13087719478) (lf 990895279094595644) (lf 5972860937)) (node (lf 516143) (lf 9150512897748741242926) (lf 516143) (lf 516143)) (node (lf 53332555767837) (lf 122610311200806) (lf 53332555767837) (lf 53332555767837)) (node (lf 8657969217) (lf 107761535320076) (lf 8657969217) (lf 8657969217))) (node (node (lf 221199) (lf 98965710602256) (lf 120960775323736) (lf 221199)) (node (lf 48933166964745) (lf 1080963973643927606) (lf 48933166964745) (lf 48933166964745)) (node (lf 1941733) (lf 1062972120760156228) (lf 1941733) (lf 1941733)) (node (lf 3375405) (lf 8117450179329202356244) (lf 3375405) (lf 3375405)))) (node (node (node (lf 5033385995) (lf 3293533) (lf 972870983906426922) (lf 5033385995)) (node (lf 1433745) (lf 9150485866255372320796) (lf 1433745) (lf 1433745)) (node (lf 50033483997203) (lf 131954818023496) (lf 50033483997203) (lf 50033483997203)) (node (lf 1657395039200723048) (lf 97860293378056) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 3422724115) (lf 1080971122617221136) (lf 1098986069003108408) (lf 3422724115)) (node (lf 8120639543) (lf 112155823800364) (lf 8120639543) (lf 8120639543)) (node (lf 66526426882121) (lf 12818645000) (lf 66526426882121) (lf 66526426882121)) (node (lf 113643749955258445145505848) (lf 7748299120674179547148) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10537361547) (lf 963883583041880142) (lf 118760409858116) (lf 10537361547)) (node (lf 581699) (lf 8855256909476329340980) (lf 581699) (lf 581699)) (node (lf 123160135041180) (lf 105014769811498) (lf 123160135041180) (lf 123160135041180)) (node (lf 3293443) (lf 118756651761676) (lf 3293443) (lf 3293443))) (node (node (lf 1826967) (lf 7527172381168909221904) (lf 1062964968028962898) (lf 1826967)) (node (lf 99740291233317385855918146) (lf 9150449853951027707962) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 13282196226605860044900) (lf 14496292952) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3326259) (lf 134150351650836) (lf 3326259) (lf 3326259)))) (node (node (node (lf 24740957888523) (lf 3228009) (lf 11409358890) (lf 24740957888523)) (node (lf 100617462112403) (lf 9150666010240467468316) (lf 100617462112403) (lf 100617462112403)) (node (lf 51133264076883) (lf 8855419053356566134862) (lf 51133264076883) (lf 51133264076883)) (node (lf 16577880275) (lf 134148203675656) (lf 16577880275) (lf 16577880275))) (node (node (lf 3556941843) (lf 107214597963820) (lf 118754235842616) (lf 3556941843)) (node (lf 103916399583387) (lf 14362001452) (lf 103916399583387) (lf 103916399583387)) (node (lf 1117015867454570696) (lf 1004411577950584844) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 16846250171) (lf 1062926485121449996) (lf 16846250171) (lf 16846250171))) (node (node (lf 85837127537679366701088780) (lf 16644595832) (lf 9003002007648207601732) (lf 85837127537679366701088780)) (node (lf 1026932878649893058) (lf 109963242962996) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 123709890961569) (lf 122609103093816) (lf 123709890961569) (lf 123709890961569)) (node (lf 3457297) (lf 9932423188) (lf 3457297) (lf 3457297))) (node (node (lf 15100813469) (lf 9664364560) (lf 15100813469) (lf 15100813469)) (node (lf 8634058123378647646346) (lf 7527172407557188288576) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16040943819) (lf 115461539561554) (lf 16040943819) (lf 16040943819)) (node (lf 3522881) (lf 882798990016725030) (lf 3522881) (lf 3522881)))))))
set_option maxRecDepth 524288 in
private def p34722 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xdde1ae8376a5f315843a08576a5eb1d04273853f020e4ba494992f4a05340a4241849d09323eea814d029092212347de50299fc212948b4447986d611e27c0d2f91f02129481452f9892212347be52f7864a14fc97052f583d60c640aa8180a5e712448b552f1894a12448b641b78e721594977845710a2214c46188bf10c6210495a81b709691e7639c84e50a7e4ba40f6886f030220043ce52e183f24b82977c15b0dee115c288528d81024a340bf52ed845e0c2a2bdc5610af54bae320863f0b5522ce45a88b2a5d315840f6853f0aed38f69748e3d02f205ec70a4e3d9c7a05d471352e99c66386c0bb8e889eb7101c20a8f5aa5cf3f148bc848522e14b967fa917f091e477223cc68708f1291e55f8a55148e0c5c510502d8ada1b1c1ce84ce9f0f3e1c823848f205911e607b8478a5c73ccc76a848f1e594b862b087410aee49ec1a852d586d2181c2d54abfa5aa2b3c18c8abea4af00d492b430d86860c323dec7f30f790e1e20e8386a5bf00ec1c352dd81da11ea96dc56d0ad2140a96cc297004208b40b4830ea5af15ac2b6847484f3083413c52d5863e0c945ef52d386d603b423c52d186d611e2441c8830edb21843b652078e5a1cac90352cf815e0952187c343061d4b360b081aea597181c039823aa29b170c15b821496e72dcc52c4f8b8b66178a7b9c64d0c9216aa1b9c35d06e529661058057045116263a4858893bf277c52c808115a53d5e7ab9175078245323dac2430f693d5e1e383bb2335313e2798c4e9dc3138c26e84e118b13b4e7708145027e3b4a770cf23027a3b8279ecf3d1eae3d142038f729eaf3cf47ab84051e913d661e385b306ed3d5e2058f3d9eb23d5c2088f3c96e748cc3b84b619ca23e2c09f905e96a32e9c5b98b5105ce2d825b9c2db05be2dca964c03702214b1e39087170dd94b161a186790cfa0c42961c40d081245f2960c02d25794afe105806104514af62db83788f6b10542db85ef06ba082c02b802d04521ed41bc480b90c2202a352c5c30d491e264308788a57700cc10a4ec78b761a923c5c80d0fe61e2a75cceb91d8e123474b52b98b3e168438152b781f60b0295ac4e50aed113e2b480b9089d4ace1a0874d040a0d62958c565104e20b4461889b0ef2211406781b7096d4abe3a68586a55b18dc19f80af04a54aae2b0873d0af14aa62da861aa54b1d3495247d591761f52953cb070c2631ba952c569040a1622951c0b901b14a8695091650b724742950c5b50b6e459a164c33d05914a7e3b48804a4f30ce493c529d80520dd294dc367008a030c1d95299a2be10547af47cb91861f2a94bc1cf03c2036294ac5610af205fc949c8650f2f22fc3cb523ba476209a053c5ff0ca1028e051800f014d4a4603483fca5134a448b2928922a94a469488409080e3d92948d1ab082a3d52947ce911d6a101c754528d837e033a945c1570a254a2620784071e7d48fe2b780c3247d4a1e03483fea50b3a4475a84151c414a0e941916508263d92941c411082e3cfa940cf61239210548b0527f8bf6189a93ec56103f249e42bc927b8ffa21ae436886aa4f307e41a952778062490c01052758dee056c17a527386861bfc31f873283671a1c07b8292836306c40e481b2a4cf1654933861aa4e30a9425280df021549be2e7804307251da645e8768a4db00c40d081108ddf1a4462646eb8dde1c64375526b834e0292934c4170c35499e44388bb10e14996251869aa4c717bc1218616a4c3027c0c4819503c5497e1ba861b24b7201c445c8ad11151ed692d87b48ebb1d74453869aa4bb1b2c09982d29033206492dc8bb100549662dc802f094a0de292bc42b070d495624880e10215494e3658133099949460f681c70aee1e7c4618862a49f00d41c1524d8dbe22de3c8886d116d22c62fe85ab003a08ea08dc33d02461ac416586df0fc2230c45841158236004408a524b80ce027a30ec5690b1118661b4924a8b1b18742c68618a497181c03983fca4933e7415e8fa6a48f1bfc18552458222006c92180d7013d490e07480e703c549063ea88bb114548d62f187aba46a1eaa91fc64f089d0e061b283808f6715bc22747658eca1eca91ec7b1102b218440a5229a4521ed291dc8c3112948e645d8818901f0d941c347538ea6203a91bc80f246b22ec43d522786ca489a919c8bb0f6948c600d8118906f1d7441b522f88520e1a43ec5e30eaf1d5c43e47db8eba1f6a408c75710210e161b28384a45b186c915c819245322ec44347ad917a1eb2913c5c1070d208607581188ec31d8441047b78f5a22f43db52258e6e1b72911c8bb0f551f660128f628f731f6445687b8a44317342f1521f81a64876434877f91361dfa316c12d02620082314c62d0b3218a290dc12f0256008290cc0af01a1485e2b583e9089d0d4619c83508d5b020406546a78d5a166c3534ba785ca0b8416b8ba6a42b1044758521381d6484633e8292a41f072c0e981aea41b1c7438d836706d2114a905d20b21d21054868520b881e102486e52098b621b5c3495207831a06640f15205a40a481c84982a321e9481e154829b216d481684d90c3053e44ca901c1cd03aa06ba900c49f090e43f2750c3b9078e0f0c75051ff8e3e1c5c0b0830ca3fb03ac01085a9052947de01a91f6a3f700c408c51f98902124c7f151f788420e1a8fac1f9069d) (ReplayFast.packedGroup 6 0x33a9cbc61b11231ddc44853958d861cca9c9c3d9272318f4221538f8d021cca9c6c63d04a54b360fe92cca717090c32e5389806e08529c3c7fd270b21ac2bd53838ec21e929c0c6ff061d4dfe057863725054df605780cea6f71d242c353798bfa08da9bbc36f22a94dd62e08384a6e7088417b5371908612da9b7c04f01a14c7e0fc931ea5df4bbc32e48898eae22229b6c3d708854dae0409360a6d300d41c053678f1e1df29b2c04f09de034c9b1d21d0af54d860578221019e4ab49afc7cb0ef14d7637b83d90a254d6e90d82d4a6b302cc22253578e0214b29aac10702954c8e0f6808125564c8c43481bf0efe033a9a9c6b7025212da98ec63526394d4605884450782197a9a7c59b05254d361a8932b019d0a3637d8165051a0c423ccc7990f1e052a9a5c16d0a554d260ad86f705ed4d1e14482cea68b191433353438b7a0dfa9a0d32b06a14cfe0ff85530b0d4cf60b1852aa677075406c533986ae1d3a99bc2030b0d4c8e0f69322a66b0fa491f533387d24cc60b687010a5519861cb844c8cb71984384865aa65f07ac996c73f06a14cae3c087fca6530d4412793278f8a1fea992c74106a14c8e9559293a526060a990c86b0fa14c7e3a0835124f615e298ec0b108854c6e3bf80d0a633224c32f531780d2029298ac63507161112989c7ff113d4bbe967857aa5db1e443fe52e78af24b3e435889ca5871e0c06852c1904e1de295ec83710114ad695592afa43a034294ec80b0f494a5603580730f65487e0fb8085243e15e2946c75f0f494a2e0e38874a507033c32e87838f06227a940c6430ccd49f61cb84cea4e302c406852698fe221ba932c0f70d0e0a52922c031248949860f4928ca4bf00c493052518ac249428fac35d24bd06de35781b69eb307b494a48c9a0524b9a463c7392569046e16f811a918b16d493248c38b6a49a2460c33924f922fe94192808d5b07a435648bd8ac64bba45dc34725d922d620792c2915f105496048ad80523d621c3c369070d229e19f92ce914315a4957489b86ba4af244cc35d253921b62b1928a90c300bc9384275841a09d21a9c33906a5094e19f82528453082c114422b841608aa1f3c36107cd215e0fa92188af315842bc438f86be0e3a1c9c35f07250b2e19e82ca843b082410e421b8412086a10cc2090431095619f825487c70d841f1427b841a09ea13bc20d04ed200619c91f4869f0ce41a7434d86720d321a5c33906950dd61ae837486e30d741b8437986ba0de2235c36308d50e461af8390872b0d7c1ca446986c611a2289c5630a25110e2b384428f3f20043cf40e5900203923ffc8010ffd1fc640087f08fcf20043f347d390021f4a3e4c8010f911e4e40087928f0720043c141c790da071a3cdc86d0f3520be436882e8fe721b442b478190da1e023c8c86d0f21002e3f9800a8eef1fcc3bb476f8fe61dba3efc7f30fbd1d7e430875e90bf218442f477590c21dd2449c89b113120b644d882c8f9f226c3e747c591361f1233ac8b50ce920f645a883c908722d44214853917e214a41dc8bf1075209645f88248fdb22fc3f647c1917e1f02439c8c310e51d8e461876290a3230c428483f918620fa413c8c3104d1fae46187ea8fc3230c3f046b991261ae243cc893114d2176449885c909f224c427485b915a216a40ec8ad10391dce4568772909b22f442647a991761ea23a8c8bb0ea120ce45d88328e2b232438a4877918a1c5243ac8c70e2921ce46087148d7322bc35c4675914219d22cac8750b2921c643985948f5321c42ca47a790f216523d2c8770b29071e3d381c68f471e940e3479f8f52071a3c2c7a3038d1d8e3cf81c681cb1e14072400b8ec6002a3afc75f00151d6e3ad800a8eb31d6400547558eaa002a3a8c75100154c4621d83fea61f00e440742f386760bca17ac33b05e90bde19d82f68a23158c28844b18aca12c225ac565096912ce2b284b2896f159425b44418ace1102222c56708890f861b083e087cb0d841f243df86c20f7a236c36308d915de2b085768ae715842b945758ac215d28fcc49b23f148be1b2922ea5f307e497c45898ad2162292bc36524ad4b7e1b292dea5bb0dac96e52ab83ee4aaa93cc74124f14afe2fa92bea50f0da4943525986ba496293ac33b24e94a461b49290a4df0d7c937524f86ca493a923c343248d096e1a3825a88a715bc22951f786d247da1c1c365070514962b5852486ff0d941bf440186d210021fdc36907f50fe61b483f8889b15bc226444b8ade112a228c56f08a10b461a282d085ab0d1416a447586d611d2188c34306210c2e1a1830a86130d0c184447d86d611f223bc36b08ed0ec61b383b089a315b426844cf8ada133a266c56d09990b3e1a282ce85a70d1416943b386ce0eca1d7c367075d0eae1b383aa875b0d9c1d643fd86d20ff21ffc36907fd11ee1b5847a899315b426444cb8ada132a1acc34106b116162b485848a5b15ac29645298ad614a2293c56b0a4d14ae2b5852a8b0715a42c145818ad216022c3c5690b0d4b5e1b592d6a4a715b4929525d868a4972986c1a502294c2e0a5930990ce1e3e45a878e8f431e840e35307805e0dda423c86d108d1f8e45a87e2a60b1a641bb8f87901622a27c0cf811f0d4c0e8118ffd04863bc2980c25725ff01ac11c52fd8f1222a2917c5bd245d4bee05f80bb0041)) (q (ReplayFast.packedGroup 6 0xa44669c0110c1b166c10a422791461a5210bcd8319a60abc14c8227157e36f46b4947d1a76082410b8cfb1b663494a3a83630cd652ec6a488a30bde1ea42e68dba842f0a6469d820906ba085c6968ce90cd61234a3a8d190d3617bc45187a90b9a34c210bc35d0e3e0a641a2872d0c1a37fc3358d0128ea1b9c6af8da5048252ec68388a3161a085c16e8ab49a0f0d141a38341165e0b6c58e460d8e3e0a6469d82090e5a173436b86e70c1a19ac6838d9f28ea355c1208b0c8c1b12941ae8699114622a445287a910161d5c92c860d0bbd334e55f8df4844f2afc1138df4957f0d0c1a28dc0844f36f46b4947d06861c7c39683410d16334c1138d331a22380401784a501c219ac6c882ab1b120abc6d386e7157e383a6c4c343068a4fec14842279b7a35a41138d8919e536f61a18345056a4faa6c4c3430682362415783309b13073c0eb8cf703521a2c1a1871f0e5a0d0468786e71af71b5c5234227a8de16fca3e94131aa235ec68f8d89005e129433580e106ba34ec1048d8f199a1734456803d1006488c3a887a9044e086a55fc6d7157e1a6497e810a9af751ac14c8de90dae35ec6968cc10cd6123401483c7260935ee09e8cd899a736f42df94131a4a35ec09e8cd29ad335a42d885b91b7535a61a183451ad216cc7088dc18cfa0adc1484d6984de35a415b8dc0a987004400d80a0a983005405054bf8022006c05254bd85be0b9c5d054bb89220896335869a842f34ec1048343068a0d045548ab7042e08943d4549f8b36527aa5cc6d70d31230e2f788c2a96f142c1f254b580a2220c2f054618e621c7ca3054b38b961782a58c67b25a1266616d8998a95f2e6c16f8c06a95b00a41bb929f00a152ae06f8d1ea95320543d254a7900a1d5c16f8f8aa94b0b7c1738aa8a947170c15f8214a943167c315482d905a211245bc8b70295527e2d2862aa93b16ec351549b90f21a62a4ccb511b05525e36b8b92a92b003400b8116a8db1b3c3534d6986860d146e0946d1ad1524e02b808ca923181c039823ca91f4f4c2f1548d8bea0f8a9c2d48d176d1f969c287e4a91b0b6c16f8c0aa917159c05981c6a91320443aa54878d9e14221c7c5cb071d521618c8beea907170492b47918fca1e440a54b1585be2c52a40c42d101d51fe33d86a2a8fb0d0c1a2947b81ee1a1c14b5479806a203a1c1c42d070551de61882df174951d61a1834728c951ce38f872d0dcd51c656782db156551be1a1834726f151b633e8290a8d716fc95d546980ae023aa33c34306820cc2a32c06704690dfe2de842906fd0e4e1e085cb007e0e4aa31c3b90b963e2aa30c66728bf0d1c1a0826ca8bb12e4969545b8ce6038c235545981da045a5a9cb5305b62d9aa2bc66d0d31515690e9438a86f138ca1b47e18fc21fd2a29c73f269b07d49a6545188e613429c7c685271d513e3a49336a89b1c64267539181664e42a25c06d00c610d29f8c1f701624fc42bd5449813607ec0d7483f8d5e04940f9814b0f1a20fc25b944787120f3aa22c16d0e0214a2a21c0b5016e0082a1fc745287d4cae99583529143081445054418a660f648d3543f83fe1612a1ec2030c3950ee3a09438a74b07dc9d2543983ee15eaa1bc1250d5e12d2a1ad21b004209fc16954338c6a197293bc06724ed50c629c8c9ca5274a4c2bb42cb85be048c35882caa85f4a9c65b4ee19dc2442c36c91f29dc31b5436d910e9917138c2758c8a989f3b846278ca6a85313bca14542d960614d4511542b82661342a14c4dd09e231428d7c6af0db92abe0918125155d455e79e88b522ae10548d740f181ea03c40f154278c262c32a12c5410a6629e2a11c4ef09ce312aa10c161065a06a2a0fc34302c2078aa0ec54f0b0d506e0b0830ea83307ec04d80b701b10fbe0b183ef0a55505e027939ea78708e432393c2a82b193c0618450a8270ad49c45411832e490aa07c2f7281b50341a8532583f2088418b86f702b64c9417b940d8fda1fdaa05c06728114f3e9e78374a81317f411c540783f24c92a02c67d0d514d2e9ee816d26960c3a9edc6f727b54e664399398a80748740675401a736033a9ffc03d04394ff6027814ca7f7166c95d53f98c0a08ea9fbc10503ce06029fac14d0f221f923ccc799030d4fce09582cea7e3110c9f7c82d10d14fb62df8624a7d703ac14753e98266133a9f3c0b1015e2cfa9f2c36b06d2149a9edc221255a4f6c17b53e384424ab29eec3f102d614aa9b8c3e927b920ae35b937110554f863cf8830a7bf4b0406853dd8e2e1c6c29581d50f654f6e3f687cc8f0b1e3c3c253d9807a173494653d78062027a9eac1d50a554f4e3ab8870a707111422185cb27060f929e8c15905e91eee114803d0ebe1eea9e7c5e3279b1d5c40253cb83fe4dea9e4d13d1f5a129488a53c7864a4e9a9e2c78f0ff20d4a9e1c6070f654f062e983b0a77f0e6c22653bd8f2e060a9ddc16d06194ee62cc85a50d514d2e11c82350c0e4d2a9dbc409224d4ed61348628a76716fc10a53b19086219a9d7c1c906b105fe083817ea75b48749be53ab90a621929d4c1ff0aa64dea9d3c35103061e6c3fe53a58162033a9d1c83f10c615ea3adc121023e09e43ed875aa74305740af8020a73f048c0a6539d82c606ba9cdc77f0f4520a64298828a733225432e538b8c6e02bc43188690f961dfc44992ad2716) (q (ReplayFast.packedGroup 6 0x358c01689138786090c2f791f49163542ca80952500ee37b4392856903a207642b5951f2a36100c668829905760ad418781af1162355410582430bde244c6d08dfd1ade0bb45f849138b5e0d8c33592a9111a499c43c954709121a6a458cd631c0a36a46bb867301c61e9a3eec5cd0fb9223ea928d548eeb15a42b58d388bbb1774402472f878e2262232cd2b08ca542c66b8c951a561cbc66388b100b254043ba846519aa10546718ded0b5e15a42b58d391b99119664a8d2b0e5e331c3ba803719c622c4a808ded111e0d8402c85ed1a8236d4a5184648f4f0bb4a6f44659bda554c2d7871d0ada1cac2b58dc30cd635f437386d715fa2c0448984650f4e002c01e8d369a8337b46638c951a561cbc458840f00b2338c2d785690ad60f1c44c8d39901a1ddc6a0488f8b5e34e46d58415078e226440287571afe3e2c36786db2aa91dd667188b11bda372c01b85c5101e100c2d785690ad601642f6861b111e1dd46a0d54f011d338e0128cdc916322c40128ce29163338c6e98d4f1bda01641b088b08c1b183414948b19bc200dc6c98d410412045c06d80eb0ebe35d43d888b09c0716cc6ea4de1807a35026a7c2bf1b2637b438e872b1c261b9c36b8e132a02380c96d8e0909062bda663c72f198e37c269ec3c7294d331e1228d2b198e3674673c2bb19a317149c44cc79a563254397824500ee331a539ca73010227f2663c5690ad6367421a95268fbb22242f0472f9a563254a978d4f25f237b4a9795512a021c940ec872b0fba00dca7b85bf29f2528ca0982991b9a1a2418688031012201491188790eae1cbc6cb8d771a86339c458c2c529891cbe38e872b0dce37b4a9795512a021cbc96d8de08e5f37b439788b1078e3e2c2c885cd0d32123469e48b199a208fc663472f9bda1cbc2b6872b0ade17f4458823b0b8e175400a85e3076a0eb2a9fc5cd0bc153f62b4856b29f91f76a9795011b560d8402c8db50b7e504c6b5953f1a6e335410680e30fba00f43af4d4f992a34aca978ded25f2353caa8c5b30b625526a858dc2a5f300b40128cd49a9f325469595492a5e540497c88030faa54fc6a784091b95353e64a8d2b25f220343bb95490e4a15a40ec856b29ee0c346a7954f82e215626c5ce050dae362a6a7c08f28d2014c02c8d4f2a8b17f411d553f9b6a35ac071867329f20a646be8279058a34da97cc5690ad64be42018554a5f354bc6f68db11bab0dd46e7c3c719b9373697c8dcf1b9a12346ea4dcf9bda1c742b4856d0e5610246e783750dca0ed428052f9aa56372a6e7c40925f20dd4aa58dcea5f310241e183749bf707e43a0835324f64be26e7cdb71b9e382c6fd848d2a554e6e9cd80d088cf1d4423387a8992b34aca808ddb2a8a379c64a84891bf13256aa28de71b96142ca9f871d0e5615ac3738c94aa7f379caa28dcb2a0253ec2b4856d0ad654fc7058e0508fe553aa9fcded0daa37ec244953e9bc33784aa88e0aaaab4b6c6e74d398b9a34e29f0d3e10885554e2e68d36aa6b54d4045487d90fa22926f0c6d51bc1554636d8d96aa9f142c64884db191155360758294aa9715a42b683b50a0d55262df9412aa8f173469f5545aa1634aaaa1c5fd0c495506967865caa7f142c2b4856b192215b464484dd1bc137062858dc08bbb1d5c2ee553d8b8654ee15e8214aa7319f407582b9052954de21194f28ab710bc2ad55358ed60142a99c0430b9e0e42a40c0350b7a5202645c4f11915000620385ed106a20dc40e880907ca000444d55318ad215ac21585548ebb1d7440454a18b2e5282a97c4292a5b16f4987552b88120de2461c243118554a62d2847caa4f06942ab55258ad615bca91c0730c0e1002a90c67d0529547e20e951aaa3b005404f551b8ad615bc1fd83f9001e166440755198b864aeaa8bc2f9066154562b6856b0ade0eac1d6859f002a1002a89c41306f154460758116a5fb4bf434d550f8cfa1aaaa86c0b32719542e01b94a2909b2134402550981c219ac946476b8ee61daaa83c73f0c6a07d498cd31906a55416967865ea6334c643fd550390f22202a80c56d0ad653fa964c0eb25914b5e33d92d6a9ff03b423b54fd834a1562a7dc6cf25b553e62df9388a9ef16fca7ac2bb271153ce2b5856f0bf60fe2a78c3c7197d53be31494ed8c4a17ec21954eb8e0205b418754e98e861bb2a73c37129cb4f342f054e381e24b4299dc1c926755386021821aa96f016420694b6a9bf09ec3dc8a5888db164c23646718ce219cc17a54dd8b4a08eaa6dc7290ccd536617c823aa9af17f431554d58bf60ff2a69c60707fd534602c840f0119533e2aa81630abd53362aa855f2997058c29654c98a121afc28054c78b9a00f410d53fb85f20a5292ac0590bda4fea3c4c2ad297605d4454878924a929662f7824314b153162e693fea8fb172c1e085e2a8571eb43aa53fb881e0f8a9f5c07100e60c3a9d3c6cb28554c161ea83aaa45b01642f6840f245a0f8a707c09b0c5138060f593a69bff0b146c84dc181c619cc2364dbb8b761aaa004c00904f536ce2dd8d9f884e36262fd862a97e32fc45fb8535149135a613d87df0f4d355e39d8d498dba22e43ff83529a671cec1a9405b8822226a020c20900b601040054d2d8062349607681129a331664688c5a50d45341e2c8827899f71d443c3421786860d1410b8ce9851e) (ReplayFast.packedGroup 6 0xa41e3803d298e1c7638e80509b9b07ec0d44dcba9ca0dd26e3c0df197d370e03782389b834b5ca714dbf83de4d926dcc5ff262136de2db91f49b6b16c4a5c4549890e152226ac53109a936c615694ba8f1316d43c44dab83de505a6d4c701269506de26d81b6994f13ac6534d0583ee341266bc53519ad325626d8c949b4316ec3124d9d805a54aa6cbc02d2a25364e19f948a9b1b14d4a184d8b89e2508a6bfc0b3272535f60ad935c9aef07d49be48c78ac2231a6bac12f05a935c636194509adf07fca0e43ef8aa20fba45dc6ff117522b61ae88ac90031d044004d6b8b9617348174d638662357619b816106211cbe2d9872e9ab714541ff4119806e069415d81189ab30fb405e844c9aab1b2c9f44d4f8d620b226a6c54f2795352e0b185289a8f07fc2c14d3f8df234fa6a1c047075935060e981cb035534fe0b1846f0aa214a269cc5ff080134de2a8847a9a6b01140f1444181621102697cd2b18b613a464e4d2b89de139c6264d23893e12947f84d219a56348469183c122c534866908e909a5734ac6908e8e9a574524691c3c70776463a690ceb307723a7a68ed38f052915be2b780b903c5346e0f8814a99ab136c66a4549880a142c6e08549106b216c41a4d179a2e041c0828b6c9a2f28bc0848a4e994f139c26c8ca69a2718d405887fd0ff61e04417889326a20342685c6470b5534262a683e926e2161c0e481cd0a561c8c3d94d05815e500c9554cff83da1d049e348c18e82230267ec0b10c6a111267cc2050e9a161267ac0710a3a0ffa678c067047533b60fd809b254533ae0fe835899af055c66b44d589aa22f49d5857499c707b40c04cd783da060a66ac739235d33463ff9278998f171496f4cbf8cda09e264ac73903e64e8ca1b4bf1862606a25adc59f046d2d662dd9542960316ec76385a50c4911b6285846d296d244e2e2803b1225223e1da83848e57068408a471da4461d9a2b5c031022d156e01e85e30f56086a2abc067047112b63b78816870716f401a838288cb00d41c241dfa7a617820e8cd2b03be07442b4856b0346156c0e881df034615a42b585572a1637b40ef81d108ca12b420195010e3a376c3358df88e3b373c6fc95011b0e376c2468371101221e490444ad885636c2232c5af0b6654c46df41df83a211946758ded03be1c743958cf505aa33b444786e71a2e12b436b8cff111e345ca808d09006e2c045e082c519e203ac15a8119172606941548cf8960312342418cfd1a161714489c3cb0709223ea808d090ada15ac15f94fd242633e4678829b058a2d6c5ac845716ad12b667a8ded2a02342438e872b0dce345c36b8913095a223a489d5011a1215b46468483111f4b6c685469383420cda0e8c88f006e1a4c2328ded0e3a1caca5186e703a238346c686d71b1a077c39582d51a7e2f541628d710e4b03ac15a934f2825074638e872b006e528c3738ded03be074415d93890b5a166c2e282d50e4a344c68b8cfd19da32fc20894f10b9a226467a86d7294e2f52392c72503b2068419b833504ca4f5c925801b05260c420e8c71d0e5600dca5186e71bda15a40e895011b0e244c6c58cb90a62328a489cded1bf21b5c2448ca283a3074438e8359006e528c2b58cb3185254046c582e71b2e122464b48b185c2052c976834e911f34bc4478d350e3a37b439588b1122614c469086e70dae328a489cd351bda1c74395856b1a421b9c36b8cb2916334d46f6871d0ad21cac69086e70dae32e2447c46519d600cc69787250ad207440ec856b2a32453415e8d1d061a06b46918bf105da346c03382350eeb097c925469388ca34ac3ba82bf0d251dd6a7b8ded0e4a1c740e881d90e563414a3582b51b3a37e46c3830d06b21b9c36b8bfd161a0c5c61a4693a8d63412232c4652a4a1a4ca79841f1a564be46aa856b0ade17ec200805329e6107c20195371bda379c6d894f71c06367440687770ee91ed600d800f02251dd611f817b011d1a4e6958df108ca22c46d88465111e37b46f885af005a105423288b10f6a244ca8095250d262c0464a87751ab13256a92866b2a161dd46b14b01aa021c940ec8db50cd619cc6e18d6b29fa0c3ca9c46939b6254943ba8d5b29f61a4a3bac415005a16bc6ea824300ae105401687748d2716bc349950b1ac522be9e68f8a8d2754046ac835d091a22bc40488790d251ed64588ded0b5e549458087b51aba352c1ae95011ab2121c4578809100a21e43ab8c950cd61a4a64ad5251bda33547c59463076a54546a647b5916237b4a808c952a9237b44589501192a33542d78cc719a219a4a858e05090e19cc3da8d7705d603ac15a829499ab37b42e6950b1a85334620a835d0bde090c1059266998f542c7064c958bde082c2d78cc706ba3254aa38dfd091a19ac94e88ae998f17bc121820b0b5e36d4aa98cd11b712c064588ded0b5e549458095012a16331c6a58db52aa636e46e1820b048617bc668c363082e19ac9334cc78d9e5494aa58cc71ac61b5c6a34cc78bde090c20a802d0b5e47d2580d5251bda2c0436a8d5b1b6e381c64ac35d093e230c92d88ae960354946f68b011ab636dc7058243005a105415f8c95076a0ee4a8a8dc6992b1b3c64a86690d492c066f686db1b1a37b4a92950b160132562f7820b0b5e0d741ba8803100e1ea444585d70c2d2c0620b85af1b86)))) (q (q (ReplayFast.packedGroup 6 0x455c45a841708264562af8d5bb1d2957be021821cabdb0e5c268431d863a295aaf5c54f267957a685e90cd080e4302af3c73b185d14ee29d8543192d261e0f881e7130d579687886d521e9578e87691c50dae4702af0c8690af5577e0fc857aab37066c10349db81ee11ea4d9c9b305c20b944ed49b397260b9c4d953d384fa566c18649c9a7a618721cac0430729270e4e482e705be270a4e4c9db05b62722aeec69113fd576e4ca8323137d57660e48586abaf0e94024559983fe18726c5cd8b2b3213cc2758c46abab457c8e184072349574e1cd8048aba30b945b355b79d5e56dc87655cfa1ea3e8415690c2ab9b1424876434f8e760d3a655ccab09e2138c65255cb89720f3aae4c5d10765571e1cb8502ab8b10247e155c38172113205bc0b7009151de5e89476ab833abc8c583c1238156fe60282e718b950d66ba9434a22f445c1e183c91d01445e88b83c51d1556f689d9115078e3a1a621c4eb09c6310aaddc4e109e613a464655b99d5e457c1e391c0ab6f04f47eb55b59aaa313aad9c01b0529529e39e94a6986330c45b855b18ba20eaaad7c015001a486c02454299f9e3f742038fb8989f50a46275557a94a555aad6c31506462922818c5cd206156ae0f38a50aae316dc70145a38b4655c2ad4c5ff07f91a9633e86a4ab4f019403181e2ab4b00d404f55a3808a0eba7abc6af07163d5c25b46018c0208e2ad0c06f03c5567e1578310ab3b0624052559b83a60b4aacccd8b193613a462c5597878e3892acac031014a006c0895593945e1a44527559189e213ac60d558f82b6364aac6c157038d562e29a815724a12c3e16f8b0eab13180411b5587908e1ff2ac2c6131705560e0f39354a4d307b40aa94fd24d20bcaac0c033249537f619682851bf955fe14286888f3b041c3ce53a382461ac49d1557d85ae2aa2abdc82f0ff955e624890ea8ca316842d28650aaef159c6be86f710ed22de09186b1116d55d61708b92aae70dac1b393a712214eee14293ba9b870c2c6e1830ca41755cc9058b04aae713ac9058af4aae3169c328556f89fa50f2ab6c5f70c4920b64169314a94f079c2bb886710ca1e3c3cb94a7029521de42988769a17192c685556b850a0c32984d309029155a6009801d0149559e16d8ab4a203440486b84151e4555962ed91aeaac700c4089556185020b42aafc71b0e521a7c37344c9899a132409883ae95572b0c16d8aaaa94b0dac1b384c8a8e35294a38555d89f61bb2aadc191014946be16e8e04992b139c0928c95235e1244904555989de2bd2aabc62d099d55560b1847aaaa703140f155518a7a2ba26a7c4cf1a9e1322aa7d2d10a59552e6308c4d0d222dfa6bfcc730d222e0a414cd7d105235faaa4c1550f2e338aaa3d0f121c20ee48694a9585ce0b9454a48b7916e1b72a9cc2f9046d54de39c857aaa63020c50c552b8036005c062458989ee1622a93d30b0ae9549683f83c720e1381e2698d54825304a425a4a13aa4a381c5095525820a041c54e44ad807e0e4c2568050aa3f3d8c36b8f66a7df4fbc67e551d9c423d8c1e38f3eaa371c6c39486e6a5f34be4a5b551588ae12d29e6d3cd18ae13cc65a4bd185ce0b6c5e84d4f825a11ea3b4c1231a9d1d5602887690ea9544e295852502ce4b423f2c7390fc9540635784b68fcb07cc3f254fd8e7a15eaa7dc123029553ce39e85729eaf070422247e5859613c43f24e959eae3a52a59c03f1c2652caa78d2430269539635882df0dbd482e27384f115ed1e163c2814a8adf02e42b74a9385c20b6c549456f80ca01a42b793e908993c7e9058f291e36101c78f43958b9e0e52a71c16d02ca11eaa70c47b0999537e09982d4a97713e43765079891a41e2a5ccec923020eec8ce54b78b9e53829e9c1cb099d4d2e0e5861ca0eb41c483a83bb1ca9046e279811a877f0efc8c74afda6962bf28d8d1b11eee10248c0418781e64f4a0c2c185036a061aa53c1bd0301528e2968558995732d426e8caa98772ffc1738c3a9763301416d8bb0a917522c16f82e51361522e4e482d71725518ea288b9305be2d7aa28c2e505ae2f42618c2e518614fee15993faa863442c73e83c721b94c460329310a847069c218489f8c2630f23e4c7c9113d326664c8c9f09ce32d2a0ecc2d09ce3072a0bc16d06214936358924d1b553a8601e8e028f571eac2f047e18e7607c43f04bc7824a048c5e34c9989e213ac64c4e959d7e3a8474a4ea79d4e3b2c1dc8e9ca7d3011c26083b0a7a70bec14a53cd89de13c462e53c783e613c435881230e7215ec43393a38f1e1f8c4598d4f02960a9436e53939f82348c7fc53658f5608729aec6b102464a2a9a8c73903e613c42bd534f801a54729a5c4f109c62bea57ecb0509ba2bf2988c18f013d4be63d8881524dd4b7e20784429d1f07e474752db80ca063c05252d795b60b9c56147e185961f841a7529f95ee0b9c56452138e361ca435086e6a4134c2c2bd51f5871612da8d9c0eb052545460d380a29d8f0f041e391509d1f1d049c388009c27220c0284e0d8dae47aa088c1111c17006c04f479983ce1e62704c0f108f9381e0848a1a9c0b1ac436f4e038052014494f88989bfb05841864df9884a4a426f8c80b0e5d37b656883151581379e03380a09bc333ec0854ddb8d222c326ead185236610247bd4dd3861e506c0b480a49b9f) (ReplayFast.packedGroup 6 0x5b1e2fd85aaad8b20441c756c3805a0f8440c8374ad83198c39945f5856a5442030c5670ac601842fa83e6ad7f0aac6da485987be2164b5756bd8e86199ab5dc6bf0dc95ae600b81128b1b09142c656b7884e5ad603480a0ad6712e423a56b189ee4a921f0c5670ac60f82b57c5630ac21512b56c1711a4911a62b185650cd611a241ac5630aca19ac24496ad106a11a2b56c5630ac212242a256ab8ac61594246866b11364af423456a980c601a43d943df8ace158c2f683de871f159c2b2838e87c301641f056a782ee151ab52c3e110b348e442c56a3885a028ab50c7490b015a7e3a49280ad3b00e42de841f101d5a6e0d1931680bb48cc02e822902b21d42b4cc67304f10f962f683e4ad2f00940284d3d8b9a200c69e922327fd5a5601d85c504294ec6a7e93b1096d4a563219295281118562da86149eaf02cc7ab5693868a1b04399524d89e64932a72c4f329c9534e03994d2ad231afc3735531810a54c29fcc30127f15a3e4b5897f0d2224ba7f9cff31f8610147e9568d8d0619fc39946c38d861ccc34184d0ad1719e433b8732ad13170c3555687821a043c97d568583ea0c5c1a85683861a03e438086fb08e94e1e3a081f9270d5a0635e86bb0b554ff61a981c10ff21e3c9fe4dab83ea0b6c9e28daaa9935324373567f8bfa33c2995c7472ced440e0fa932aa1ef43dc881848d21ad59f61cb927d03b61142995d32b01a159ee09286af0e760d4c3fc878f108622cc68d943709221b72a80c12509c65402b3cc26d2cb3030c3279658acef0cbc67553fd83de4ff2976d2ed2c1559d639e9438ace70e5ca0a56718e22197a6c9c2e724f1143e31e833f0ac61fe43fe87f51086364c439850f096959be35f84ceacdb0af4a8c566b8b72218433692fcacd30cb4a0d56678e8a13f42c056638b3e1694b315665821e02740d8566388f6005c1d756618bf61002b2fc3ab2b6259762e98732966718d431b8b32acb716f41c248978b8a0e1226fc4df112d4786243849f23c1596691f92cb04b5595e24190f8acab01141d656538c6e4e42b1dc1f506a158460fa873f1a260d429c8c7372c213d5e31e93912c76095244bc6350e6e176c32f8897113a210c7ab5651a656033a7abc82f1ead34462dd8d110c49593e1b483650b4e16743128430ac9b19ec23a4ff99ff2460ab25c5531a8d592656e964796fe0c8460455f78c6a57da9a0d34101a559160589452ac87241401056418b2e167c312563f87560ec402287b2870300e41c0563d8c060fe2b09c5f90c49503e39b9612836b0c5c110873f0c6e06d412981b9037e503a0dac7cd0f961fb43fa82f7036a4cb2b1dc82f0fa158e63a2861cac6f074c0ed8074abeb57d461756358e7a30ca6d8c5b51b611e260158788836f14c40db4d2d834634b2af3c7392bcd261e0f789868d4b0adc35252c9856a4b22ab0c6c52ac1537e36094de8ed30b7c3b453bb8e024eea9acc63d26b155be3a2956e9bfb1bec6fe53e18d96537a6b8c12d1ae10fbe37e83ee88cf0d8c2334d698ace4f8241fc20d1ad1136e26d883e8eb7048c3ad4ab9957253f2b19d0f31e421054869563184864172b17c7390aed58b692d8370a61307cc984562b88263c82653c1a32b2932366538c8b191a326aaacd55915a958a657a84dd15e14c5e2129316a31f17fc1fc43b7876e45241de9162876f0f0c1db918eac4f2324814849b09023f9a42dd2cb0865201e2a2885b100d3d562028f54ac4b3ccc2468f38aa8312447a04ff9a3c2123c7fc54f38e7a5504a794bc5824604945e252e78e7a4b9c32e5313a626582aadec4e109d22bc26dbc4151b6d549e0f99526a22f445cade55f7a6264cb270fce1f077238a28cfc3c70776467a989d3132bed5236030948cac47121424b91dc9577127424a84831fc5286e5648a1b06322aeab10c49f090e3af2b0fc03d0e3956ee021928c9f473e7c7d3848d1f455496a9284a5091e43f2a92d0df09224352733c66b0cda399a721d5251c6a38ec2468e42aa4b5494252848f1d79549674e91eb89223a4a8f1c66d0d35475622b81071fa946168698e75078e43c28b7d5251ca940be741912f078e4442769ced31c41029e22380a697af2f5c8bb9185090645ba5ebcbd7090212648f14bd7a3d612348ea49db8d0e276a046c5ef0486015c9cb808c949700fc01e902e943328645258ac3063e2f5a628d5bb18a156ae25c850098cf07c4ad54ab98e7a5412521c53518cd286650c832506322ae250cca19062e290ab0ec20f004122de16f88b6947b0b9c51e52ef8e7a4bbab0dc1550f3958662788ae6ab2307c4173960aa83b5644a0e55ab83e656aa840cf65226208fc840561781e211da55ecabd143e0c5c52252ef8c264bbab0ac2212a19584ea7e85db2a0958462ed865eac1f080c06c4c519886312c26c8c50abe70b9caf9560d9fc612347df4f99858a3e62b05c73f06a55826a7992cfa59e196ab03c1f102912f2e16d8bcaa70f4e1c93c560587763d42b01c73d25dd05fe0f3817eac0307e4affc7410af649eca0355fd827e3e72646c4dd19192af619283191579352639d86b105b63522afdc0930132486aafcc1cb03b603625f4cbe904422ce2afbc73f0cb90f361b38365079957d65fb831914f928f616d8a3cabe70b6c5e64b9785b62e5a8acc2db17a9455e2dd94049e7b102487248b59e7a)) (q (ReplayFast.packedGroup 6 0x1364270894e879b134c1e6496592ce259426984e9079a25424bbd1370902446a4b4c0831a09259e4b384d32f120d9c1b584cb294a072c38c89690c3a25da4b4c4e712d1259e278934b09d6259a9a5c4d3294a1c641b3836b2696132aaa9c63712c109ae13595529c03020470041d983b21ccabdbcf691e854afe36082d08faf0b14b4c87d70f5a57ba3dcc0e305da09ec3dc92beaf6b05841845787af0e59d2bd9c00b10460f9abd7c36506ce3a54bd7483b84fa0b44167872110755ec669e872eaf5f0f344ad57ad8b3a004c10a525b8b6e090c30b925b113157be2e795ee9fdf3fbc24791d6af570af4a8581b0af5324fc9d38970af4f0d9c1b283ceaf4b243405988faaf470cf419f891aaf4309944a5579f8c6e4bbabcec36706d2570ab13c4d32c4d5e6e0fb80ceaf331d0c373540383ee500c2bc57978aa65daaab4d56925115e561b383692edd5e4e0fb92e691b723449d388daa6bb25f44a4896312ea25fc49f86350e6e0cec0ad856701621bdc0f7935caf23101c8d3578f84ba252abc6c6352c055e2e058863506761bdc0ad935caf131afca52578790d21dfc9d25785848a4e92bc1d3a9003a0d940098369013e10cabc0c54f2ee9503e276940eaeff1afc27c94a4aefb1544bba577b8c9e0d9c1b480c308a55de60e981cb035946561b3836b1fe20ee48ca848f1f913fc68ec848f1fe15dde8e99173091a4792bbac16327c95dce29b8974aee30f048a7576f8c86112abb6d35f2a195dae9d4964e92d313c426e976b12d21afc4b2576b89a61374a528964addf09f4b77415d82ba04340d6576983fa0cbc0d657678dc61d3abb2c7330a3e5632bb1c6a10dd54a4e0aa8541063e02249495761a2be47142528fd6aebf3f7c24791bc9ba310542048dd0aebb01c420045f78bee17e4399575bab4e554abacc32513295d5e38b8688aeab14542ac4abd957a30cab0cd61915c55d4e07b9252aea3101c8724b718e8a56625afcb5f05b60b5c5b8574f8e521c6c37643f7817a0fda706ce0d23cd5d363a39708ae970b5c58d53c9a7925d2c7d484991f655d2e24d849d22355d2686a848321bd2d7e5af82e117495d1e7e284951f7d5d1615e96889ed35bd47b4848d1ee15d0e2e182bf0d555d0611c82352e7f1814186573d857a1a9ab7cd6f91ec55cee35f84ccae7300bc1ba5737817202d41fe572f86ce0e74096972eae6b18ac2fd8f3cae67018c3d957318cda09eab97c4cd08e616aab96c02d234b16cc2e68dca845308a48d2572bae523fbc15d913cae530afc15e8fac845310247af400985da002411443f787ee1ecab93d26524b95c9632195c8a87b1d1427c943caa6f07dca9b57238cda0a7cb7648af878e22bc39757218a2a276a8a3d10f228e3caab8fc6ff062154c620a83e521492676a98899cae3b180c28d83feac7b01cc3038238ab1b5a3423d55078a3658f2915c2eb0665186e2e086aa87cb100c66341eb8a2a11ea03cc0b103d60ce42b3960b2a0e1ff4ac687fb11261ff441787810e7e07d4a198635016216bc22180cf0bda020403c861b24560f929a0c1f5064a02049a0532f86324cbaad6c2db262548a6120861b24524afa9cfc5990b4a1aaa520c2db273d0c7651b95ad063a2902b8dcb6516ea0c5c552571997320c5c55a571788564c3a6cbc49f1b2d4e5614c9518a6db1ff4417863501624db405887fd0ff61e0444980cf286601dc30584368adb15b49ca5715a71e0a5a311c59b0c450bce0aa82f2ae27131c1d95711a486045a94ec673253915be18686fb0d55113e1018069089e1c6c398864b0ade50f2a9dc1fb035906e62dd953a819b03340dc80d2ace31cdc3fc87fb1166224cb3886dea7bf0cf4091879e9077074c18644a98aee12a441d8864a75707d405893df19f9144e2bc93ab0a2555ae27e92a48f931becab546598a5e2282124c2490f921962b87c5b3078e52b2b86c5970b421aaa967d2cf2555451e1219064a0df451c121906eae171d1c67555a1846a01acad057098d821bb2b83c4ef0af5541631b873d2a0a59d2b82c73d271659d29b5c1e926d5549628b84749f4754947d156fbadf63d9a6bfcd7f18d15c0e1739574a78b07c49e257018d961412b7fc40306ca5bc4944569981c65a62b7ec7df11095bee8b3841523a15be68b1841523995bde5ce82d716d153c6a7881e29e7b3c8479e90d2acc310ccb30843a97d72ba418b8beaadeb120424c8f6cade7184c6505427a84e32eab78c5a70b3a188ab77c6c105a509fe13f82cea8574e840d4421ba856086a047c02b02ea023a7c3c5ef0c3536d61b88f871b695bb62e682c50bc621ec91187d5043a001c13c48978076225aaddc2092b7549fe2de927ea4f759d493d960aadd7058c0ff854f0359214e383870508ae12d4288884190a62102b74c3470c9a1cca949c1ed2525059e0b58166adcf0adc18656c78dfa5b1c29556e58406160ab6dc44b2db61ecab71c105170d5b7e0b6935708f25b7ab70c16d2dbf1c0418656dd806a0e641c24bcb979630aab63c3690b765b1ab3ec71b0e3259f20b3c16700415b6e0ea84490a595b660fd92a2a49b0b7c92656d78732192c22856d58896113439481db09a14f56225844d0e464f529abc16d26ad1bf637c86fd0b555b4e05c8450ada300e41c256cf8ace158c63a56cd855e0852b65c033013d5b262fc85fb0a49) (q (ReplayFast.packedGroup 6 0x1a34b478949294a4d5c4ba85310fe2219c435884307b20f74093893f067a5f0c4b88351091a14348a4843f10e90d461b58369036e25249ab826b12ba25ac2d4859d0d4625fc8db978306a21562093c36b06d225249ab8975079a0d6c1b393a704fa25c422b9189096a42bc1c68127107d1fce4b585a90b3a1a8c0db836b0fe646f41b3836906d625244b193572daa25d422b89708fe71fcc4b581b712fe0f341b3836906d61a3c1ec894912c625ec9ab977b2f3a5e542258975124a23944be862f0a625c1468281f7245a4b9a3f9c7f312d609ac0db801f00260da41b5894912ba25c49ab979712ea044c8ea88f88fe70d9c1b4836b2daa258a1a8c36706d64e9c49f83cd0aa625ec1a881f32dfe0b7c98547f18e7215ca135c26b12d616a42ce836907b21a8c8d643d986ca0da41b59155091a468a135c1b706d20dac3f8826b2f2a25d41ec89628fe34d5c4a4463b8d620b7436e42f188ae46f2135c97d0b521674351826b12d6100c0db801d00260d9c1b4836b12924d5c2ae8975129e068c17889632b860282178c36906d60f648d68fcf0922468a135c96b080616a42ce86a32de209ac1788613122d09ae20197c904d623e22c4c36706d625149d3893085e30d941b591da84c737547ad915b081e3d2a0efc9232aa624820dbc26312fe0d9c1b5896b11f2077c9d3897105e22574bcb897b036e5df44ba42f186ce0dac0ef93a712e2098c47c897f12d609ac1788975117a115c42a8843286d0bc64b5826311f209ac1b3836b03be4e9c4b8856505e225fca52833b079a5e043f9897b12c61ce42b9886710c622cc439863d124a5e3c0fc873905ce3252135c52f2eea5dca0efc26311f225ac0ef897b2f0218ec4ae977304c623e40ef897b2f0225d44bf833b12d60bc449f826b12c618ec4ae83d903fe52941e6836506d235f442a88432f8625c43f8897d0b124ddc4ad47f186761cdcabb463b92fe0cec4b5826311f20bc449f81df12f65e044ba826b05d6154c9d4964f26ba2392135c563294a0f341b3836906d65decbca892512fa09ac39b8875108e5f0cb6a897083bf1fc413188f905e225fca52896b06760d9c1b485610e72077c4ba853106a2218c439862f0c76112c4b1463b8c7a2494bc78317122d077e4bf87390ae2158449f826311f20bc4a52896b11960cec1e6835b2eea1fcc29789630ae6219c43188b310e618f431a86390c762494bc782dd235e5ebc66a85090d1e1a341da81de8fe324fc13188f905e225fca52833b079a1fc4bc0977512f614bc2b087390fe6258c2b9886310de21cc3ff863d100224923f9c26311f20da41b594cb0e460d9c22547f1927e098c47c896b12fe25d43f9897b0fe214bc29b976b12b91fc64ba87f10e6e1cec4be978f27525e54492895d1052258a3f8c853124a09ac0ad856305e2529419d87150fe20bdc110891690a75294bbd978f12c60b7442987f50699214e2b182f1067621444398d7d0c6a25749d4897c8fe725d42b1893f04c623e4178897f294a25ac19d87390a620d44431886f10e61fcc3ff8801af1e0b7440047f384d624921a8c1f3118d0bc61b4836b0de21bdca65897484c71fccbc78925129625fc131897b03da0f3439c896b27ca15dc431886f0ffe0d44378836906d61bdc4ba852d03aa07243e5885306260bc41ac920d2a1a258a429c97f12d6098cb0d897a8fe7098c4bd92f512d50d460f687390ac2529419d887304d62494bc7831906a109ae31e863712c65e544be426392fe0cecab4896b27ca05540b882eb079a007c00e836706d615a43f982630e161cdc39d897d2f1e252cbca944f124a08144b1854d016605bc4ba826b12e24e9c49f82df2dfe079c083878484d70d041e68019003a214c08e826a8fe70da41b586f10dee25d42a6852484c725fc19d956912d64f94a52836706d20dac13189632ef65e54684892512fa5b544b689750c6e21dc4b8426392fe55a44b593e5294a0554945897d289e15344ba87f3124a5e3c131831911ca380448b47f38ace055419d836706d618f4059871510ea1fcc45e8971274e24fc0f393dea517159c4bf833b2ad225ac9f294a5079a0d9c1b586350e2a21d43c987f325162394b27854d12ea22f44b893a7127e0b7cb7f9582a517159c4bf94a5067618d40aa81e901625bfc94553e586d20dac29785390a7e25d44bd93e52f9714940e487170b0d5f264ae854312d555a64ae81712ad15f1e357887790ee22f2926c7370bb64932be2c1f12c1555de31a9576a75b07dca9b808527595f0e22b8128924718d431e89229e8b3d147b5848d1ee948de91b947caf070d941b5915d094a46f2a27d44f2f055efe08981072f7e5f067dc848d1fbd5efe1b58fd4a3b7476c8be848d23e15ef6499804f11a148260f99208923b0cec19f891c91e302c405788f12ef623a2bddc941009e234aa52c36706d61abca5257b984ce25f41a4978f124a0f34959826512f6245c472970583ee5c12bd4c1f7255d5e263a5967692db15942b1896cac9f513cb275569880616742d3836506d218acab4574986ce0dac49a93a712bd236e1b3836b11b55bfe1b3836b024a048cbd44cd58e720f341b3836b0dba3354a52c6b12f514d2e184830b03921c5c1ac50fd890a45aa4b3c47f1f752596ba48499090243f23dcc6730f710f361e68964929f0da4b7f43cd879a) (ReplayFast.packedGroup 6 0x18b2010c013004116ae00985aa91bf14d467f48dd84864012423c84708690dce016837291b71afc27d94e883b3075c0ec48d78a060f4a177c49505dd23560f9970691a71024b6141f983f249ea468c7412bbd233e2e99712919b1a0ca9248cb8b72365a13fc12b04fd232620f927e918310bc8a846478e8258d21fbc64707ed22f600992fa85b30b649d1475b841a1d6a256c3c10959225633d8dc090ef1274b11487189e6310a42bc0c12ba51f8616d87e090ab1cec8d7485385ca4f1a423c43b0aa21002420c15b27b520fe05c87b2905b02143099282905307fc2a988158e8a161a400c68f07f91fce16882cf0e321fc60e583588fa707f49ce47ad8a9a22823c6d25d0a051db60fa960a8de3154c901468f8a9a100231cc1db04b516a60fa95f68b4f210445e45a38c92096a2cec73b22050f6e0f984e70af509de390871906524ebc18641598cda0eec2e785b900520d7401e8209053e0b14af787b10f5e1eb440a876d10161f6c438953300a20dd465f82770c720f6c0588143027205646b44589861a0c242b4c6050aad049e31a81268a1b13ccab244b58dc21b8c39943dd8942123c87c43cd839a07541c391f703550ede35e85d4871740a446496271fdd0dae5be88c116cd0d9e1db8e9486cb399c73786731d790d462e795ba85df1264241916a83bf1254249847f22e106de29c853f196106d6798912d02ee3eaa093c73f2631034e99d81a8803f07c49768d1a803b16e41bb4013af4e004c1b283672a8e256a00cc6b72f85004e069836b0026049cab7836506ce09a469089548027034c093826512960b6c1b5979d2ade1d142b481b7003e006400e80130ca6077c4a0893304be168c48f96930de206d4b2141df81a6097c32980d3024e09944a582db06d65e74bbf87450ad20f342d181df0e1a1bc4b498939126a0d44092882d23e9077e069826512965e740db838b01a60dacbce81b7024e09944a581f105b65dfc0ef856703e20ce448088fb2f4a2444092931510621f4c3ff879f05de54320efd79d0ca6077c39f8925016606d42c493151062209c3e987ff112a543499682410cb90e2e4a18921036a24321b5c3cd01a606dc1b583dd03e609944a582db12620e2c47f436baf4e0f34bd7836706d64e9c28043dd81a624f416d97a087170c5caff4369ad221404375423d8a7e4c8a069d7a7036e049c00e85a706ce0da41b5823d2f1e0b6c06981392f7a4e9c130835b257e074c0ed826f0476096c391852d2f765e3c0f883cd2f5e0e2c46f873f119a0c5c46e940d24e90e2ebc781f106725dec00f8019003a004c027894d12aa12d42b380b10e7e071c3fe96852c85034ebc781f106725dec1b3836b0a1a034c46d838b0b125d249d383dc87175e3cbbd89451272257c130896f0e7e344cb42957281a71434bc7977b01a6234c4a1826107164eac4a340d38a1a5e3c0f883392ef6034c49a88d107bb02c41ee80d081a75dec093826106b6074c0e580d306ce235c1c58e9e81a70494bbd80d3104e16744b1931512f91676058896281a75e3c0f8977b079a1e343bc87f50292034406980fb016201dc4b0932f265a2fc4478450daf1e07c419c977b079a5ebc1b3836b128224cc46a894d274e159c0588951096a04949cd44b582b605544a988ef2f02140211ec127047a1b040db85a9003e4afc14a82b70dce10fe3a3874304d90bbe177932c847b00740db85a7047a16a400f836506ce0a5c49f843f11a6235446788cd044212d428682c51ffe0eec800450d86ca0d9c82a83bb20a510fe0db843f129624fc16b8127003e16a414b8013003a143448c891f2656013c474809f0b3a23ea286c1ef036e10fc4a5893f05ae048c093801f0b520a5c00e85a7047a004c286804f128224a499588ef013e241411080811e060b14775450d824e1d1c00e85a7047a247425a850d2cee249c11088fc8a1b0074009809f0a1a23b4480859d8102385c1628e188a1b02bc11088e702aa1434661939a8a1b02bc1628ccb273512d672782c51c8910fe0db891d05b624c4bde88d112360d4442b83dd83e2049c1e687790efe21a4a1d893d2efe24e42b281250ec6056c0aa893b2f0223aa0dbc1b705b624fc093838d2f590f663a284fd0dd90e3613e92be86a30d9c1b4891b015e02cc46895c3126906de093978f12961d1c1a8835904020e340db88e5015e24921c6c1270e8e0d640e5835a836f5e3c4a581270e8e0b8c0db8351256623ccbd18937024625ec1b5836926ae0f344ba958b04ce1cf44be435b8d820b521a8c94b06525eb2178c7630f2a05f2171c32b19d506de093894b06d60da49ab86cf003e0d94009836702265eb419492b3036e156447c81071fc63efc7e4848d25ca3fc48ca85b30b963e0c02185e310f6488c15b8f99043909ae36086e6836f06dc298853f11e906de47b853912e5049e09388f912d616a42ce86a3003e0d9400997be824f049c4bd826b2f2e2572093c1270ae225ac2d4859d0d4606dc4bf83cd06ce0da41b5894926ae25d429887f110ce22cc66a82f1125e0b64171893f12964e9cbdc89710656115c2ac91dc85e3049c4bf83cd12d60dac1b481b712924d5c4ba85310fe2219c4598cd50b521674351836706a224fc9d382f112e10d4616e894b06525ee2093c97f0e7215c43f9856712d606dc1e6836506ce0da41b586910d1e))))) (q (q (q (ReplayFast.packedGroup 6 0x49249fbd3f70942128c86f53f7a1b212948845249a4923e7c7e5c49f1f493ed624d849d092e45fa71bc5a7075d38d671a8fc11c7e0eec7e54e359c6a0f1c1dc8e369c6b38d41e08fb4a7cb1b2436285aaa7b71bf49e3c1670a554f06a6180a1026a3822301c6030e654c2698488d4a75f006c09a53ab8e660c446c986cc85ff0bfc0f153a3897e1b329bbc64911d637f411d4e339c664b9e0a292e6898f011c26351458bee189289dd3772746451436c913aa7471b5c36d913c96370b6c58d52fd8cda1a5289ccdad199e0f1c6d24ec7a3f244e42508fac82174bf40854ea5a9723b1c74d83b91d494e6e741939b225d4e863a18947273b23fc3734989811202144c4539b8782447a9c8d51f1e414e3e7b795971e854e3608688eea6ef433c86586d5218d4d7604a88f6a6b71b5c2d89722a6af17dc3155355879e13041ea534d861e1bfc5f846198c324a22996c0670b1208d298cc065013d4c562608134a61704f4746530785be2ea297dc5bf2a854bd6bac89dc9fdb051409e8feca5db04f47214e339c66050474352eb828a04f4b9452e7827a3eb296cce712bfa431a96ace57027a3e42961c29705814ad6032955aa523394c09e8f8ca4434884888528b85b62f4a93fc22f17e308445f8527b83aa07340d652778e421c5c373527398120c94530525f833a06440f15251983e0c9453a491980ce181c9658919080149161e094b2a4870b6c5ff5237840e078a917c5bb0c5548a62e69018a44344b42029126a43713041d64dcb8b66372a906c03d0b9a52d28face090141476ea7486eb0b7623fa386c0eb004112ce06b80d503c512c643388631086214425884b30e1a06f428849b99372041c0848984937326e4082898c96e72dcca4951d583aa076c07c4a4d947a2932587cb0f172546bebb69218a347059c294519580ea00828c4c6fd0a4945ae393852aa2b717f4a9c46e98e5a1c7c37444c98d7e13228a8cd930525452630184008a47148c0ec50af860e08ea6bec5ef24511e1e37e852a88db03840bb802b08da1e1c0854d5d91de008423e809302ce0fc403a4cd782d22ede0b28020898f131c9e049258b0616040e5944c90db0b6c1738bb69073084431547f191de03623efcd5d06151d6e49293508ce353ac4ed42f583f635f2081c27d06521fc2020c6f703da13c4b17886310a221b41b081570a2221943cb87eb10ce1f8c19d873919ae338c17b82f50ce24fdc02c810301fa1d6ca2d9251107201043ef82cb2d31415696a85fd0869414e4759029917a096a235c66b08d5401614c9694a00316c49104fffa7c211e26e3c5b9260d21861528dc68f171294430878b00393f9e266812d022d3f1616f8bae9f773ffc7e28fe7093e3eea7e2c48709123f127ffd60d1fe9256e4ad8dfa9fe313ac9aa4fef80de078a7f1c1fd02c20cac0d4489f95ba227c62f4fc98b7636ec9cf86770cf22534312492f8d7e55720e8c1d1125d169e0e885a6929b07444a644b583a212d27ccc1d12eb517de0e885f69f070744bb24f7383a256327adc1d129e13c0e0e897109dd70744ad04e6f83a25c52733c1d12dd1393e0e896168d8707443614d1d83a23472704c1d12b4d37e60e8968c9bab0744b454dc183a2597a6cbc1d12d25364e0e8938e9b0f0744a084d7d83a2507a476c1d111d903c60e880f09ad3074492f4d3583a249ca689c1d12485342e0e892448e67074439941e383a2078a67fc1d12d1a382266ed23f278533560e8892f075d21f62d8887d0d31256ea12895a99971d1427c96ba82e703740b9810a998758f49984c958cfa4fea621c5cf0f51302e33682c51b8e4904b5f41d19b0e337409e81d097e31f242d54b698aae166495d4b67807648ba532c01b047522b669e88ac94870a4c008821488db48e4419846c92ff496440187d50cda371c2dc925910120b7ca4d497d858a5a624bdc2d7174525d6a94840092e70a94b354971875a0eda4b7c599042925b6007801b022d22c60f888b092d714c458149698e721d04659932b1851258e434877f2f352586b818c0b05ca2da24afcc6f18d214c4636495d824a48224adc95b0a7e290a4adca650a62298a311c5a50c45255600694c092a7139497449518aa650fa4a7c0b1271904a635b81288fe309dc9e982d30e2e1fc24a6c6652d81252e30f86210b55252615e96e6928f1a8434f85aa928b13ac2738c828d3719b42da85ef0d36228c91987d50011250e91b839288d70384247846a836705b438094eb061a58f40d993569283094c3879372927f0ec4690493d8f02033a3b8c77128d122c609288b092773fa48fc8fbe92731d143d9844b039a187427e84f9076124de2a08968926b4d7c9be49338e9a4cfa498d62909ce136457d492f808e34d2494c16d0e02511423c830c924f02049a6492590de1ffc6c9492381820082490c1c10299247e0fb92b4923b1084948859923ed246e032959c923351146fc9356922f024c06c491183de013c486d2c32721179e01c94588bcb179c2c585e48b4f1744b2e40198b4e0062009c0132d8d1bf600986fc82cf004c0b34905802650aa480c013274123fe009968091fb004cb4348fb80264d6a47cc0132bf523de009961c91eb004cad748f3802650d2478c0131a1523be009944291db004c93b48eb80263dca474c01325d5239e00992d891cb004c90d462d8026) (ReplayFast.packedGroup 6 0x8eab3dc3612f65086e104821a9b6b16e46da525b8bde496a2b7c1610add56b631b95ac80bb082c02e44d789ae59eab41c1652d05143639f850c9c030c94700544b83aa07340d59698a533512c0624619880618628b9c19d08613fd694c91c29f7b5d44879449389263fd27dacfbd1f6a5d1a7ded17322f2128c7de468f8d1e10d27fac4991fe920060398800afbf44cc88884a51f555f768698fa1094a43d2b40d68108695f6eaf38c34afb3239416957d7a34e3d842049160a3fb00dc8fe5171891654948b857d5a5a614b2be9c2e5183957ce63082e7181130b6af98c2c92f725ec5aec2db05c22d72be8c2e116a5300e16d8bce975f2ebc16d8c02a1cf101c87357cf81e6078abe6c28506155f26a988f9aaf870a0c18457bf9bf24622b02c62d09994bce4749604a5cb4b94a7892f31f755ef631684b900915eee0788f72aaeb3ac48b083c7238d2a5654a9575159d5eb658282e715955e9e758813d1fb1010629a80408adb15b439957a59bda2a92ad7d7ad15a15566048809700412bee0b195ae85eb0cdc17a833089c31384bd244e9aab2139c2748ad886330c645604af3a70e2c12270d7a709c22bea287c1f10e760d4c092967b0d5e143c5794ff183ce3fc2bdcc10d021e0082ad7c1d703b20584ad757af83f6026c06c5449a892026c99d57ad8646288abd3c4ef2f4b2b6426e8ad6a45f17dc917562d86f60f3a30bc5b72c5a185ab45c9012d155e8e31f8641128e546abd0c59f0b4a1b3469a579d831e12cabcbc5a72ab95e5633392811a71362620f8d88aaa3554457c578f8e2e1c8c33357838b664832bc0c5b124195dfe74090bd027a3ea2bbec39d073e4f6a8b5c1d722d511b6245846caef70c149bc5775a752140abb9c1d300ea2392bb6cc37146d5dae4808f5aaea7024404b9752aecb09f4184575bad520ecabacc47907155d56380954eaea70d14472802103c603cc169574b847e430a82fd0c71e4608fc82f57498b765c4ab94c09b2ab74cecaad57279f924e72ac5c2931ac54a8e99d92972546562ab91cd13022523e647c95f8a52b4a54a049715802a0ecab89cdd50d455c469aa8502ae0f0e7428156ff8a060f522eec5b30bba0dc2363c6c70ba95bc62d5914f8d8e453ab15d62b21dd5ba62ac9660adcf0d0c0f156c7a05e09048b756c38e3e1cc433356c18a6229e2b5fc5cd0f565312b49d693201d536e38c94daad77167c1d9569986660cdc13e8310ad2700a4906568f9a26558ab46c2990d4d5a2e66b83329e0b3c141208f18ad0f165c2d086a2ad03100428e843aacd701a4212851d07f5597e06b84b303a2233aa57d3e10a094e163028236a0d34e14a578a569e0f41a412282411e0d394e72982431c3541a6798824320d1597686e8f1b0486416ab2dd05d1e42090c879435186be0d42b27c6050e65486e0e8921b03c541d693b96911b81418e83a8245047e418a83ad0cd0486416270fce1f20ea090c7525643855e505ab1ad0cd1e32105485e431da70a0c72a57c31714912fae5f58c0ca70b0c9418f8be0a64b01244804c3998120c5c5f34c3786420c9c52b4be38bf218aa598cc37166230e45ff932517c5303e1448330976752bc16d82e7176521b64369384964f2c9ca868c0eac5f07bc4c75629ac520a7c1558f96ac533f7cb13c29d216d38be0a081451c5d588e2fd87b28f23048c3c882caac3b00e4b2d559f8666567c19b4e9789463a5ab0bc2d71799583616f82e516b92c3e58782e52e95582e2618732ac0b18242d555ff80de08ea36fc7370dbd57f639c8cb6abf70c4437d94449feb3ed47fa491b8062246aafbc13d1fb9577e36588f2aba75d4c92e54b986861ccc69a94b8a483490446255b58e4256d217fc2ff1dd5571686986d722cd570e47f86e4a57b3e848758f2121ca11b4877446b9f4243ac87a90d324b24af423555bb8b764512ac1c6052b0556d630493e496332d1c16f8b18a82f1c04a0b55af8bee1c0a9e0c19b2781569e15783112b4305a40b288f6ab3b17542d555978e8e24baac6ce0901494ebe00a93aeab1707441d95583860208daabbcdf925a155ce1f687b292df08d411b800f12dd55a6b9392529ee33dbc36b8f70946b020451a55658e8e09aaaaec1d10761556e0fd81aaaaa7544c23a4f3ba7ca1cca70fcf3b1c3e0f1cb025539a6aa078a8bbd539079d3b067609177078e479aa9cc3d509f65722a94c4d32b693cee79d8f4707823872500c4e7140154962508fbaa9e33eec25292e496df03e4010497b92f62dbaa64c9d505b62712a60c5f929731bec2d550a798b6429c630456d8ada1b1c2d554b585be2d728bacb7f05ae2ed2853cb7f10a62ed2815d17921ae429c8ba935b205552cea6485089403136450054a5a60e30d28a7c39d0ba9452e1e383c12296454c244914e9f8b2ea40948c2498b33f1462c549b8066379a616cba305be30b2a49c5311851516e503853113fd513e2d889438dae250aa26c28d0622511637f85aaa8870d1c2d3929aa87f474436b91cc9fdb3fb472081411d8138367708e0c9f873fdc7e183c71c813b5e7728e15078e3b5aa1ac48f094a3db2a15cdf9284b03c49684ee99dae3ba42468ede973b3c8c36a8f2690db21b45ce4fd3ab8a3f4a76dced71dce101c76d4b9d85be2e72a0fc19f0afe081aa08c1a724955036a0a9522a7f7157cbaa8434a493)) (q (ReplayFast.packedGroup 6 0x5a6409a50ff938630b44b4877f294a21a446850e993ba0c5c4e85023938630b40fb8969243a15d259dd537186925a60fb937d274a2c941738b3e88d711ac13383d51676140c0198269014201a4bc780a3079e5b0c1ea80771a5e4f849aa84b9072e2d4443689c3185a3824a6581f7033a3ea49d294410efe25a4af04b3b87aa11ac59d85029f5352945dd82dd190d3a368a191191d1a44048114e819f5204f47404b3b879e0e24bc796c307aa00cc133826100ee34bc13493e126aa0e7c25c839716a2270c616983d309224040fb80951f3200840ce80f90862352c8a683d72f2a3eec39a857b10c621a4413877f08824df459d50e7a25e3a0c88890ff203511ae23596fea1a343a4868841121cd61660e880208c2f3fec86e82410bde185c8694ffba0c2416c7188ffab0af37ec56850dda216437480a8e319c624692235c26704c211aa874d0dd220e1014874446b876a09a432983d52d865e3c1e79355073e12e41cb984908d6526cc25941b17d661568658e71217a4034c29c029234911ae13480332d86612448084ab08064a6404a80211ad203e48a6846ab093081cc2458518cce0f3c0e89724a4b739c485e90cd1e32496c82c584fa7ee3e72985d4b90e42506a76aced526163b5409e8e52abd343cc86182451e4134beaf48d2eb09b3cb479a8ef1115a386ac25d6331f7a00ccb5a58499c125b2aaf4c4d307a943de87b80332c6943deaf496b52c69434686c840b21a13c6e86e90d9082e3c6a4b2c96521ed611e6fc8474b08b44f488a848d2269610eb3184c8b08343cc87784171e413ef67de90d2af77072c4824ad795ae136456a53459cea298e09f8fa093d327a40448085131927a6531808113d139f630287029be33ca486e910b202a37c473e4fb18e924d127c6c42f01453b567c68ed504863ec2229c4c708a54b9e1cf8048a0c7364c38142318462096a82fd7bb03c53e468318f9f093a437a7b7c1a101453bee9f282d49caf417c7c88e569a874f841d58d430ba60b52712ce251ede3d0c77d91018b6643fa7c8ced325ce04f411f8f909be3531c6e787b1010a37c287fcd3d1131435e3279840a0231afc1d84f2385a2131c1674e799cf243fc86b83c72202404487f8f232e5a435a83dc24320f56106061825ab07f4f840ed929b0d920b52c1ec031306604345edc095004108be1178bdab077133464658398e66169c36656b9801a5ae2c1bc3d1189d60d69f282d09c6300a40178e30a0c7126424d8fa69fff3ffca3d4f05a0c63c147945833aac61ed407480e709664f5ac18c3d51b1560be0ea825ab05b03bc14b582b82de0742c14c0670149609e1228ed2b04b5df496e5823855e0b42b2bcc9d09d632e234ec4952cad1a5e34e858f0d2d48eea19923b19f92e765ce8f2a9a17035468558218b9a22bac0fc94b2d796076bf68dbaad830964300562b91e220fa8fcc6372c0503ce079830e8e971d2c67550fd81de0a5272bce251d0e08fc72b5077ac56434a7dac8f108952ede185830d045a2eda4b3c1b72d8124ee02c9076892f47e449d849712cd24ee8fc90fd12753b1e76391148927124c7da5813876e251ac04c43b086a146c8a457ed8b4a5fb2a42d485183d5fcec0983b0afaf53ac2ac55a98a623152423c8472fe55216a428a749eab199c94095a8929f07c44a74a6792b60c945334c27afae3d54c044c2191d6096a5edc8bd0b452e8e2a9850280332e8c6138c2100322f6a53bc4d914ed606e31b8635144d469e8db907d234e1ee48585819ae4a199a7a0c4831e81444e24c84832225605e9288af8991f327426e8c8eb02b1cf464e5813a572169aae4c64f2b915f8ea69923e9eab104c7aa57cd8cca1884b894c6387320fac2d54b398c3e1c0c4a649eb83a65f324a7c3531bf61fd43e589eb1672253c63157cf833e064c0f157c182ce14b2a26c165289956d60cd818f03c5347639495b48ca30a543288d1c81df03bcbe7570992964b9632085d4a2e3143c5784fbba5ca3eec25191709fa71d14b844edb9db63f4c20784151f6d356e30183f883d7356c2d281eaaf77148cbdd56e781e603bcb738290a7275f047ea40b5816a211a691d3931a465f8ac08cb7b020a296ac07c6ab0ca23752301c5ff0c0560365c38dfb16d9602e28a847696e717bc5b958099e7e10348aa57ffa2c65ffc8d45807986e60161928b74b0070d1436085f69a474e4c69184a123dd3cee1a28f3aa32b24048ca5801a25a3d840ba8fd8afff10247b15035a04e3bdc2049034affb4b441c5571dab525c74399497f894a25fa82ac59f0b32169482a57fb855e0b3abfcc53f14c15fde99883328dcb1c8438b86e4afeb2b9c562875b15c55fce9fd843a8d1f1a3c21d4487890e475abf8c54d257136d624f8db4afdf073c0d457ed8b361892bf5d47b05815fa64788450afcf1c8439185d4afcb147c28b8432afc7460c251917aafc34f9447d57cd839606a2605c2ab181525fe152897e92bb13744ae4927864a249a34dc2a30d35496e20a925aab5b07c4ad644d783e2135aad7d585154947f615a91fc986f30dcad757b384d255b23c5c02f0f1505ce01581728c771cec31d4917816a245a4b9c4a512e520063038800aea31becbe655fd8e6e57f29a3c12b268d254e39c8952919f011c46757478a2a10742cc83ff0036166c23d55b3855e0be42cd85992b66) (q (ReplayFast.packedGroup 6 0x38c26dac1db2ee50fc613384db07aa5bfc1f8820f04ce098422085bf0c1a0a6426d83cf07aa199433183b51a5e09a473d850327c20e7c1cb839d1202252c3348db52a165fbcb894db5a8e23e646da823f1caa41fc8389101200536d68118f631ece36d479f4f99a25e44442d990e68c2f6134b128f2c87e3099c13084db08820f3c1ea86651a5e0fc441c886d0bfa17e41a2883b04fe25347468b230c2e5fd2591c39b07ee23da30bc86d119e0b3c9648b2325210fc6107826704c211042df860d09b60f3c1ea86650cc6187c73d861728e20d1441d93e505aa3cecbf082d103b65dcc1f890628c2f185c1a190691b31185e2df83d50c2e140a668c3252949185e1e7839d19a2185c4a54e7b8b7e51bc73d460d87aa140c13484410c1a136c1e783d50cca198c9f09355073e0e7425c84bf0b7e00cc15782bb2972099c98880f906664d74436460d89b611041ea86650cc6099c30685029e37028400a975a9b97440466745dd9b96177401786d71f653a2e745813d1f5d33d64cd82e7134d183613485bf079e0f541da865327c24d541ce84bf10da51c4a5c860d309241a469d8dad1b4a614c66744db88820f3c1ea84db0b7e3c6c10a800f19ea100c79e95c729a93c6e22084db19ea100c79e85fb107133d626d8cf49dab1994ac185a725293a3641c949f29422fac2fb883b274533463da8cd09cf7187c332866304d208dc11c93011076356c03793af2eea48da718c5031ab70e74a60856c99a3187c1e78397073a15b4b7486f91295185e6c98dd50581136e22083cf0cc609a426d86170806028c01980a12942005403196a907664d546c195b48c2f09a413384db2b3611041e786650cc60ed43298261281616fca3580330576185c1998d5b19a22f8c050894d2d52233c7044d5b9a7636b47188d8e99a302541348033262251ac15d82af079e0744a2088f71f3203e41cc8df91295185e0199311055e0d0c196831130925b2c390935505a24eba26dc4410cca198c26d840304d200cc05096a9002a51ac1e783d5294220e41d984bf1b0617da26dc2670882199433183b50ca6136c1309855281616fc3068beb29424c2a306d46b079e0f5404a842f0c1a0434281839f11ed183630681d7039e06b2306c5bf079e0f543069713058118366c997071295136e1e783b504d2194c0518f8d0c3e188421398550c1a51ac019846b20d2291c26d95f48c1b43648828e7b30a6404a26dc3cf0712136c57f977d2859136e26d950102f221246688a1688d7083c98c96cb00364d3c1a18bf1107661241ce8134888311ac22088bf1ab6099c220860d1a5e0f54a6d83cf04c2185ca3898231529185e13495c70c2d356e220846b2c652fa678d8be9082610548834be99e5210447924bd98806536c45f92892502356cb8e851d2a712c8e591960117d12c8e591822117b1394e15d930c9a930ccc2ae8ba3ac860cda220c2670c1a11ac1ea978f29b60f3c7468d491ca610ec130844107360e5c5d18ffc888310d41eb83d504d210eca0f852f079e0e24a6d978f2d8634bcaf087351daa1104acf4ffd8666569c19b4ed5aeea4d541cf92992f9d3a36a6d82670c1a11ac6a48e53086a0984b1e4e5392c2608c4364d4988d633d61da865316b743c4869900f2e5a3c8230bc52f0c2d253e50b80831335226e746984d1ca6090c012906d1ffa419c69e889a8c7b1754a5c4617a2322a1a306c46b1a5e09a41ea94db079e099c130860d129e185cae3863d16b622fc297911928e22a1e4e18085204518f6b198f052fe9185e4a783cf2d860f541da8d2f04d2100c21d84350a0614bc1eb93e126aa0e7c1cb84b92532185ca388b51041e24040f181991daa408c12290808c2f14bcbc7941b2d8634bc13486531e0a496cbd2820f1202078c0f281990c2e3e8c34589a91a9237ec67a8ac70c7a2a1a6a4cab1159635245824cf59bf62b1c56795e727e1253e1e783d52b8e253a526c2c101de23da30bc61724b5253e1ea894f0e6a293467a96ff0abe22fab7fc86d22334f842814cf5ac663c145744a4d84d2081c1e7838929b65b0c1ea8d2f087610d429783d719ea11040e8929922311106633814f03a60b54a3889c3185a15dc4318827088229347008c1499eb3c14c2b8b06929f09a410394db2d8634bc333863f129e5784b4c88bf251233d4b8e9539b0a201b4a9c569992c221b410882d1050223a2b40d4eb061e356c0e9928905aa21b2af0c6670c7e10d49f580712d014fae1e796c304d261440e893552532078a4adc43527d65a04187494fac663c145838ae9087614bcc2b460d84c2099c1e794db07aa11acb1e9289086a256c3068b5b2b8e253a5adc86d12c235d416882d5041e0ad4bdd494f8e6a58f421a9289043e0ed4329985517d647fc4a78a67806e17d24a7cd2f04d206c4297894f18191836130978f2d86199c2d3863f2d8256240078015003601bcc0c8bf1061a4f84306495b879e0f54ae3846b04c258f421a928904ce0f3ca6d83b51a5e256c436896127c235d441d8b5b0765256e130963d0ca661545f5855f26623034533895b15c54466b8881e288d709a4019846b2622099cacd82612d865e3c1e791192882074470481e31f3202842248430a8835c441ea5411a8ca0cb45b4514380664c44ac0959ea23309a4acd803326220f3c0e881a728225b2cc24801b26aa) (ReplayFast.packedGroup 6 0x8a43a186cf0752266c5f68e791a6a536c3734bedacda00ccb488c02933708a4697865317da39e44cd8d35866e0cc40b087430b861b84a9e8d35001e08e496286aa97db4aecb3685970b36546cc0f4be98e861b84917499baa365af20d9c99b080601f40d985bf28d65cd20d9c99b080601f4114874304d243dc133826117da3c7c5f4963d1e0a5e940d9855497db100c05194c300665464050969128e6005403481351c6e43424cdc65300fa266ca3584da9337194c03e82291336546ca8c84da93375af411443a9933636b203ec2290e8601f495f86c1056e1b9a03ec3a917da08a4a3986cf1b5a01f415f8d2799b204f469345e59a76333c89c8da51ace00f42f285cd058a4d9203ec35d1a7608241348653199a363c4cd803d005217342d983c71f16483443d82b7057e359468f80df0ea2014c03e8cf3006602825f6c2290d9e0ea46d6840328e61a7cb61894b1bd233642e388ae942b36b469d8da52272372a4cdcd3b199a60846c743a99a5e0ea41898bed04ce28544cd8f43ac022b4250ac269075208a43a18bed04ce0af4b48820f0dce1af435d8f431296300c108939d0bf60abc1898d2f13a640d450a89dd175202141628f129f5f3dec77f935b1e2d395e1cc83a30a012fb61d4822904d21d0c3298f43057a5a4437386bb0d7a252c107883918062fb26bbd7a30ccd300e05180a1002a4f021d4c22904d25e8c3a1826707525a4437392770d761af47a1894b08d6300c10888390bfa17ec6bb4db38f663ed406083b09aef1d0c37386bd0d7649dcb4897a313a6309c2af8555299e4c2cbea97eb2995300e11487430dce1aec35e894b0ca620e45f6c5fb1e7a136a5ddd56715a12cc602781f715f74abc46a4a15ac02300a4e9cc0d05b62ee2415c2db14291ade2e592288d432b449c38b0688d7028ca61949b283639bc01982c1014206544e943a99f5e3d0c11486a104ce1d0c69783a908d648bc31586e10bfa56e41ea8aab057e395a235cd2f045209a4bd182670d3e3d0c7d7861f1296476c1db838908d614041d18261056e236c7d986b7175220ac4ee48db98120b6c5da482b809e391c1628e6488d708a4bd183b7071234bc46d839904c23ecc23586b791a2218c41382db17764d6458e446b97522cbc6128c15024620ac9ac43a99f5e3d0c11486a104ce09a43a18d2f1b660ea4917862b0146530c39086bf0dc217f4a5895b907aa506ca658261155615545988c3924410ea611487432f46099c34f8f430d42187c4a591db11fe0edc2358501098212e42178db304d20984a0582b730920ea457d8527167111ae11482692f463d0c34f894b076e0e2430f80771f5e099c69788db07323f2c130940b056e11ac7cf86b711a221a43bf8bed152235dc4cc46b797522cbc4ee8c25182a02bc35b92b126b13fd616d97189f970ed42018f991f5d3ece6018c2e9f5f3d0c11486a12f461d0c3678d2f21da12d437085f9245e4e8420185c721e239d445790d29f3f2c1c617831717ed2fb618b90e9274a2fb2235d7b508d53d0e1148e7baf465af24cdcacb05b62ac24ccc99913352eae9218baa875352e418483a92b41394602790e896b72d6c71290dd04823fea712d0cb217a39c41e3985498771d0c9c2860529720c1c11c9301076e005400d931503c52d6e5ad94308f5704c43d54c13a222449c2039130980f4f8428049d3a75e38224b4d703180d1eae06095d68e13576c4ee4441a7ee3e7c7e58fa687e351d4b278cf0845334bc1f8844104ce08a47d792d68453099c4b485bf0cca11041f88d2f04d21c243d58c13068a4f8428395b91876274c0428f4304524d5c2fd93e493a7274c17389e49827270c5d9886d010a54723d5c3f1088225a413385bf1a5e187c60993e127ca141c16895b928261a94728470987e211044b4826704c2198c69782690ca601dc0198e2501425aa43848bb305864f846a18507231647048af903b0b9657bc2d987aa8e131c246904e25806625a4a3583f10882099c2df8d2f0c3e304c9f093e52fc2141c16895b9056e39ea609cbb30a1256e24b4c3f10a1225a251ec081147328f451c82df14a925a64b48c1308820fc4697826717664f842838e251fea30ea712c3f10882304c1338bb327c2141c96b82611a5e3892603d5d1180d38962018e25086a58f483d91c29f5f51c49f085072b71304e1f885091f5e25a669795b88e130e246a189c3185a25a43bc877f104e21a4a1d94392a6e1c249f3844518253ebe22083f11a5e099c5d993e10a0e00cca6d82d111f645340348e7b2baa30ea73dc09525923946bac8c4b05ce3002718c99b270e26925adcb5b217a090482d4b5b96b609047188e709c6f06747044e31878e432a5add061078e3942543c06d07fd1836bc78d21250238da26dd18516b511061f88d2f2b990fc6697844107aa0f3c26d83f104ce18342df84030cca198c134949f0c5617e42fd8c270a5e098488c947113862a1c04283971a0260e26a4c617276e4442306c4030cc609a403b803304c2028400a96a9080652841d993e121fd0fc61f884db07aa099c88c8b5087e3110426d85bf07e20abc3068267041e098418983cf07aa34bc6a4832d26f238c416882cf27ca076c2fd97729c6330b4b0094a49a9316fc157820f057638c441c886d29ae35245f185fb059e512cbb94e3186660d0c33286630c3e)))) (q (q (ReplayFast.packedGroup 6 0x390c09e9392978302148744b9584d201f43a481e504ce180c33183d509ee0f3c2ee894f294216fc315895b068a27a42fd81ff16ee1ecc1d9800d042a0ed47468f9896ef07540ed81a928260b3a400c3b3119e011490388012a3e328a4f4c0331e35256e30185bf0bba01f431585fb0bf2527c1ea949d29420f3c27b83b50cc6099c0f2874904d221b4c1c864103c234ec10b87b316ee343c68a935b19dd253e2ee8603079e01f41ea84f70b7e0984133894f17c6256c1a28ed5066e3ff41578047059d256e2df87490c565e84199494f80fa1d240f2860304ce0f5427b83cf0bba256c33185bf04c209a4a50862b252a17e430b94eb061e226e2ae95d88c2f16fc1a297130146185c4a7889b12c202144d9489b841e09fc089889a929f33d45748083129e0b9c510489ba0d25f7c4f446178b7e0d14b89861729f22a5410a889b002255da30bc345041e09fcabb81130c2e2004a42495b84d2028c4368a390c82256a50ac2df1729256ea388b512942527c41c8cd10d9a33dc2fb45dd8c060f3c03e83d509ee198c2df826104ce182c0f2874904d24ea430f85dd06260cdc19994f7055e0af41a18ed5282e611cc1a8183938651c451c808103d2093c3e3879b0f02032c2978fbb183e4ca439d8ca2819707a40c28183037e04f406545dd8c06187c03e93a908060f5427b83b50cc616fc130826703ca1d2413485dd068a3cec9f297cd05a20b546ba847925925dec0e981cb03b6161c217842300ea293454a89b311360204bb68f989137185cbb69251020e3ba22eed3a908060f3c1ea84f7076a198c3a48269138651c451c808119a22854be6889b0bba3cb47788f352202386a2eeca1504d2194cb659833269e006cb54957707663eec74085c70bba3a2a44dc403142a10bc2a698470c2d20069768ee88c0701f43a486031002256c27c889a92b71d24ba7866691370ed4bc792812d86370469048018c06079403e82670e92199ca6d97a32a360f641d496890cfa4afa31fc63906b5180e301863e8c83270c04294708c1b4e3c3068e2907863872306c3c507923d1a301c07d0c82180c1da826703ca1d2433394db2d861834b4c80151eaa4a2231fc63f00fa099c32081e50e9209a4bc786672502536cb6196990c3222fc9448f55231e003c00a801b1ade14540898ffd2d0220045d98969178228644c482d1056e0e2cc264801917e5b0c3a483d50afe2f6231fc26100fa099c32081e50e92100c9d484352f1e199c94094db0876200431f868f002a01c43da8ffd12b62ffc5d992d712d22f0450c82d111360adc9e44bff8e924a041ea857f27d5180e1da8749086a4a04a6d96c30c1a180c00a868e933b2d041108bee8c8319041da807d0e9209a4b61860d001a0054b6593a9014119060f2807d0e9209a4333928129b619044ce840316ee099c051959917825e8ca8c86e6978314149f08bb296ef01f413483d509ee0f3c4aa83b2933b01f43a486670c82536c94081e5133a099c5e0969917fe5e8c1708b76978301f43a486672502536c320899d04ce5e3c0f2826927522b748a192731f3126760f2807d04d20f5427e84f7079e0ecc006801511f6099c43693a92d9507968c281e5080626745e08f3d0bf634be2df862a978326740f2840300fa1d2413480a327965664a5088c103224acc8618bc128d6526c9a68c2798722b725e0d4a109ee0f3c2df80330c56028426dc3f72e2907960f2865309b507964ce807d0e9209a4329918503ca028c9e594a1118261549598beb0b7e526c331930a83cb46144ce807d0e92194c9d486210c3e10bc2c088a103ca4e7427e8add24e638945adc2bd066d079603e8749133a10bc2c08587039e07240f29185114209a49d482612d96198c00d96a917822d6a5f6d27315b92d6e331946b085e01dc30598332f9a2b74939924916b630025e0c66309a6109c21793a900ee182c3a484f730665f34abb8fa30a4e307c5ad8af7151a45c45754b5ba4a2093c993834a933b46145ad8bc117d926264c4899c97db09a4329984b09b52f0603e8b5b04d2028c01981ff014201940348bc11f7a30f25e0c74907aa13dcb61985096b72f04201865304ce136c03e87490cce18fc8c296c32f1e3ec49d4840304d2194c2ab983315ba450c5ad4bc180fa1d24333863f25024ea413483d5079e13dcb928015269e1a3a4cdc1ff0c87141430e422997820b6c60e41b389763e0a03ec07d0366266c1148743257e0d6c36093e1025e04ac37686e70c8654824cdc1b300fa08a43a1826704c2266c33194670b7e08540078011281245446b18fc924ed2d76b008b5c8663005c06280ee836708a40d986c10e864afc373807d066106ce03e899b0b7e0854008800d04ce53e4a358663036608a43a18bed2d221b9ca399277273a1af430f85fb184e24fc1d44c27879e55dc1d989d32db615546134bed84521b3c329921117363f224cdc1b300fa08a4133899a9737075c0e783430bca06a418ec31d2f492d4e35e901093371d0c33392812d86546c2e18215001a45dc30683a996a65f4416b8b9a836701f411483a90365190e17e8d970c8645dc28043a98d824afc3a186e7066319f4b4441b380fa08a43a181b30752198ca3385bf042a098413383370662003c008816128124544b8f9726875309a41d4840330950ea60d9807d04c2099c697865304d2) (q (ReplayFast.packedGroup 6 0x16848b597be8033006460d444d8f66113432583b0a06b1a1c07b90129fdf3fbc25184891fa9408e8e586d5238d404e05e901191e21eca7fdc18703551216242849d226d3b5e76b81b49ff33fbc8db84911fb13fbe7ef91bd0916472a636c53918d93fa67f491e50922474a7f2d4ff02c60ab27e5d45b14153f068df91c5091246d27dec4bd0976417a7d8cc2908ae30927ccc0bd08a13e0e1a1828e82cf059c4cd4f55804202f4ab94f3d83fe06a276acc991daa507230ec1cd0c393cd61dc8e629e373ee47ed83c71c713ba602280c49daf05e40bd8edc9dab07c49894ec7821e18b46dd4ea791fa31d2749c1fd12093a361508fab22660a9484d41ed83da15ea4b1cca3150614fc65c457392c615ca745c10f2ed53a0639c86dc92ef444c4bb4db39bf236ca73cc7452b85324e6dd96b8855b4b4ca7f85a10f0d0a861508f97055a42da150c2a105463f7a63ac1d5039a06a260ccc7513f230642d48c929cdf3a3c60042d392da045c47280eb05a53946adc8e5107860f247484e51a2c60f147594e3d888e0f3a71bd81b2c05248eafe873d197502f605e89229c4b473c8b383c71d6d382e0fb978c9b971c6c2ea4497892e3b1a1d1c3a30d8d233646681e12f2e14647274dc1a9fe1a226ddc199031a078a6d9d2dd0a2e582c67b4d6780ea18b26a6d163237212348e74b8796da1d6c5c34a7189d6291a342c6852835293e5388a4f131a16a45354d498972611a69fd6712f8934d660f8ca118f616a44ff4d158c5a05bc01084d1008a078a1d6c4fd09f20eb267bcdf925a533beac3950085df478467741df83be0bba677d16d0912460a2a1c5430a6e29e25cad1ef22f612348ec4487ac423a4c2448e9c862b307c18a8bee83bf077c243849f1729121e0ef848722f130ee2988b8c890353ac4ed8c3a85df5ddc177917f0902477261dc30b06121a0ca714bff83e65e325f4c1630a4d2f8eba8830911d660ba5ecc28320a52f0691e95ee97571c84394872d0ad92e6eb738292972b12248b446718ce251ea559c2d705ca2aca5bbc31f17cd2d6e54c82e515cd2ce615589e894cb3fe49788fe5091a3f024f4cea7233e454c1e0918293bf29bc04089fa936701bc85743058c0a0c145328e6e93371bf42964999812a61624c4cee9286a55047a541e183aa0784bcb4971846e58f411a85a50036553a4adc16d2dc20a0cbaa494fa1a61234875480190022c1a474d7f3002a005cc1548cfb00e5db244dcee1048a44ea41cc6d90db63de2415c17b142d2006617832514f9190e15d83368c830fd49f2462b87de34fc2d54603a0e241e484145e58a7e37ea2eec06b1fdd11ae8fd81e58022382a0c9d2ff05fd032e1218f0080fb01f43a480cb0bee17740c1860303ca528423585e503fe4f2c0c982670c5651cc373955d0d82348446d462ba93e0af46dd45e58c06177403e846b0e92099c199833710720abc2fe971f282e226a235c6030b7e01f43a480cb0bee09a40f2860303061774959949f0cc619046b784752b32528431585f90bfa17ecc01941b1b660eac69083a9155630e42f2947308d635245d545e58d9e194c15b85e517d119062df80a3293e528431585fb300636cc1d58d21155649cc798898913bd17de35f94ba8bbb01f406586030e924ea4310861f11fe4e742ee8b5b0196180c310807d0e92187c9ce85f7068a4afc1ad867d0396252c4748dbb0b0e0edc2d3883b2fe117de03e86030196188430f88ff0e924e742ee91db09f24ea40c186cf03ca194ca8586630bee19043558fc90cfa2e6a320c603019601f40c193a90c42187c13491db09f2079447f8749273a177433185f72a1609849d082b70c8220042c38433039258f4184864320d228644cc804f2ace38f450b480183064ea413086210c3e23fc2bf86431776198c9399069047e0d0c8b78c3b1299190e81788da8c834ea4130874904d2190c2c384330392073cb1e894d06124ae4bf2864110022864a428ed7020e20ac50b46438a9a5934320880115ba190c4cc4801a4e64bd4321c04f1c411906971984c8bef09a4a3596cb269e4e84b5489708bbb0d0495988a1129a3f242a6867906522ce20c1c4fd07a9032e30181e500fa1d2413482670b7e1774065862b030617e42fe86412b324f2c28288c127c217da320c0a31ffa0cdc2fb8617825e5fea2fbc86d17661904a8e41838196177430186630b7e01f413381e50e9209a4a50949f0c5617ec0c18db3075634844b48bb31076266c30b41838c0616fc065862b0bfa52842ee866300fa099c0f2874904d24f84a388bb31002348481795992616394425f8cd90bed032e2ee86030b7e01f4133860b03ca1d2413493a90c3e190c5a889c328e22ecc51c8801057a34840408cd129ee093c3e3879b0f02060c065852f0a0a16020c1d471147233444e18081049e1f1c3c0879b019614bc2c084b90305190e9f093e505aa072c3214801a8e22ecc51c8cd1205d177630186630b7e01f4133860b03ca09a41ea84f7079e17744a781ff2796528431585fb12b60d144008313032607441d987b30152076c16782af152a25844d98085049e1f1c3c081ef019d200613486030cc601f41ea84f7079e17744a794a113d216fc31585f912b60d144a685fb1a9a527c23a8261252a4f2ca4e81ff04ce07943a4930b16ee1ecc467920710022e546a48bc1253e) (ReplayFast.packedGroup 6 0x16fcaa180e90c522c5c95283d32d2a0a6420f837d085a291416087b9191a482cbbe89db0db626b434e92bc8f732c5cb4a882b036a16fc12e80e90c524a9420f837d085a291430587b920ce264a3dcc2c1206a416a0dac82b01d206d42c181cd1f4d06d63148b17083e09b491f834706fa10b4522882b01d2182c10381b50226349468982570f721b6c4a241b58c522c5c20f826d247e10b4522882b0c16258c646920b283a25149f08a39064a06d24b1cb172d2a0b04522862904da03a42df882b2ada0df421692fb205203dc82d46dba4161b6c4b181451c4e3a2411f8e589327264c5104a458b7e20ac07486290c16592c522820f163659dc0fe871902ba5fb431285fb07de11ec58b842d2026483c2668c8d0f73419c7e087b8963703a43148b1b085a0f5258dc82b22d52c5e07483d4948b20aca3594f903612516a0e8c991daa18d44a28a44951f193c301c6031ea929c668b8aa4948f21e434b4a4598ee1d6c63c4a1b9fca166c9694981a7ca41ea415c0e90c5210a41ea463994e25212285ccd114710a0614093e505aa23ac31c40e981d213dc31489810c164acc2df92fb041e55b4312826d2c825fb47d3902921fe435c2fd81d5039a02fc13f8429085a4f6c9a6815d08ea142c8348a1b148e2bfca38939109ae20ac877466196362cb2301c39b1f3103a62df86250bf65fb4b2092fb151e2c5c33080e90c06260426986290c16097410789932bfa2ef421683cb0a064e441ce8bbf148a29440408d2523123f2c8968a6d847e41f2522ca7d03e62cfc43187cb1c6e29b4514961514892efe1a0934d269607240ea8169259201245264bbd841e0f3c219934f03ca4c641d9934d27c2558c9614a8f8c16134c074825d151d2c5e314842f0cc203a4301860b09a60974547899327222c5c0408a0b03e627d4bc68a0e962f14bc2698a7d1502606ca7946618c52180c33085bf084e5b2cab697328cc316fc31486612ada2c5c21983cb089519860748629084619842814b3f83e615ea4c9c99303ce321c65d978d19712a3e5838a9121ee2c2a1cec1d303b6359a074c603040e03a41ce96cb0a0613048808e08873b18a4074842d079d03a630189810c520ed4281820f073a10a41e5841f01d2349428182c113b64cc49f0947a81d35b549d384ab041e16fc305826d04a22cfc15a811301d2584c1868a8f22d12cfe5288a3922d10e762df8629073a53b258bc5fb0c490e7631489810c06108c10785bf0a060f3c1cf839d09722c260b3855895533b8c7ba84911ed50a161428bd8951f51c451c8c2d151e41a429f8d3495373d541d94a8fa8e228e44e18c2d28ee33449914603930218a42818aa903fa180c217842d012a057454d88f68f73326c4fe8c9f1c1631e2301c5bf155207f44c08629041e18942fd86032406483c21990df07960122301c5bf1552260431285fb0a0618a4107866127c2584c97d966904ba0a64269860b08520f3c1cf84b91d260ad430187b8935b3cac867823f20c9180e4d693910c065d2c82e4603951e353430186d7047e44ca547c2df162e2efc5de9705138926b66518603135a08845fc8bf52e0a273a4d6cb4b135a2cfc7058b468f732a3c584905d21ca430c87587b921252c265848d4d0c061b5c8de90b7235a1ee48994b0985be2ab2547cb05134e2c2454781ef23f12aa64c0862922a6140c8a19665012a18b4216826d1ad22aa40e68f9c9ad30d1c47e8d68a2d7480c7d35169a1c24be480751538c5210bc8a1c981228609b447e8fa6a28731d47d3cf9d04d926064c092b32d2a3e9a86fc901035d3e9e4c084f70b7e55b497d964121fd2606a7c89809daf18e416a4d17961a2ad44298b06970f003c9184a7bad821cca18dc32106362f824c9ca7f14f6264cb828a2a944328845768b05134e2c240f4978c93035a544c040f3852603cc1484aa9836202740d6890115370e7c1e74a438b7e290a4c0c629130216fc95d94ec94a33b5cc0049819552260431484230a061984269860b04ba294454d46618cc20e5c0e6844b0e360d62554c5bf042a004428193e12fda0a4c7464a5196262e444df9705171d2606269850321be09b49f0967316a226045c98441170d26065a8860b0b7e4aec0d8898114a2287419383231552214c56749819302345c190984f149d345e68b8a552b263e9a86fc52f0a06134c9f08b512b9e5f74c064f9d8b7e2ac697d956d04b529467ce90c902ee3c6250eca1d064e0c8c5654a1d943a0c845284a1f81ce1342147c0eb051d1a1690090de851f46cc342828e942f154c0d84981942e287450f81f913012aa65549387156144e61828732a2275f8c86b51058282051471c5101868e09b287fc3cf20c209b287bc63703e6580a54cc0811531439e042898497ff00c4a618116954307bc9b04a9b95462a845ff8a9aa1bb55e487a50cba406483c99281aea15f1b5c8004225891a089283dcdb505a9253e4a790f4a0f359cc2814bab8e322eaa836cb9320cf578caf286db8db21b6c8e74857825e215a831d3e50b5623c41cc85d49d7316f41ea4e7fa9820c3a73bd5c522c5121e2438eb89ce739fc739848d1ced387670e8e23091a38b260ccdb5059d28be1738a2e96e313f45b8450ba25a44cc89391290912142c60c5061a536096a82fd6052c6e13320f0c1cd03c1416e8df8f5f22563f040bd8a74a0a7))) (q (ReplayFast.packedGroup 6 0x35ec66648ad83ba36b4a858d3b1b2a38444568ce48d270aec349473183ba36b48ea950b28be031c6f18df5093e3364393cd3b007a5c3c6f4471f834610acaca41dda3aa1c7c6de94750b8a517cb8b93372a161c9c398872d0062520444b930f23ee182404d8d2503ba1a241e5959ca3ab5b0c659d48100f91a4e1a0869297332ff416f8b98979332cc16f8bc892d725ac58351d3a46a5312379c6f304e64f42184c31b2e350a3e0b0828f061146f603e826ca36b225c03e51a7a84610d2806cb41193a3284b8289fe85ff074c0eb82fe9cdf39bc806519fa18644bc36b9132a3070ac48c14d5d81e235728cdc5ab11d608c28cac38b189517769d785dca31f0cec29c86f70ac65f1a8c5c41f2685460e07587f1032e20828bfc01b001e08b481445c18b821192523d2590556291c4044dc7894a371a8bdc4152ae145e60ba8a22a2ef10ac6634d0b9a1611aa8b8ccc700f92306460842f276945b62148628a2d7108492748898b5e178444492629d3b45ac7658e9d07863b0a8b5d16b078a0f1c8f4516ba3060f248bc5169a6424ab28a0d14105c25f4a8a0cb9305ce2db27fdce391c423adc3c48eb49fe7033cbcd8e929f7f323428190ec9f6f3edca6182949f6f3fec0d84e59897e5e5a205cff31cb23efc2058fb698433084136505ba0b6078a7b4d46911223e1a7a0c6352281114e0ed845295473d04bdb4a8597262a8c54b8a852296265a6eec32902dd1ba696881de83bb1cb40ee8ddd0dd260ea4e4c1d502c23da2228c9c908a1458627e83d92ec623fa8aac6452ad9454e43481c12635042e33680df0215355e0f884e30d5e0b9c6ab515189fa1baa333c6e70cce1aec35e894aa29702bc31b89108c3b1b041ec445189ee0e5cb3e861d08a134fe1738d3ea28707bc02784f30e760b9c9fe9102a28302c40f782e72b2240d698987fd0f0220bc96f80ce93930e5c38d872909ee27227e2c2d10cfa16aa53dd3f914f52f2e1348bca96ab0b6c1708b549f633ec47e25031a2ca4554205916094bf1044bc849e593ca020452f4c3f89824272600d0352062466a05ec1d501791f864e589dd0fc228422d4cc49180230fc2d489e09e835bd47a08f4aa27f493455a513d890e452c1775089a112303234dc69b23cd19ce339926691070144441947ca26b1c64bab5123813660ca88dc7b52e81407e7fc83ce821f07ec0d7810d021e407a88ace6521660f1c85251018a7e529a87fd32d02c2519286fc0672785408e81191bea19f026c06950c7ac82550c73f507b873e41ea85ccfef302d034e0fd80d2a13f13ac1928c349ff30ebc27b83b28ba359042de95432bf5029e2e880a69fdf3fbc7fc509d808e04d284bd6f318d142263098c3280df4974099806f03c5330e661941695e72bcc5675081a84e31ca83ed6410f0d41ee31680b6a0eb009cbc050658a06572c284505b897a5092824d52306111d561af803f0ea940d62e585cf20911c7638e94c4843b173410e46418c823472709ce130bc5358611f82451ac1407e4778dba9acf16846b3447f88fe12548de4f69abfe096a743d2ff2e7e3baa6d1d13d22463a1c6d1909d218e44540ac901e9e833da47a04e718b4e0ec214dd0b121de0a6c8d34e6f807a39c2623ce6f188d40867d090d3091e43aa6edcddb15490c1e583853f144507660ec830707e1405e864909f204245049ad913ea0274314867848d21793f96888912f1d06406cbd890c29f4b1704b684c57a1b20f747d24c05980a580462b4fd198b658046044f0f9c2e38649ad8e2c9de73bcc9ad8f0e9f97405c88d909726b642f2038c07107f93eb615995fa9f4f2bd4b008ac880df01bc18194dd21f93c1e5d584d09bdb491c7834c37986e37b22a0c541170537b66f68aa496ef2b745bb8a609f3b0abc07c4f998556525a7c1c0152d753dd612d90d72b611d762dc875c9ed70124b45452181ea14824bac7210e2e56ea290c0710a4225d2192cb0d064a2a0a2a0ca370a822e3a783d7510b551a6e84491e90d3642e22a5c1770a953b56a168b069d2707c40f789d6817b076c07c80bc8ba7174c1d94e679e0e420272cc411080e3f4271bc0a3033a47d21b8c5b306e137b6c02976c9b973f6485891610f16472a6b4cf8322a1359e2aa94cf299a12e4aa74d35aaa22c1a4fdc9d5270e27ea68bc081150532c60f29562993f1b247334c9b971613745c74c998916435263cc2d7175131de38c8dca96df24045b74a2f8e66175437e4a1f945e2e4a08bc11728b2287a61dcb8f170614f45c44bd98e7a25725cad13d226a12447d642ef85de2e525dfc73715052ef612d91d520512cfe0d89203021a46524b3cb8918762e3a299c533192d14de29e8537196120ae2b889668f7320ac29787b88d37090434d44d785ce135a18dc31b1bd92cb606093be8c970cac96643a38c960e8a491c571124517de3a285f6846302ec118450f85ce143a58dc3432755124e2499760962f0034bde4a4583f65d4a510d47320e926b627793088c034ddc3004993a4fe4d32009c5bb0025258e396965e928b05b4baa482b86da53c23dcc36d2a491b6e53a896714f91a7631886330f5106d684d901b26b644ca074cb170c520df42168a450b7e20ac07481b5254a550c3dc8d25128a482c36d89ad0d3a419c651494590561ee45228629162e0df469280e9085a416a3dcc82b036a) (q (ReplayFast.packedGroup 6 0x2440c488e50965095631b825499f7055c0bf41ebae8e203c007801103d5337e1599520962f46a420383e522c514f600a8b1685ff075417f45338a7a14ca182c7170609114e394845282cb0594be14cb183e63a4a118c649046131de13492fa9803077468548478686356a347c68f108d06ce0d9957692e34e144b8479185be1e425f4d493185d0c16391830492b74eec4ad4bc183ba60ca5cccbc12a652cee437833f0f3e047416a4ab19a863552554c6c111e51cc63988a9695431cdc6304a8d83ca598250dcaa914363f7c2458f6c943712242518ede9333453c281485bacfe216a0c9c5fd28de064a476c32f1bb92346bb18384860f0c1c57c450f8b7a36220b9caeb15922a3457b850f15e1037606e8cfb02e522de0278e30915b07dc9b18ff28e975154bcd4731936a0204518472fa4f610bc63a464582c60fa42188787086e5b749ea462b90ee3fa2300c03d005216dc39783c70b9a200c8d28e03115e488c32b81ef116e53122c4c2c5216d161601f9489072515ee0248cd68ad72944511453183aa07340d544c59e4205dc7d0446ba1ae59547ba42ad8c5a3c1a08bc7231a9634e2088c3c71d59039e65880e7056a0aeca8581dd006206240ca810d022e0ab4108846b265a14c403e826d19d61fcc38c87170e3615ac0348e09275e18242bd84c5226a16ac8a78e51022115ae375802103a2555c1e895f1022114c644b8cc713320f4a235c0e704220984073950b022e06540ee818911fa078c0d1810d056a00c412e846b0a621ca438d872311d60b442c286890ad600847458095098a331c2bdc3d11a4204422b5d50b022e1bac0d18195031207744aa81d10262286c64684211d2a0f44088453181ce542c08b86eb032a07740c488fd03c6068c018825b00ce33c4472862d0b3e169430286cd0e66351c3a7446b832a062415a82bb03ba5ed44c9822d061a1804476872103a21752156c0e70b7e0ab447e826115610ab601896b701ce520408b818903460aeca8586eb00fa22b40748ceb0e2e5fb4728852b25ba077c626411789a6039c08681950312068c15a82bb2a1607740188077022e4cb42c482ad014200840e887270c8a1d2c99592b319d615ec28485030e6a31dca4085c5076a04c431581e301521cc4959846b0ad62f24298903d2162471c9ad91ca8e634acc87990c321de11ac398896a8c8b045c32288ada90246f2322c1dd0312065401880e7021a0ab4010950b115a546c0e883b724ee028415d82b5022e4cb40d188d108421912468c4310c1217149d0826c915b039c15a8031021a0ab401081dd0312065439381d101420aec08b932d09a601dc108826d196601f49d491f72ede22b44e18c2d1f524e943bf886911a22cea456d0f321861a84398c24120b91c9e09782ce8c8b07740c481950062039c08682ad004201f408b82bb04da15ee0e8932b25660f3c284456b960e282c65b8bf715422d22235cc9d03e615ec434877f019e27fa156c0e7032a0aec0ee80951c12331c156932b25665c4428442ad822e09b404a9170822f062407382b50576542c0188117014206540ee88fd03c618b4235830d021a00840e888e5023a134c0d1829901f609842b5932b2a360edc12d8211259659fc3c382ad0c8a1cc4218889709fa2e643938f9f03e622b25cccf9f0c8e4822342cb990d0a44225cccb9921f2123486c4b99a402122486a48ad89a6236c27e8f9f0c8e15ec43388431fea3ec2398c3b5112e551c89e872797860b6c60f4645a736430c32290b70d3744dc81287d7224915ae07381dd03120654018810d022e008413082b50576542c05088fd03c618b4235830d03a2239408e84d3034603ec282850325664cfca0a83cf0e6a247450d8be90ad6361434d801f186a2f844ee8c29182a2ea40f7978a8d3732846198cbb09ae32b22b5d471138615aca3b4645a13644bc9ad901a8ad707bc7d4936d294a5a145cc446b8e2e49dc147d33f0a05045e07388fd00ce045c391825a822f019c07388fd04b6019c00a819503ba062407388fd03c60ad4a8587290e361914b3b82d11d16084425e86891841039e9c4859901ce56040ca81dd0ad64c0468940e781ce11ac0d0828f04ba0654959970b19d61c6408b4549ac1a585a08bc1dd006225b478194950a0614240628397022d0a3ea8596952712166c235807d04da1a6c86b81a3034206540c481710b32077401894590e4e005c0e880bf205223d4391951b23660a3c6a58b51061210042a4472780625164a85969528d64e24235807d04da1a6c05090d7034606840ca859903ba01dc010870d1e064fccbda80a906121cc45a892770e4d1cc68098ca113fe514c60f4549a192431485e90910a92430234dc19503ba00c40318f0281cf2ffca85946b08d6068c0d080e72712165cb4a803108061bac876951128b252540ef914119d61c6434d8fe707aa0ec234dcc0107a23a542d690ed2056368c4b4825d0d364acc3f98b0f29ce316ca4584cbae0a2b72088c6eb20ce3182073c0310222134ca8581a317fe1bac6a380952d2a00c426584d311ca18b4073909d306d132e04a946b0346134c9c485992d2a00c4a2c8c8d1b16132c7f383970e421c9e6a58693880210c20eec6932a1637d4393873103ba36b42468d2d1bad1c9e39888ad03ba36b40d191d52a160d0c1a0947328be031c3938cdf199e) (ReplayFast.packedGroup 6 0x5c8a2eec1cf0bb935760e78d5c9b2b073c72c4d93839e448a53dc1cf14f5043e0e7810e9b23073c738406f839e01ba6c7c1cf2d1d36360e78e869b0f073cba44c03839e300a517c1cf145d360e0e791389af3073c7de4d73839e3b1a466c1cf119933de0e78cf69927073c6494d49839e35226b2c1cf1b6535860e78dba9a2b073c68a41b3839e06ca6afc1cf308d23a60e788e89aa3073c92f4d45839e47d2182c1cf060929360e78a4c9a77073cc1c4d31839e55da693c1cf21f903be0e780ee9a3f073cbe74d13839e45124bac1cf12e9343e0e794248ca3073c3284d01839e56d22b6c1cf0ad933fe0e7971299e7073cbce4cf1839e5632259c1cf096533960e78fc899c3073c67f4cd5839e33520e8c1cf03a1169e0e785a6929b073c4a644b5839e12d266cc1cf1ee5333e0e78f5a999b073c7814a5b839e3baa4f0c1cf1c9d1b0e0e786c292a3073c70448df839e37e244ac1cf1ba91cce0e788948db7073c6c94601839e361a078c1cf01e115ee0e78d128ae7073c39941e3839e078a2b4c1cf285513260ab88de877f0f241df43f193c22b540408a5a832b073c82d4189839e0624bdc819503a10e661e9846483b333340ec83d52a320adc019966d07e20e64033825f01aa08d4ba081d30af50e660ec8ccd1ca21b6c963950b2a3259b4ac0949b265625444a48403073230e47f243f18db607649638ccd00fa546415b869f2cda019c1f895812656252411d96790b3e0eaca4d83ef30850fc6033825f01aa155c11a97412786167ca7184c907550e6627495b683b3073c2e18ccd00fa550c03396c12a320adcb3686db096a1b8c37086050ad20fc40ec89472602097cb7085d52b02526c6a48399039e4cfc72b891922e6486a1ccc1cf00ce5b0436d84b50ad2097ca4d84030dc6546415b966d0dc20fc4b7085c30c0a251c2ea8d4909a6333403e95432a161b3c3458077076a13f41cc8919086214bc3008c7b194232744ff80b10ae518068108ccf0c02458c8b290a51d22409c2d782c5068918062478fdd1c723f6c3008f7e999f40e48ae91b92f623ab2666c1cf0b86019cb6095190db6119466684b507961814c094ccdaa161dd24a4c16112911dd6adb910526891b6e03386a72d0e34646788239041e59b45f881610ee906de36d8d8d036e325a664c26f0d164ada624c2bb06b1189e25086268663073c328801b06612cd64f08c4917ca31144208b34998b07bc9b74319a0d20c62520c1f1148133060fa8635016240d43b6431994460c645684cbda20a56da5c0c1cf292a03147814b5583ce53ea1a7c2e7069d2b0e5aa96f6957f05c408a8abf1afe1a9c7ef4abf820a041c5c04aa7839e603a07cc0f90a56593252fcc632021126e24c849b1fbd24fe12292a88e5b3eb4199471d876a24fa202ca5f235610148e4469988425ad2313c49f1fbd16261708ac2868f1a64847823f1ef50c8e51f8b6306462ea2018c039006210ea1a2c5cd23a50d061e391cc845352f411442178dae3f7a0e7c1cf112e085a0eec0590bda4f620ebd3c51a35073e6c181cf03ba349a0e7cd01252e517c94b946128de354410b85bd039e075c1a283411b0600ec10a8347138651c4042823f010221b46cc8a39085253dc0d54347842e16f439694e928e60f2c407869f2e1107ae20e81ea86871ac47404217842e37a2111c5b3279d085e10b82231b5a33341a18cc128ce34ec15e82af19ca33242528c0a842f01f410b945f00ee4a5a1a1c34506820aeca85947316a1085e111807d28be36b410b8de9018e34ec01e8029068a0d041e3862300a21b3c3b3876f24462034a6294991a760af415d83430b1236521a1cdc70dae347a111ccd91b5a0d1c03e945f018e0d0ca37835d1a760824014803d0c4e363c6a28d79078e373c11f822300a2085c67987671aca0774a5587508c4f36b41a3946f00fa517c0638d3b0686189cbd884030c51189e6d28d5f047e343c0ee86268c4700f401485b30b9a0f1c7094343a8de16fc1a283410686188c6c7947128e6542c313c13d1a61188e69d803d00520d741048345068216cc2e683c72e1e380c02884030ece1dbc3138623110a17a42f187a90d9e1a34a38949d1b290d0e69d8343068a0d046678ccd198a51c4a398abf19920b141768aa6868f37a403e945f018e0d1c66c80c71a7617346d685b3068a0d04014803d078e01443b788850bc61b3ca388d82868f36b469d8d61042e0d1c6708d73005200f41e3871c868f16cc69d8343068e368c65e8ccf28ca09046624d618b6634ec6b082451b46333a6b0c343068e369c6c88d61292237426c8cd3b19c25ec46c84d739a7637fc6b94e11853e515a448c6d728f900761e3801c900b103c448469984820914784401d805e129400e46158d2a164c30a459186ee20143ab880910f21a642c88f8a912309142f68059255222440474877912e3a622b9c73d0ae518ae31588770946122c8eb475d809223da00ec75d0039220e1e0803f110537d695a84b31c6d378e965963d2dc250326eed4d32dc24b2a004c5b50bde3e1c44392330faa00226bec2ed1af9002633680089baf00cc98b4c4386be310a6dec9ff132a14e45034da3807a00a41e3920d0c26380a3c5ce411cda3b343c58e9a9b1300cc0524d7b804e49126adcaef1eae2a426aac23f144534e6b1e8eeb270a562422987329a17)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5a5403e40978322025c04888e50965198633082e716291a1e0aa82211281107e9de841e81831ecc06089388c8b041c0848a308c370d5c6c342b98cfa0ae430d459384d228ec16d8a528b23162454b45678e7637522b2c7390e950f0e2b283c507863b222b2d18107923a6a291d54b175a2dec5f28271216d12ee6a89316836706cc6988cd90f0e12ec2914405880a40c22b1c4b92311158633e82b30d51131626290ee8a97327c8cd454784ae08d228cd21d2ce9145605788ac82735b4c6fa4001800204e227ac0011675127e0009398893300043c2449580024f7a234c0012801107e00087a0882f00043d141c78002071a20ac0010ec5104e000879e881b000438a4409800221d2203c00110e50f7e274892f12610ee638697d8872b11dc6698474871f1a44579437f81d214221bcc4d30dd6362a1b8d5030d290a8e12190a083d7249c0df8e00838b316cbfc8c4c838719e44a641bb9a020cca0d1cadd009e26a20bbc3cb26e900060008cdb2a16361409e8d28823719ecba1410baada12d468840f7897e15ca030c54f02c607fc0d54009857a5a52000c0091bee340c085800100c2376407b8daf094a1c4a07bc0091a0645dc0854061891a12446d7871f1a51000608580091a0600048bb8dae8003042c0048d0300c237bc6fb8563006603dc6ec846902360004694969b1b9103de66d80290b6a03dc0bb8379100648e41ef8dd71b9105de019840702ed03de0b881a31a5225cc6b6868701ee34dcb908c69080e37220bbd3171b91046e01780330ac611a4b5588330002100c4518dc91b6201a49358d9a821737dc0308def0b6a3794085811b1b5e1044b57885d10120de40148cda8237379408580611bde00246818cc70806108442c8dc8821737dc0048d030912127c2518dd91b5e042c694411983422f02085c03501ce331c06a97af1a4900260308df70aca37bc2da80091bca104c6d7810b092a377c4898deb1b8a336c4a18d84821737dc0308def001237942098daf021634a42e2930f0ace158c6738d9b02f631ec64b864514e9042e2098daf200a128c0e28dc9082e15842a5885d111a230c6a980730c0e217c4548177005616d4462810b0b2635b449f94d91b3500266fb80611bde06ec6ec81c31bbe159c00481191b5e07ac44b89131b920ed46e292551bd65b1440d4119837637640e18ddf0b6a01dc2b185650ac20db420a9259094a206440188090a2a5c843a987d510f23224b678c911ada12e422882a510c2515c6e2811b188900266fb80611bde06ec6ec81c31bbe16d42b38d2901da04646cd8245245a37240f59721301636bc6b684b9082a0a8c0048de31aa5070e0e18daf082a12641b88dea838706ec6ec85670aca15840f58dc90bda103c92a881f2472213c4438897076a24fc6cd81191a52127420484f4823303b408c41bb837636bc0e18dc9071e0dfc6f2438f882e20d21bfc41d198d070e0dd8daf0ace495440f881b106e204423484831bbe225c6f583b507960e3c6e241bb805a0e5208dc2df09e606ec0e1870b0aca0dfc08d82cb07264fd21cac4152d550dfe2b385650729071602c85670ac61034b5288ca80c337dc0e2837f00c20ee46d743e18a3206521dccd03076a16e446985911b9101861bf83b5038a01841e58d031bd637141c78813103a331c201841f07c23722030c37f038a37dc2b185611a06377c0308403083e10a41be8dc91bca0f8424a881f106e217423488cb0a8e3764b568d2880c3377c2de837f1bee143c6e483b900c2102636c8d8480c30ed42b2856109ea212c91c806129ae354a1dcc49d2a5a34a21bfc37f1b5e201c6fb85b913e6102424f8de513e234a440389f31bee16e4204848d11a621346ec8c7f07725fb4a2e4c7f8cca198c6b283b99bd60ee46e249f3838a340a426c80706fe07144f98df686e315942b086d5078613d4426837093e7340c6d78ddf0b7212642044807900e37224f8c37f100e071440c8df69197158c2b0840d2d4d20666818dc91b5e16e4252840886ff201c0e28df70b7a340c6e4881906fe379240cc5630ac210341f0881f10ba5b4469484a32d4d201e0e28df71a0616448c58dae8b2317ec2098de5084634ba209c5630ac2232c209849f100d102620483e1103236722a2c5b90b2107166fb81c519661512389cd2d1a5115162b185610c52100c213842f085a354c6e48daf1bca018424f881f10ba15120e2d40b04c2182c03b8c7713e2071403385fd2602337401996b6838b1c4c2b381bb038a1c2c2b089f3250632024f8d40b18ee01dc30587130ace158c0dd81c50e1638dc3148427247e38c44f8928318fd38de130940a9c6359fc3808c77266257ac7c643df880e0f7a709c04f198a4d9c0a44e09a85e58048444dffa0e6090c8c0493b80ae24ea5cad5af17212c5e58b91b0890b3eac2428b949bf33aac75e8ebb1c76388c4028e84835b058419581ac9beb50541364de98eda55ec67e4dd583ea59426e8c1a52565373e02781ef10ce21a43c7877f029a0704662439987320f426ddd6e314dd36ce12f8b409b5b181425a4d0b85b62ab25abc2e105b62d5a55dd3e1045118ae685862b15763f7a6d3d471147b28f44e1464d8c9a096a685c62b1fd23f7c2448fe085e3452421b4139827204f417841cf839e342a6d2c1cf1be934e60e78d389b47073cc164d99839e) (ReplayFast.packedGroup 6 0x122c13386530b5e04f47d582450a7a0ed473d96bf058651c229ec211041e0e1228ac24522f1122e32982bf282642dc16291d10b5e119644796be83770b440dd427b858a2ad20ddc24528e105de354821100fa194c0dd8897198e0ed42018177057e53d486190f5201e43c487985b50fba16320bbc07d04ce098435481bb112e331ca6d84031cf60ed414c8211041e194c7d0817721e6119486182af21ea16d473a900f21e2424c13d813f0b9a54fc33682eb21da222443d891320ba438411b85e916f509ee87a900f21e2424c2da953f01be19b4b7e827a88cb3e84062831302ea09141608a23198e06c44f593a90aa2276c232983b21d911966638913091505de663978f29b60314a9e914d1a3251fc6e182371e0a11940bb90c3063227ac245c4d12ee91196876920b0e924cfc31c90c283773c84062d1710d5203143a18cb31aed031613080c508ca02549d486a92f1200cc13480e700ee01f41088699085a10aca6d978f24f65de499e848b09a63234b02947f0375122e47982110a2a43b4489875d0a12235c6b886a309a206ee4ed82c0818b119404a93a90d525e24019826900ee59b40cd832d00fa1714216826129b65e64479848b018a323428a90ec818b4c44316955703760744062927d0709122e23281a704d201f434c842d2f1e4cf404a80330d52536c479966d2f325e249d480e719620984a0885c5055e0cb40cd9311062601dc32984d3091600840e8976f25ca4bcc34484770a7a02a428a8fa121e61c544568be906962f345a38c83195e2fd43fe81232b1d2fa6af390f51cea43c48708dd518ad22b660d8be921dd1c567d082690ca61c5487a8e7521e243844568c578b6a35ea38ac7412fb514563308c2d13861c5428a448b8d5259b403e842d08ca0984a0882690d321714157819b12265e3ca6d82692ede4b94a9592f301e21a22232c267006609a498c924b08ca567c03e96a32f1d11960198269013e01a40f280a32632492c35480e700fa1714b51842b04c2536cbc793dd061e0c647d58c5708ca0f2c73d912d25ca06dc97987490b0e13dc2d281cb08ee3bec86182290cc251c438f848b044241aa232c5c508c9315eb508c45836e44b218dc31328360c6a621c1df2c3a18aa618d75d20912b96572899f15a62a248a58ae697cb3d2c7798f4697bf20a408a4007853e001a386c4d90e1904c609892e696f708246214a978e422dea2a3c00f152d01ae0358546869f07c41a742ff83920bfa06ec2bb057a3f7a02ac05501b916161af8584975b090c7b44b9f801a41ea5cbcd8d03c5291e2528a4696f71c646ca410f821e37325b9c24316e52dae2018d34967b35e42b44b3b8b36414a592c27d059d2c5625a86a2838719dc0e14a99866623cc6d182c0936f2a644db49979152020c044899695e70ca49594aed81024c74570d2c127492b7e2d783448a87150c53a4acd94d231b46344ac7aa9a3eda562c4fd0dc92ab627b86e4953b2b145738ae109ae2b7a3b9c1b10ee52a5e00d8067205105060a08a97027e43b254bc13d02812a2eb2095431bd929562fe8dc3046d294eb818c3094a30b8452a426b8e8a09aa51dc5970b3e60d2518c9a915ba2c2c89f8b0c942b1d34102930d0b0d284e7c890ec93e7352cb5c91a293e315642194973822a07ec66646678e86199a343c7cb0fd61a1a28fc51f0ae525ae2df8d9e8e571cac7d0494d8dc21b8c6894943a75e078a3b9ca5114d11d661d784fb07651d4636088fa87f7049400f43f987f23e0c1fd467f8cfe25321b9c35d00561d643a887731006022c02783729277031c49d808a90170f1c01485b70f62488c405887b06ea184ca9f41dd86c20772119ca130465214e57b8af5153a214c55649418e761cdc566493f9bb62be249cc3eb1f69001e3ea9223058a32fc003821c912318dc057921926be094a2f9c3c92001077601285af03b9127e2f9849e86e316c436b889105520dc22a2c6d70a8924c620b87cf04a5237e173930691a74acc28440838106021451148cba1ae568a462d4131b81230e31a86371b66606c5458b2525ee2cf2426d477109a18d47d44645822a3e843229810915329a48738a22911b3144876488785520a9c7ef4875862e30ca1eecc5707ba3262439c437198d065e0c5819703c5217e042937e90bb31740278a0c8283397c0a08e6890b35ee40d5484faf96149a07ac0f52aa921364368c2d28e24bbca3b484b9fb243bc09e8eb0906f1cdc8c7483599e6066c6a2483384124f62372c3d31d720f5437296a1085245c2372d2a5106609b48aa883311924a9413688350dca45b42c085831a8e520438c87170392073431495432c820ccc3c3807506fa418418889db2c0920d641992a504da550cb208d110bee4182372c83301d21d1473c8ccb0dca169c2fe906090670f54b7284292769207639095129037357c46f96f08ea725ac57c471f8ea61c7a241cd2508f20b0223fc47f236e120c8e548199a3a0b4234cc0350d31204e7ee90f3027a3ad2408c1e5249640a2403d2230faa341c9ff42f782aa071c3f782f68f470af458047a19a22198c3328d86835b07f40d64233822a3f7a0b4c319186e05a43e485ab04664e023cfcaed05ce2b1a3c2c5c319fd1d8e3898c348ea70b9c50a471f972e2f7a38ac74129491c4e18b82e717f91c3609295148e172dac16b8b9e8d53)) (q (ReplayFast.packedGroup 6 0x2fa260bce2f25a928ce083810914651a667908175218515262a48698957f041455f4bf580d25b2a1eec3dd1f412fa6c1a8b509787485475a46e9abee3ad2249ce91027a3ee20efc6e903be03b424941478192051a57dd2ad16812676064817c8c2b27fc1ec8615133a328412e95971682323cb828af8933b0f6464e461587b2327465083d9302a07bc12e8b41189a02bc0278afa87b332841ec89ff0c2a2f0c05782510e8e33143bc87cb255a0b8c4ce8af887b30f644ff4bc3aad631321eccca114ea0f64959832915f22fbc9b5861487b30f6453a810517110f6608a92b31f420c4c53a8b8913fe079c16b8bc304ba1b045a08af907b202bc0408c4d009e1ab43be877b0f1e1e5c0c2817d0a5e06f467c84d3029126b60fb88d522a626b25e6d21311d52e8e21380a29347269c26b89a28e2b0e5c38a45f38daa17ca24dc49b2ec111b67d58f31224e44b42369128973f348c4f48e35094a128cbb889e91d2e38d25aac5cd04452c5e37284fd01d115ae0d8856a8ba3174419949b983ce07ccb1746b5822a26e47d044b78d6a173c25b4abf85ca3e824dbcabf14d10d1e4db83471e712a665d18332950b0b948764233927e08ca4dbc34720dd0eee1dd8f351cd50eee1dd83c7215526ce2e182b72a1d25de210844a8933048c24c496383e233bc699494589ca313248bc91713ce09944a24917928a316c278826718be59d443787ff122d251662d875b1811245eac887c59812097456e9705166d1f0e31a873d27e11eee3dd8a848f0b142424946058c0a26ca2b1c54d0b01150e39187170f090d364bb9844849f1d1cb484173848a3c020b7ce3325b102de18c9765186d004e13282692fda4ed40098d11016e52041ea83cf16aa109c0b793312d660e2426980930132026c03b964118ee182c2df93b32c2658ac12f85390392075466b8d8f173e3eec2818173302e4cdc12787350e321f0c3e288f310861fec114834d183a540460b4539ab3e4d320b7d3b504d2004c68880b729020f3c1ea8099084e5fb4b2085bf2766584cb15856301360ccc049809901aa035c6c982c1153203bc0b78962816f2d5413493b5016e10cc14bc5fb27d902de9da826526762d541348c770b7a584c05b89452832567a05bd3b504d22d544db85bd2d2a150c1be82652c82512418c80b7052e311205bcb55276a51241349613002602dc8968203266e245c38c88fb218628e41148539179126de9da826526762d541348c77162e16f41be85d12c26431c15789b6962f099413480132c820f541e78297162d2d5613480132c824ed4214842f07aa0f3c14b8265162f140c3a784bf0ccd158e1e78b170ac6544a58bd3b5085e153499d906513350a5e55682032545004e2df93b5052e0f3c1be8013276526de19b8d632a225ca2009d3b5052e0f3c00992770a86099456280b7a76a0f3c216933b2bf210a463b80b7128a043c4db81b7063244b24a2cffd29ea5ca214bc2692fda18942fd962b00261bac5208265158a59049da8c770eb2136c006801728325ae43a893b3052e0ccc4a28b16852f0b0414b94eb162f156452fc1b71095004e1328ac504d25fb4b2093b518ee16ec4ba981d2ada12d41ea8429085a4cec00982bd2f564d340db831921924bac7444a4189f61baa2a1c2690b7a52044648429267641f229dc53b0a8526de18797e71cfd265e646897da28243b2456c47f045119c63388d25058122a61328b50911f09a49e6488b865a20ea444ca5f2fd12156173812310aa18ec52082cb20ea346a43fc2df16a91f764548997136d1f6e2018629117d1eee587869929165c14a3146898d120f3a38ac44b0d531ca438d86668d3352d45c946898b7a2324ab6844a8ccf16fc6894639a12e2be230ac25d1681107e0aa841e8b1f229c3dd825284c7098c76d8f1f1f322c5a2c6d2d108f25a0a29eccc7079d136e2cf84da88ff11fc7e0448b9df64f840e5937b0a051196a8d86668547087c86b427b85520a7c82882a31e1909e69ad8e6c83775a541ea41779dc2383487640c5818a194c133807d0d5205dc0dd827908ca0aec15e82af0a7a0ed4787858d0b5e09ec2c7935b0c29119613c8211041e0e1414c8211041e031432983b51cf6122c7158e171c3616bca9f887b0faa18e42328e2c8c734534a3f8e1912fa388a245c3b50422122c2c685af0c2a5afc16f82db1869185609e8ece8b1f04f4768458d827a3b9a245c2bf28263ebc2d7827b08ca3bc49ad8f0c88cb1b5c5868c350e260b6c41d8bd484f73c0485b82c52d7d09e60628f62837705dc35481bb239a3acc13c813d1fb509e610894f52826536c897903f21660b44122827a837705dc354820f04ce09e4232953d229a536c73d8eb503763a0a232ceb71c8e173432986d70b62177c43d80071cf63ad473282af09163a0a13cc1770d5209e4232813d1efe0afc821446582ee04f4232448b848a2c32232c1770dae09e4354846505763dfa232c6a91cf641045868245203509e60bb86a90532084432985cd04f21b5c2d885df10f6220443f800710f2222c09e84650916504c7d58fdd048a1852245d0b50b62177c43f888b2a62163484d446585760abc7cb427982ee1aa414c8211041e01f4329848b057a0abc06e90b701be0b14a6284650f5e163c3ed8278891701f4354820f042205dc24595f700fa1aa4107821102ee) (q (ReplayFast.packedGroup 6 0x211eb1890f28b5b16b413480c70b8a124c1088a53230a39d4b4990f0903b56a4626480b8b8a5b421c1c01307051d7e087911a8eaf42ec12190568e933e4c77282431fed032e06590068e870c4c18c8c3727a6142ca3843dd888252c41ee472d8606296a393d75f091a12947ea471fa78e4cf49a7437986f25702159c2b32a2d1be614c893e8d8f347c199466b9016531a2f9c8bf087631a21b8c6f91c423c8409e8edd00720db47b38f211ec6547477b803726b617d4789403986e23d7c01c8edd027e388201cd50b1e7e31b462e80391eca3cc41b88f5f1ece16d479086d9055238843358695114a1d5c7b185f31ded19ae336866b1e263d7415a85e686e33cfc37c85c50d8e3d9c63683cb1e9a38847b18c5d1e623c841b894130ebd1be6a8586c79dba388409e8f208d8701f4314467f80fa16fca77466580fa1892331c07d1b41198603b80c90356053c0e34621867e24c220bc33f016658543e784168c3f0314adf461791ee0ad4393456d84220ad4c1a448b8c2e23da241c96917664f842b88c4f25ae11b67e88313107630e2062c07d018911962dd807d16b2590439643bf80362a321dec96d17010de61df8e9f077a3aca0e1c2af2a2d06d610788f281db09fc60793f280fb46d403e917081d314241bc90ec80fb01f4074861f23b60f2c232862111fe1d0c33188952e1103a60e180ed06fa10b4214850f091615b413393cb155a5a5414c8483036a03a485c41b5836a11b2245c6e50ad903b61be81b908ca5cf4076856d04ce10a49e583370532143c1999331155a1d241b68c5d085a187c310848b0cc6357c7f78229257915b633082670ad91986214850f0cc6199459d894b01da0f2c363881d0ba915b633082610cca198c07683cb06fa10b4214850f0c3e188446b856d0cfe560c1ce881b1e0d19fe0d8920f1e0e1b0c96e4661836e03b421684290c3e1884134848b1ec2369c87740ed8cc2187c31086630cca206c0768f3b23b6070c133871e8cc303b41e9837d0852143c31085252efa19fcaa940ed87a60df4214850f0c42098433093310df24e144c080ed0ee919861be86210a1e10b430f872304ce476c38b8cff04c21b94214881b115a211c33090ec97570c6480b48ad8c420df430f87230e2e206c9d982611302560c41d88ac9303143c1be8621085a187c4c088ad8e46099c310861f23b61c5c67f871f8dca10a442388ad21d919869c28981045251c4330871f0442422c8428489210d211e13086650cc6187c31084d307aa0f4c287948108520df4646977d17565cbc423856d19b24e1482f4a3593960b6c4ee49bd937a28d45854c9f805e2d523afc66d1e25048608f81210ebd148e3538522993305540e3478da57e1e32648c3c70925323e71284a51e3532269f08479257d320e9f0847927e64b4234cc6991f4116de2db85b323990d061a08eb492e700dc4b94a33822a3e845198dba9903313c28390ec985730dc0b08308967f0b845684b15820e29a2567c269185609a41738cb494f72af4b008c32849b087c12644a9820e12a2536c26921120b6c4e9861317a503d625e81e301ea16944e44a55857e4a824d6c5dd14f525062d7802711050f861f0847a8d071cfc4a08ace8c7b5c34373447f9ba2228214dc04f135900e6a4085bd261e143c113950b002654bc01c9695282611fc3418ac5148249dc23297ed2a8618f496995132e1606dc7b08a6d05351a0ea9780e888ff0f4c83386eb194611fc07697ed0d0619fa113c1b5226244bc2d785c5218644bca8596952826406c899919f0532089c84d41b5a25e0ed42de90c32a16504c0da463da8262a2caa197ed04da3084753831881d31714a0994f9198e542cb4e948100260f2c01c80e90c3e1994331826704c22954390863d06324e14901920f00922cfa52acdc314aa0c6459f920f002a2c520e1c5bd0d46070c68840ed81da6094968461584ca18524aec2d712b931b644b8492959b3acc36b8e748a7714ec5664c5d99ce124a58ad20300925ee2584cd252d722c2252cd2b9162926c6a8d969119ed1ede00980e88927434c62e8493214a32047dc950b29ea458c8b38e770b5a409c14f82268927317424987b7136232047dc49b1806e460a3dbc4931e7e31748698c811f72542ca7a82bb29ee458c74891671cee166c8b290271362429439295b32a9a0b0c83882eb298a1edc52c49b184de0b1414f935b17264afc02789b089273174869811909253176869911118ba31b479f916319023ee4a8591671cee16c48138c7f044e429263fc0e700661c940e792c898db31b48b285bf21a6444462e916318fe459c73b85b119023ee4a0990a5044e409a640ce91027a434a63fd0d32a16124a636d0d322220914813849322c616bc8698c5d2a16459c73b8227214a0ad455242278cda001c1134c5d85520a9c8b3950b1f7100060a1800097af3d0c9534aa3a2b230d23ddc8952d111b5616d8a3e821725d42dd810a893b09a4707449b89a61b543758b0c869b5a5424d811519d61c6412e896d292a099413386eb2566039c01b94f928b20ee44b2834d17ae2a8cc1883d5048a2acc3dd449baec2126c8b3849d1f71315e7418e391d6a14547104a5184b2360a303cffb1d59168e30385a2943f287c1728a50988b074c0ea8f6a983b169433c867d1b8519dea3f86a30cee13325f4d4052772) (ReplayFast.packedGroup 6 0x1a0c01e81190ece2b4491194c7298a0074ad64119800e031c02896970052009c1b884931f4202de6c98cc6803b1954be287f911661f8c3fa81f1041236042eb85db0bb2488ca6281230d620b643b4863b003e101c33685eb003a2dec3d4849321c20f2c48140a5af72565204bc097076a34843608d751a8602e49f0835b089a57e40348a451b11025e1da8e510a120ed47289701076a34846a180b92c1e113c01988fa8047059418c4007800e0db4011801318d9008e73a80071d66008c04b8eb7159a029471c82ab1c8e42bc44088790d2e128c8bb8eb0814b31fc723935b1cc9025e003825f00463ad4a418eb11cea5a5415e950b056e391c7418e391cca05e41628097219e331a04bce831446090472a9465107628fa011c0072bf24cec0119695057a542c0878c5680473acc73a80071d6e5a54723935b1cca0ad415780a4800f09940038023177639d2011c0070926000c05b8e75075222a400986cf1d6a3acc3098e4716aa008c016802f012e0dc408c8e38816f000c13480b7000e39d424980b31d06083c04b886d01a6142a04bce471d661734741825f09261b3c111802d005e0dc471c80d501ae542c63f8d8f1b2649dc87f8dd317d5001e003849304d2025c05984030c52001c24980970166100c9478bc3250a01a40d394bf0915025e003809704ca3a0c095883b17d504ae10780d310760c62069d0cf271a5eba04bc007041e100c24982690c524a3c5e19285012e4c5a05bc4030c2618a475a40b3857a0aec1578e751d6e38e44bf8e64800f124c0018007016e004c75a80d30c26099412f8e75025602cc4b0412b9d6a23e416a82cf0d02061c2598371086a090cb1e8e5481a7124c00380b70026000c1328e75152a0f54ab784d301663ad4189840317ad02de13280b70b2239d205bc265016e39d425d8968816f09940018eb50c2639d44b480b38d9e0c2c7598e47193e38e2003c265000d02960698c56800f029400380b71cea542ca8c80b31c7102de052800709260b0c0638029016e40fc01e80510ece488c9ff82190b8e162c1288ea12a16170ca8c933b01a65ffcb7c963d1cfe0c7205bc0290586031c049900f2a1654647bf80b386e257e4069817506b6287a052c4930586031c8178e83225e00a480d8093ac3e5312003c007012600cc0528c37012e30aca9d40a5839e3002049c309186e4d1c0fd80d3006e1fc2003c2c3092644cc2dc912f1d0640bc80d919f0689000e134800304be0994049823f000e5a545af86c106b635d409595f911f25564019951916d2029461b92771ffa01a4290400784d20994001820f01661154269812f000e1b041ad92bf1aea04ac3a881d32bf20adc157955900ce1b9c05b8745205e3012003c12f04d22c2c04980b3092616dc14c823f0312099400186cf17623c6c09e8e471d6617342ef887b11021f5443c8203222a037c00382c51d6e2e9413a82bd062e40ba101c49305320adc64786971c4904be1348265186608fc10180b30422024c132800306b604bcafc445583121dd2059c1890eea09a40018897194255bc663836d047e062413284d301661a2c00482b7219e4afc6338593179614fc32384a88167225c1e5800309f6134c1348b0b2ade084411f818904ca097ca8d83b72da6161c22a8c8908f22f2c16081f3062658045958ba5178e308c608833f025202cc422884908261f3c0a7950d2c2a087cafd8bdc8b0f000c1349277112e3284107821103123fbc92b83872bf24cec296858703f6034c7ce87f08b0f55bc2ac423f8312024c06390f31cea43c47d0888f004e16bc09f90ed248a244c870418984d20994001830b03125a545af888e831309a4585800306161c94049825f057608fc0c495f926761d7c73341899782364c04881890a790c2e1ad92bf18fe57e211fc2690006202c4478265056a4afc619820384d24a2a049c26916160994001801318ee16fc04992770976080c39294f510160c2c4478bb122de40bc11f8abd093a0dc2101c013115a004c44b8202897709a431488f906b5080e2498093002609a413280031942323c3938c891761024e13480032a161dd437186e10ccd000e13285ad04d2000c52994770406161c30f84bb249e00d48b5809311e6577c39486c90a0a58fc1bc458784d2000c5299477040620fc12f85ad0976035c2c388f9198d161e13f8951164a0b5447b823510ae247468e44bb84d2000c529947704fe080c01d88ef27c257e43f8960f164a07ec5678cab14f5080e134800328ee294c41f825f0b5a083c9f0827f11de080c1ea84d3025e57e43f8960f164a07ec53d8ace825f09a413f820f092612ec09788f911ca5564c14806910325b3413e8abd0a43304c7f244bb81ae0f3c13f93e104be09a42598951059e3bec16a8617056e1cb45918d1d2cd614843dc8ca0840709a4529820f28ee187c6908e511a86141c101960f089e437c0da88e50e32347425d85868007223c45683b504d22c2c2d6883f1cea43cc0639695201e43c414c85cd0b5e178490696bf10f6000c01382c30faa3e8439294f52a16424c86190f510ea5cc2447c8a5201d20fe00985ad04d223fca3b861f2f66223c1c1896b1a4220fc6a1488f84d223fc529820f28ee09fc47780132bf21fc4b078b2503f62b3c4478a7a91ff004c456d00f112e22968788e75018e124c8c280292f05)))) (q (q (ReplayFast.packedGroup 6 0x10445f58fe48007000c0118403011a124c00e80c7000e04f4014805b2a164a847018899000a20343bb801302e2026c045837080270234001801d0926100c0118007027a016c00982652a164a8444c880910f2031c75092c9240a0234950801d0232402482188df25f9004e009843b04ca069432140138576026c60040038b7e000ca7a802308060234249801d000e04f402d400384d2004cbf685bf0c4a17ecb15860b0046100c046801d0006099412f80072be62ccc7f284bb02860514b018bed175e026c37897ae80b73f6cbd88f7e804700740468493004602641328403076a348402d8e5127d202e406981b9205e097c10880b502d24f0a069cc3705ea40ba05ac3b51a42016c05a8403042206e4ba880d50b5502661da808d003a124c690802300b6394420183ab075e12fc25c800d002a005c04c80d304ca062405a902f186e084412f85ab0df63074abf40d3876a02346908e5127d212cc06b84b9097e124c00e8599042a099406980b502da06e48178743287a2f040db85592f4d02d619980b481a7166437e86ff1a2902661da808d1a42008c1d78015001a568c02d933b01b2080404c859920aa085406985f93011034eacf8539016b0c648174099811a0ed47288d2100460eac25c8269075e568c02d93e927da0364100808d09260dc4016960f076a34846a18e5109a6100c00e8003068210ec7d98c930e7a235478d8863027a14543e58ead039e5804247825f164d016e0fd809b19da4cec66a4023811a09a42cf96410046016c04d80b52f5d016e00e808d076a016c78d813d1a42008c6a1826504be09a4b2085a10b3e100c069800f0022026410782393012562c62b40d3811a3c6c2cb8493003a085406982af02c9034e00e808d1e3604f41da8d211a86124c13496410682167c62b85572d8e2eea02dc26504be023424982692c820d042cf859729ea542c01b9389282640bc069812b063249dc6e1402384ca097c1349641011a34842e385a10b2e02e4676962b07460e9cb1e83ed00b653d401b93890226008c817405b811a124c1a0916f0bde082c2db840306ba007478d813d005e073c06b8099084a00846ae97a701de3ab4250805b253a44520e7c0c706e2315c9158b728313190c19b82af0311059615e8165222906e6157864303130af40bcd1151e3605964bf8e2481ab0facb1540b7aa164734a1f86232081023601d969501aa02340698cc6811b023413281650631023644b83b5000e02dc1e5801301aa00ec046801d018e44bc7d5901b02f2009c049919f058a453484d4165912e0ed400380b70796004c0b280d504ca5a54046801d018e20eca388a3919a244bc7d5901b02f2009c04982dd260d059644b80d5011a331c86786cf016e099412f801d076a004cab783cb09f6001c0b2817906322004c0b97a71b5220aa0bcc0c7225e3eac8988941223d0596132803b0b8a5a540639177070e15641b8895b004a0c648979131223e16bc44140d5816e00ec2e29695011a031c663840301aa05c4196809b2f5e0dc403583cd112e244c1da800714960094b4b876b1275035644b801d011a5a5400482af04ca035495f951b016e134c12f8003076a55bc1e5800718ce3eccb6988c3157204f47bf80dd26b63e5a06ad695055e0994046801d01aa0594134838322da556a06ac08d003a03540b2c6e902570074134812b21020464551412b803a09a41738ad12112237c08cc8f9059d035613483832676174205bc775011b023405b8370811b542c046836d18da004c8e683b5000e009400e80c7287e47442d8888323220f2c0a291c2811b097c06a836d18da31741138245076a001c01280c7011a41fcb1e91a902560462046c0d506da31b41da8007004a031c1f2808d025716d4a8591ce81ab0db46368c5d044e09141da8007004a007406385af0232099412f80d48233534420785ed272d03561b68c6d076a001c62e8227048a16bc06a80772bf22b445dd8b3f1ab60b9c55296d9064a5bbc18c40d5804a031c01e85cd01265a5c161876f110a178c367826528e1007608c812b06da317400e90f11cea403c1b881190256002487a9695055e424c336803b0b8a0354879825f1f42037c09790e52c7a0e1c42384c52ab6288a097c20903b904ae06a90f31cea0074807803d06e2031c249918522f5046606a90f3003a0dc499d90c302323e846e68514823339d4807803d21e2031ca85803702325a54a2c8493129e5c3a08cc01d06e2542c87a803701aa430c879825f267657e414c810f056a349484990eb0cda038c3da97410f4e417206ac01d21e2099499d95f91cea004c06a8c6d29f253dc1e3810f17da430a06ac0d50026225c73a900f007a43c406384932fba5c3a06acc7720ba0994134950b12ea03543d181b9057a368425d80110b4a562a06ac01d06e24cec86186991b9a355200ec01d01aa43cc2d790f081ab00741c184930b6643c200ec0d521e239d4063900f007a046424991851d42188ca56801d09d643b200ec6cf0806000c807826500390466097838321e604ac21090e50bda0d84215809b201e173473a803d0412035c063889712262f041da90e11f4204640138767110612b43d486cf095619a446b8d0f21d6213c2318459192d04be095809b17821dd2095c5c528f10076269801d0c264ed4879401d84d22c2c2ed90ed000e) (ReplayFast.packedGroup 6 0x4f8407697fd22823202378c6c30dca1bc4396c07d2fda290a37ac4030d8519e61ab87b6859b01f4aa1964103a60b3473f83571a25077e03e97ec81db01f437293e104da1b0c37587b7066e5fb433c80ed03be16f41be956d2051077e0ef81a5191a5ff44be41df83be265a378cfd322ae592c9528fd30dea1cb49528fd30de22ac4ae9956924a64dc4145847a8de311e462186f08e5b4a947e985812b321bd62a68429022a276c1c592530de3450444646e98e8e344a36fc5db2c111b76361842329451ac6bd496748d3b11e496982c08d1b14c437e43f7973a20e47b843a58f660fdc1d297b918e919e68ad825d2a2d127624e8af51c162baa085c07d021515867ac81bf2805143603e86252ada588a275c72d15a912ee3788ada89671d1c376448986261bac27d87470e8a134cbee8ca1193a311c209c6d529fa373c3e7440d8cf249da1e0c6790d550d0e9a8886711661f8c278873905be048c3b48343199248221a8c67928890d3e393849284c3464c2528fc6842f410c2528f7e829b42dc2528f968297331c7ff89db08424cc2094cfdb016b085c7d04087867e02bc20940519a02187a01ec26900a209d40a5803d0f2602d4134881d0d6222e436f85db079a176491287370246212419e831304ba43b424c840709ee18dc1d3856103ba103434684ad26a604a419783290912116c2488203089a1e640f386f500fe021c1a88790829700f43c988b910de09d405a826903f61f9c39c86b10dba0e9c2b08953095a0cbc101403d84d212cc25d8275016a1e4c0e783130dd20d3c3fc88311172098401e805189d60e9a01ec7e30ed21e3c09181f10e7622e4358833d0296053416c8e050dba215406f803d004e17342d8866d00a21d9c3ea869d0f525cc437a840c84c30d3c3fc878f024607c439d850d09e65394111814d00fa0f0474781fb2d3e09841f29359080d1e4e13483130ffe1e4c1a781ce903b099c11147e789ca0e9a3c9c275016a09a43f38769103a080c09187931fe20e9a40ec32f065612b4138844c816b0b7c1344003800602d2408c003174520360018a34877f000c1df480b800626f238fc0030e3d0ef600183bc9013000c5fa480180063ba21ecc00307b11fc600189b88fc3000c4d147dd80062c5a3e7c00313f51ad600186b48e63000c39843f180060fc23dcc00315c91e9e0018f6e8f47000c518477780061f723b7c00314e51dae00188108ebf000c42e41a38006068a3a5c00314791d0e00189de86ff000c1bf472d80062cd2198c0030661039e00180e68e57000c8064725800622da384c0032b491bfe0018ac68dfb000c61045a9800616a2378c00313c91ba600187e08dab000c658469980062ffa34bc00318051a2e0018a008d03000c52741e580060792330c00319e919560018dbc8c77000c6a2462980062552311c0030e11187e001934e8beb000ca0f45eb800653222f0c0032d95177e00195808ba7000ca4d45d180064bd22e3c003263116b600190e88b3f000c6f3443f800610fa2c9c0032985164600196788b17000c4c345878006270a2b0c0032bb914e600193108a6f000ca45453380064f5a050c0030141027e001809e8147000c051426d800609b2103c003040d148600188d88977000c47144b380062382256c003137d12a600189b48943000c4dd449d8006268224cc0031351123e00189a488c7000c4d3445580062702227c003139d113600189d08823000c4c1440f800626aa203c003135d0f9600189f487c3000c50443cd8006279a1ddc00313c50eae00189ee8753000c4c643a7800627fa1c1c00313890d0600189fc864b000c4fc431d8006275218bc00313990c2e00189f685eb000c50142dd80062762169c003130909d600189ca84d3000c50842658006264212fc003131d08fe0018a0c8473000c4e342238006283a10ec00313ad0866001898a8407000c4ca42018006267a0fdc003141507760018a04839f000c4ee41b9800627b20c4c003140d05a636082d282cb19b492088608287041453a412b853204143954119865647fc171410f962a31a2078c5530c8903be50984411f4603c41f040d98676326206bc5370a66327206ad5bd15ad034e054874a818f167c2d283b12fd102e61628043043902de1dd90a921460f0473040b5812a081c4a8409b9c5209147644099922e318204bc81d18b5024e0628c5e81233b8c792813d1c4d023607d81370cc1022e19e849880b71b5452b402986ae52ca011c27f11ed00762b0835b2421004e25f85d2800f2d5c5d082d716d900167c282451d9d000e00182690c520074046800504ca001c009800300464e24561859925125cdc4b94023800e542c01192770e4a0014132933b2bf2000c15d810f061a00a2011c0070e4a00141328003011a00745a8886d28e20aec9448ddd1ccd004e01b95f90bea0b3a003c08d092600141b8802d003a031c0098007027a3f6c7bf809305be188a009c2650006023413480970c52007400986e8800b000c046801d04ca00140118d89297e01a40458cbd0122016c0038097187e348202dc493027a50a402d409180064ed2045c265000a008c5e040298632004c89840238066000c0468493003a031c048849d11ca004c37480b71d69004e00e8a6d1775001606b803300060234249801d09663694678816125b6246cbd3849d0dd2)) (q (ReplayFast.packedGroup 6 0x1b0c37582e9092e10b4b1f8c190f6e0d5c69d4497813e0e6603e85bf2ada590431285fb00ea0f54b1f42e980fa16fcab696410c4a17ec03a809f0dd6083cb6687b72c7d03e6194835706aa23a204fc07d0b7e55b4b2086250bf601d410780b30d8658fc26d83cb013e27c203ac2e9056e01f42df82bd15160afc31285fb2fda584c97d82970166042c68c84750e8e4cac30a83590ab207240e581cd01f21d7403a9481073234845bb849685d301f414b86c3080612a4197932b03fa083c17484bb21961edc6278c810852457c81d8eaf2f62470225dc29709520cbc99586c305d202cca40842f07a634846278097237d12a625483b501660f3c5b381b7207a472c87791c726b6212c96490b0895314041bcd06706f21bac63044a198860efa21ec4470c050fc628c979a877f1bac0db902319450a5e03e826d01661b0c03e829725f616fc23597ed2c8255b431294150dfa083c2fd822f112e128445e88fd16120efa14bc3f100fa10f4bf68bcd2c820ed405992fb0b7e083c14b822f0dfa466c05f84a129ee47f447e8b09036e2eaa250c07d0b7e4becbf686fd016611d43618bbd2d9a1cbc2ac81b706323a24864849f827a3eaa21ec07d2fda02cc1f88475179a16ecaa182bf056e083c5de43f180fa1d3cbf6964125f6199c1f7827f0d990fbe03e85bf041e22f437e422f80fa590497d85bf041e0a14312944d045d0f8e728837598960fc41fb42e980fa1edc27f419380fa5fb4b0981930c4907b628180ec816702cc03e97ed02d617e40c9c5fb2a2505ae03e93ec81b717ec1f797f6818f01f497d85bf15320fbc31240c18c2a2b22059c6c30aa210a4201807d2fda5904060801101b6006c00b819308f24b4c28b92fb0b7e4ecca0b956d0e3a008c0b5869d06260ccc1ab83490ae6031c36680b30c2905367ef8f9526b63df2059c2990926085cbee814d01660b1440387e905d105ae03e97ed0d8610a4201974502160f545bb8fe481830304361807d2fda4b44b2084230b7e266a060c0c10d8610a40e981d502d603b403e96410b7e1d742869304818307b4361855100fa5fb406092d10852108c2018503021649dc29681d502d655142df86fd05a718545328fa31c863e04166d7b1092507b63618551006e044a0c9c6c300fa59042118017002216fc0b3418181020dc2063c6c30aa214bc03e86cf1916031c281818103da32840c983a683db01f40f681932c36080a0c9d0ed0d9e182c96786d7032507b6b0d8a808327182cbc9912b238a18bc30d8332830303b4876807d0c162fec524844d17de4b3c08386d72e55031e36185510a5e322c367850321da01f453e8cb703f62fdc64e81e705ce05540838c2f030209743ca8b0716921f2c9f140c18e0205b496886dd0a5100b6076802980fa0b3403e9641002600b40148297018100a603e80ed005a004c2df93b325f6189400690d704da10fc12780c7039a00a41ac402d805a064c1698e25005a064c16981ed172653e40949185027a2b32169c6c3002616f421684292da214c42864193805a064c0f6c1ed2d2a38920f6d4f92d2a46141558f1a832700b4361840300fa03b4b208013087a2e4c2fe81ed256622841028429085e108c2498d2106e248fc9f4880b0326176c83f91cf2352523491c880324b253e409441ed80fa2e4403e95fd01da134c30585db0cb622744358375287207b416943759d66013c250402d80fa004c01683e306ea09b21f1c6c312661424076402d802600b41bac0c30b7e1432016c02d00fa317c55080ed09a6182c13688a1166e18dc32e889d10d6316c0f68a60805b01f462f8aa10d86100c009843d085210bc211849306e212ecaa5802d0c1643d46f991cf235a1764369805906ea200c91c83e30be2127a060d51b01810b362dd894d0d4d0a560e88ff880c3110496986848027018414a8013276600342df969501da01f4ab696412c261cb47fc93e11b2e0f3c282401380c216fc9d98295001a5a54076807d2ada584c333872d00264f846cb83cf0a0d0a569d980110b7e01f438c871b25f65fb43968ed7052a0b54166826c875b551c32240f180fa4bea030c0f1112e53e425480ed0cfa4ecc00683ad1a42042c030467d8d4e53e424980610dea05e2030d46b06e212a407893b3001e19f403086c30aa6598233ec6452c521cc22fecc37066e467a254cce50d86100c078969529f2124c0bc84a92c5243d484982a51f4105e60bc9184895303b4269807d0c16317c2548b7d1c162de2078cce501e113ae7a38f151e4e25fc7bc42a1816a3b92078d69501da01f41e793b3001a004c33396410eb23fe499c87b681db06ec67286eb20da16fc0788ce501da01f4b4a93b329f2003c00882a1281217f492e82d1306a0b3c36286c90bf6074c26392d12ffa57ec1b3899b09d517f6078807d04da339495296950dd6362c728807d18be03c413692a519ca1bac30590ed161e43dc62c40f18b7e5a549d9800d01e2030c28640f18d8606ec67286eb04ba17f41b3896921da339437580e918a203c449245fd80fa59041d740ed80fa16fc9d9801101da19f490886f104da23ac6d085fd1dae1b048ab46f1a766004407692112e9a1a9a076d3b300220034a7c969528d601f4076872d2c825fb49f083d507620a54bfe83671fc60fc476940ed8de21bac9d9801129f25a5403e872d2fda) (q (ReplayFast.packedGroup 6 0x16bc87a82450b8a00ec6638387080643941b088050bda3e849338a670cda424a0a8d0c30c160544c20860b048a00942d790ef02f62eb482e891310e65a546f182b50ad505460a890c32a163e840d8851482a3430c8768245093643d2090c1070389017631b80af067e07dca7e86b12e0a47e4a8283f110c621bc025804d0f964ab445385ef00ae048402e81510ee1048624a8415298a04843d84151815e05540a8858e88f710ac1b8447190ae193c061825b247e5b5c2c885a300e64d1c0108213051716ac1459834885b0314136442995c233f2209c0c516150fbe45f877287c7139c53b426784ce18521e9d2d30b190a9660b8b6082cb0a940b242258b7208921dfc6530d050e961738962873f5b84618439980fa199a1bfc07d0d11035e06b895e86f320d405142f780fa1eda174c7dd00e9031e2cc80c685a701f4aa142cd80fa590214bd2a500e90a06562807484c32ab403a42298daa213210bc59b118907160f78e12836701d49fd416786760bda02ac02b00a904b6140983480f3330403c4113863e1a1a07bc4ed0ac9036e9f28fc4818f169449c40bbadf2124c1e39284813f36b44a340978dca01d201cc03926d2124a03ac0bb013e01d404b86c301b6044c2ac810b00fa13ec3db85bf018e0f3cab6961306ae03da089c0db0176027c03a810b00fa13ecb208097022606dc2df867f20ca20448c4411380fa13ec0b387b681b702ec04f8075021601f427d87b7012e12ac36184290796036c0db91c71d6243bc08991ca81b701f42de86252c2655b421488c92c82149406d847106ae06ca05dc897013e02ec08584d3012e01d4361807d0c1604b46908389097204446509815038a29bc1d4970524762d0453593350ab206dcaba41c5813e042c09680751a4212e408881c5074d04462498e251a9a123408841c58926027c03a812d1a4212e405d810b00fa590404b860b010207a41b888110c3e2f041d78727247e3284c0a937f168104b604b81c500fa317c05d809f09a61b0c305812d084610bc1b8821729e618dc31a8b37247e310210bca5d01020eea096c493012e0714361840321de471c75897b1207902ee36180750956027c05d809714460c1c085807d09f61edc0968b0b09a6182c249816708461c5424e821729ee1c9a10bc6c300ea12ac04f80bb012e288c183810b00fa13ec3db812d20c9059e87794f72f4d04b61b6842d08520f2c75891c7239631742628113a89e463205dc897013e01d405d810b049e4f8456e8d2109722c1c04f810b00fa2c2c2698bbb08261c9473940bb95ba027c04b830709a601f43058b07161658242ed8b0c813f01d405d812d03a6025c04f86c300fa59042df95430c4a17ec1078113073a10bc3c38a5e8177085c04b86c30176059c692837d07a9059e10b80bb00ea5cec03e8d1129ee1eda05dc0bb042e01f475c86250bf601d4b9d8d1104520e7c8168097013e083c0b385590c560efa05dc22900fa085cbf68097013e01d42618eb91a2609843a78a41052e02ec232429780fa085c75c9543012e120418c816e84c301f413095970cf1098603e97ed0b761ba4351422987a6085e03a82172cde133c38c87291b0e0de210bc075042e08a42dd8676845301d49f08217012e027c361807d2fda590497d85bf041e225c3128229099a1c64074826129ea0e2c14b842f07c50a5e04b96c9077d098603e86250bf6584c04b835904c207241c586dd0a560efa074c0e904d9098603e86250bf6584cb20809706b20724584852b094108a604b809f00ea01f42618d130e9e0d5c33842178dd601d435f809f0b761a7c376874700fa550cb20843f01d3232c37e40bba9c60cca04bc09f00fa025c19681610b7e431a04bc09f00fa025c136832f19d61c5c38c932b03fa5fb403a86c3293a02ec213842f013a025438f815d0c5a11ec1bf84cc817701f4bf6809f012e09b4995949d065e33ac38c81fd00ea0dfc05d815d241e1f4ca7040bb813e01f404b826d065e5fb4995949d06fe1edc675871b0e324de403a86c3084615446a785bf041e18941ce83a52cc6133204bc25d0d86025c217807d2fda027c05d8ea725f616fc37e40bb8d86025c211923f0aa210a40d2831300fa094404f80750956182c97d85bf041e0abc15e956d0c4a2ef405d96631a42124c2d4826125f2085a05dc3cf09720f5204bc07d2fda027c03a86c30176025c2df956d04ba1bf41f7820f039a23f4298815d085a59b415783d5148241945de40bf80fa0cbca7b868c812f1b0c04b80bb80fa550c2de885a812f01f43548171013e1b0c12d81d5039a02fc05d88fd10b21cbcbb4842d013a0abc814807d2c82435c12d95a303b601d49f08bbd08e216fc24980750d86100c074966f021605e404b8dca81d301f4bf686a30f0a08a407440b3a2de4174841854520fd027e03a801300fa00b41cb868880eb01f403a85bf2ada584c04f80ed00fa12d4580409f80ea00b403e97ed0d86004c2df868918c648fc13680ed079653e405984032766004423e82d3013d07b67c082cd14c9027e0f680758d8601f414b85bf2ada1894b2085fb00ea027c197932b05d210b4214963f2f561eda174c297013e0cbc995807d0b7e55b4b2086250bf601d41cc963f02161eda04fc09f05d20afc3ba42e9813e01f497d85bf2ada590431285fb00ea083cbf69613052e) (ReplayFast.packedGroup 6 0x316c5f38059079a024c60495f311b61cfc17087450d822dfc56e8c27085a5a1405482d52ac21fdc0ed8bcd0f82096c99f8078815301dc360811f18b60f340428c3d05aa4afc2a9920f0562350203cc5450499016602c84d3023e316c95280791812016426983cd01262b740548a6124e60204b228f19085a3104051923f07da14cc0b740a9823e316c56e83cd012630243b687fd0f020164269964b187a1b0c2a280851e52033409f80e71f4101e61e6809318121db43fe878100b2134c08f8c5b15ba01e4b258c3d0d8615140428f29019a1e9c531407994c20f340498c090eda1ff43cd805903de2b740408079037e0ae40be407981261cfc49383cc80b339d408f8c5b079a024c02c8079181202a462a810117ce4acc189884115b9040602c80791812023408f8c5b0e9a0402054c05900f23024046811f18b61d340548be702030b8c32240a980b201e4604808d05d6047c62d874d256635bc19a408d823e316c1e680af25662b74194832f039901e602c834900df09442164059879a024c1368c090eda1fe4421873f0096013408f8c5b12b20164630817b21da075c27c8c53189a040456e900f096e049c10d4059879a024c1368c090eda1ff43fc873f166e012c02681ef023e316c4ac89571a7e175c03c8a6103fe2b74093814916fe592416c8bb500b2375405481c1102e075c07f800a80b32dfc08f8c5b15ba07fc049873f06720f340f78085187a154c04680591162030c03790d68153024c39f83cd1baa59140548c410722435c1d2806f80de314a0a4c3cd012609b4604876d0ff21f8c421873f009601344ac8957053205ec0eb81491bc2086c26b82cb02d5052606f80e10ed250dc0b5412780f602ac6ea407981260f341368c090eda1fdc3e08b3702f601e4620864f018605c41e6825b15ba2fb410f8081048d047e0a483cd012609c459b811f028a132a08fc353079a09c459b80af012607c40a481f70ae2049c08f86bf037a048c09d8bb509ea53f21a9c271166e05241e68093027e132a08fc1f1023e024c39e8571024e482435f84d3096509c612e811e8293047c0f88093079a07dc69594fd0d62219c0e0878f02923134083810914c24cac5bf411f9a562b74049873d079a3024138934114c215c408f8fd111b60d4cb234271981211b4138417d94c22fb40be446d95ba30242b888db05c205142368b7e86a7222c61340d98f3605544ce80d884e334ac9c341f198c225141e6809318c254dc43787ff03e249e43e241f1879a024c2658b3704ba120a093cc5318b62f64049411f83e20d4c3fc878f1242440a02cc1f105ce0d4c02c8271079901660f882e706a61fec44987f50f961ff441787810ff21f8c421833902e2450c4ac8957188202c49388de9024e4c74a198dd5009a012c1c485d90bae17b45d6808d00b2543427192f918a61614165811f176a381c00f44e385ce138c0928d57286e542400f448983e20b9c69984d703ba12349b68c7c87a331cc60681b909020b9c31c8c651bd20e241e884f7091118e6228848998d6135c63443fb82120b8426c83fa818b031424440c1818a0302074c0c501d111c606284708c4b0314bb343d9818a0f62174c0c505d1186e0628ca08c2b031431c45fd818a1f6a2fdc0c50f7117e606287a28be303148404229818a08a22ddc0c50ebd16e60628e088273031409c45a9818a2e522c8c0c5154d0cc606283308b1f0314395458d818a1bf2053c0c5014d160e06286808b030314491456f818a42222b5c0c50ca1159606294768a8b031444f452b818a2d7a292c0c5284d146606285908a2f03143234515818a2f42286c0c528a1141e062942e89ff03143a744cf818a2fe2266c0c5190913160628ca485eb031417a42dd818a0b72132c0c504c9130e0628b4a847f031411f4239818a08e2111c0c5044512ee0628b90895303145f944a1818a28a224ec0c51969126e0628a80892f031453f4495818a30ca246c0c5195912060628c7088fb031465b4445818a2f4a221c0c517f510ce0628b4c885f031465d4427aa1e15ba1d7cb0d1a2e09a21bac0c516162b8c5448201120e0172164c8e5059d03f60e78ad10102295a013c0270eaa03f416443699f4a0da219ec0171a610c9e846824323e50b4e19b8c371d050b260129534857304fc73a42718bb613ccb38405f816218d40f780cf0ef21dec5bf88270f2e110c1eb805f14c20c9c08281cd02fa06140ab852f2662315202fc0b10c6a07bc0678779104e110c3c0889d0efa1f8c4ac895716fe0ae45da9175067a048c234805f05a60cac5f3827102b60b2438386b3286620b432f85af0c1e4e0a169d2b32e16429a15cc0b10c6a07bc0678779104e11141c482b917ce0cac959970b18b654a41f842b983de4d84136c25d166d07360f78a6117ce020419d815508d205ee092812302d7314c9f08bb480fb01f486b826c817f0b4c36181df00ea02fc50b4151912e05440bd85fb02d50716ad1825a82f70a5c36181df00ea10ccb25854d1ca21bacaf9837514264b744b241518dd60a5c36182cd00ea109c21785830b02351c0e6871b0c3e1ecc1d78e51124a57cc630887121d9046e0858096811f01b4400403b82a2430c12285af0076403c10485cd02f6489c201841d21ca0d8402c85ed02363e849cb808e82370ae408d90930ce643aa0bdc5cd0412))))) (q (q (q (ReplayFast.packedGroup 6 0x4cd44b340ad971e139c5c4400b971e1cf40a4800b095a07dc955938b01ca2e0c0568b1300b202c412e8b751b7e0a6c2778dab00ee03ec5b189eb06b502b60728b8f095a07dc39e92ab27162e4c0568b1104ba120c1b540e5971e12b495597930c6a18bc387871103ee1cf49c5800b01ca1cf45898b8517064cd4b39941501862e345c583890f664ec41eb81bd0a2503965c784ad2f2618d40fb873d25564e2c5898b852ce6326a005cb8f001612b2056c4ed0dbd002e39e81f725565e4c9678085243e219c431886510de4e2c388870f0c6a18cc31894030fd621443e08825037e070405580ad009a106420d8361078e16cc0a880e50a220f9cb3d88230ec2052c3d282730de6002c33a40e586c203941f3967b24721d8440187a508c20dda0a8c20b04950396233880306ee117c22e928c801716cc1e3836102a2052c125820b05da002c0ad83e7103e48e443c8803044a371c072415b8a22119c451822482a3208c45583e7044a14420a5c7bd0456092a078c55102c6056c0d840b1946e2e3c04080b1171a132429a8b751a0a03c2058c0b1171e020439e83e902962d94998852f0ac2041c5c4414b971e0c7c0a5932281632e3c040873d170a02c4a01814b8a7e2e220a4cb8f062605240b884bb095a0cd4991852f0a8214d45c6933326622e141eb8aec829312ec2568b8f0e7a05440a5814906aa0c4c03a8a3706562d9412e8b130c6e02bc4209361271620b45c680770af22e0c0b1852f07d2056c0d54151971e07dc256414b895a052c51b8b85171e12ec39e81f70c6a02c4416815100ee2e0c0588b8f0e7a058c0a4835706aa01d42a881ab02b60f5c3e18b8f1662016464d84f1125e2e4a0adc5270bce10e20a8c4bb02920cac5c781f716ca4d84078414b82920c4c0a584bb170a056c0a88b8c82b72e3c39e81f710d6259c2bc4151816218d45c7873d03ee1fbc44e94330cbe24ac4968b650c22183c19d815b0dee4d2493a8409048619bc2e48093085211a42ca86d1095e0b1c35c414b865628da0a4c313171e2dd4a0387fd10d61d041ed8b88827f235408f412986b64afc53389ea824f09745ba411193664afa085c3490859021e5c681ef146e2e2c0ab86af024a1c34424808701e3097458940eda54a13f402c92a501da1b8445092b31ca60f6427e8897040a1d342fb8d211e3646146478e25119a04f48f540eda5664a9427e88970e9a17dc37382bd2a7a5c34006871d00b103a615e87ba817f0f748688c68816b08042fd8ad315ce09748a18c0c811b0e94578407d847e0bd426b82dc80f35294173915880533e847ef80b50db23faa00bc2af042209fc24583f33069004e009801702360ba200bc07500264acc00b80ed112e394403c842c802f225c03a80132566005c21680291a4201e603a92b30d8608bc2018c271fc9005e166807500264acc2df80f103be03a2009c07500f20a5c1ab88a116ce1b0c499854d002600b400b80f9097e0e6200bcd2100b1004e03a8079052e0d5416688a10d86153403e8013002e2d9c1e740179ff20a5400a801711d901f603c81df00ea1b0c450854d04c211d414b8281021624cc5b3849311820dc403e8299022a08cc393876f157e29d203ec07500f222843618423052e0dfc59681df0a9a098423a828102162d9c24982cd06ae16fca7b83990cca1c9c36684db00462e2203cc07902360234078807c811b004c14c807905020984189860b011a0db4a4085bd16ce143c62e837103be02fc0c984751fde212c95e85830caa020494f408d80f209841e780f10119036630f95c90ed502362df842d03be0b3494d858c80f301e4085807901e210b444b805900ea34848c2846b0972332c0888aba80f302343d080750d86592c07686eb2c7207242324035998e01e4a4080e71026002407384210806036409380351f9e04f487241279f5604f486140358806108406c80e7006a16bc7ed813d21e100d62018035229a049c8498d7d03b24172093c4030842036401a914d01ce0764093813d1f2d049e6be813d1f1d036601a914d00123acc7548e831cca16bc6be81d91ca901e607380791fbe43d409e8eb680f3331c210842b006a520407396950b8a0a6406c96cd112e244c1da8127027e04a403c91cc825319b42d88149094604a47d096ed1efd0526877935b207904fe85884a31f2d049e4098079024e3e5c849813d1cc9049e6b585b50cda478c43e88a30dae4394870900f0bda2dea03cd1c71fb642cc81f807921e103660738cc708565a54160814b1fde134c03b8913112e0e9c06c8c7b015202c44509151183e328c1738566820304c428140d992ee3564a0a871b0e1233ac2164093812612ea054c61b18f63274bc383a6812712b45c797871709023604b815080f30b140b2405f85ae2f5202cc11f18b60f34049805900f202343a692b305c60c4c1948add14c22dfc8ba808105ca041416b805f18c2097459b8115015e02a412a87d10f3619640c240a98d8235d42fb92b306521d345cc92bf05fa364476c951904d5023603c8059181257cc46d82e1071a2dfa03cc059079a07bc0498be700f229840468c0911b6286499787f90ffa1e3c62693e1020e314c09284d901b2581a046c079023e316c959833504ba023459b407997ce0f3408f8c5b012601e43a692b306262b7412e8b37108235bc62a4079823e) (ReplayFast.packedGroup 6 0x1640818897205e004c0c981952399026e009809a832740bc6488193032b09141b8419380263ad20c2c42d050a0c0c141917f1326095c0f18021008e0eda0bfc0130c1a445c12283c31d81040e06680590066040c375951911a23942081c059006a46140738f1b092605fc08185d303b2100c5238e2482ff004c75a8c91239904ce74681328277435c0e240cd80b205fc0668e83027639d43b1813b019a39d40c28c34831f30d43898185ae0620ec03c40cd819a04ec1898059190e10bc61a961104d1033609d842d282a033473a805902ff013c1344163855e0be467440cd827610b406693e108d6070c79140cd87120c4c09d805916a203343a5832d0a32058a066c58702fe013c066417f8b0e159421687790ef6209c3e08cfd048e0a8c7d441639a8601e209dc25d00b204ec0b18b4f00b209a40578cb902fb1cf4598417bae0a32e20b1c49d047e130c0578581166104ee0b1813a82d72bcc005413b885e0ebc09d816580ce0dc20b1c74d00b20b8c0b18b4f04d22ff4110804f03de22420b1c74d05c608fc26185bb099e07bc1108163235e13320b1c74d05c6133c26182210b760814009933f1a7217c472d415b802640548858157885a09442e6855a82a30abc005414b80263ad424991cd20825ec487941498026412c8f6910722fa5ec4762413b969e2a0c5fe936b04d1037615780dd0dae1d2409d84eb12fe1d5a06ec0dd0292052c09e8e2c8297090c8e84149827a39720a3c3271ef104fe04e8bda80cb028405180652ed104ee6ff84ea82670b0400540bd848a3eaa043c069010d02ce05981a7006a039cb3680bd02661104133413380ce00cc10a859b016659b405e95650522002c073962882572ce471a4127a34e0f3c047c449011d03ce9b08bf6817f002c5598b0f0a1a14dcb828548817b02cc0d3946b006659b41ab806703fa08542cd80ef017e03cc14780b328d600ccb36806703fa069c10a859b06ae03bc05f80bd0972049c02f800a824f00d407380670882551c1e78522817b02cca3580332cda019c073803503fa069c10a859b06ae03bc05f80f3012a18b46808599031e2dbc05e81d109a21c84294869281e7069c0b8803501ce1a5c050837900d212f42608fbb0c2a31a4752840b01e6434205fc1fd02e200d4073925d05920b449f9809500c601a43908729267a33847dd8505017e185463483b5081603ce09e878a81df33a437f933f223102ce0fe800b01ce019c67587190e2e00cc10a951904ba166c7468b691a4e03cc03188fa80cf019c195861f016600cc66b40b380ce0cac19480b303ca177c07787472aca49dca8d8d69062103beb3680668167019c19480b30656079493640ad815a140a059c067065200cc10a859b0656178403185c706aa049c01a80b30146100c0058195025603bc0f68e428257328c53a82e50255049e0938067065206ea093c0670652049cb4a8e5100b1049e033832906560d54059800b006a141401985e1042a018c4a893e10b2e166c9f48b9b2c520eb2059c06706521a9a02fc2e500bd019e059970b02c207f495982e30232097438b830f0aae019c2d285d301ce00cc3528b69035a0a0c2158d37004207441e78d210a12419c8ca40b3978207942ef80332696171c8a6830f27021c8438b87230df649dc1ac81cb05aa0a4c5f8877525662664a59402f89263f9440982411f1e00bc0594103ad8e0162078ca2d01cb29f4b82849a81a3040c00540b18d4e08ca056c3e9072e5b54225846f2c5a23c2049c83b28e1021e01980a08073494c3658133274e14246b095ed1001002e00980870126002c01c8b7501da24cc6bf8b93095a12ec39b81ef04ba2a942d4885f1625024e005803916ea24cc07686a70b524742043cb890026002c01c8b7501da22845c984ad022a12ec51b8093020e01647ee96b10b5215340434093895a07a4005803916ea03b45c9825d154a2c4c04096530f064df201ccb89012600e4b818b9301ca1fe43c780b11fe228da01cc0b1022a024c5c984ad2e0607042ce813b026e049401c800b1fae13dc5c540938072002c07280ad0ffa1e0425681f509fa2f7c04981c101a204dc09d8fd6812702c451b800b015a00e4b33852f0e8a13f42b184bb095a1cfc0f58a9f0126002c07280392cce14bc3fe879b0ff21e3c3fa84ad03ea0ce40ab84151712041c0a3817e8127002c049803881cb12ec39f84ad016200e41a4800b0eda58ecb8182db09fa3f4c19140ad86921b0c05680b1801600e40588b71172611445c584d7171102c65c2800b095a07d425d873f01622e0c414855317264db4ac840b1801612ec01c84ad1e8233045c9809385b613f47e98b62807300e45bf8093172612ec39f84ad009e02c451b9341154902c6414800a80732dfc2568b8317120dbc5528085007102b661b83370b521ddc0518f36812712b48a1805880172a9425d800b171e024c5bf84ad03ee1cf409f8dbf09de4e2c1229601024e2c4a049cb8f095a07dc39e80ad25564e2c589886f0ffe21a43bf8b890016139c0498b8d01622e14b39941517160e2422b84b0816312b4bc29407024d024e256800b2b0a02c40a48b8f00ea024a056cb89095a002cac280b1171e07dc39e814900ea259c1ed84e727162c4c049d335170a024c3e1807707ae03c2005cb8f095a07dc00580ad2e0a5e345898b851876)) (q (ReplayFast.packedGroup 6 0x4f845d4404ba7ca175201fc4950a06134c9c393e10a2900ee11181fb09a6073c01d850327c2161c9c3403b885a02dc27d81cf074e134c0ee83fb001658049c383130b5a20ec406402780aa012c044807f010210b405b80911cea0ed426986b50422083c03e803b0e86186c29084fd09ee1dbc1858125074a007c01f8026807701dc00981071f42542ca7a8d25219a44bc01d901280fb01540258081012210b405b84d3063a01f410e40558096020404884d300aa0b7418e8107220101562b880810bca1f3a025c04b0122134c9c380fc809702442c580a900aa012c07e4055800e10b2025c34b0ffa0ce421680b71cea012c06483b504a2004c2e2969507960a6486194f51f4204dc80790f121c243cc0e3820925f216bc1af805509ae055a054c091085a02dc269825f075201f627e84f7040601f407e8107003e04940ee4091885a016e00182510026016cb4a82d3066e233c89780911e6e3bc43358f2c8123016c00582e101f9016e06980f920d220ec2e880a9041e084406c8003040e03140c28be32dc2095c2ac81b71b320244040805a81f3034c0b180f902f23eaa07cc0d31d0644bc10780a9000602dc1da8013040e01e40b186cf1f56542c6cc8257068e16c40ab930281a708440548313057a0abc06680d30dd6134c07c8103183e20347d9823d14ad040eb008fb281f3125416d844481a7084415780f88153040c095812d01a604ac0968179016e187406280a882f309fc2b682310c2d058e09e8e82825b02dc095861d0206002c19b938917d2061a095c0b702565a540c18b50825702dc09582bd22a201e2095c20f016e01e48a884fd22c2453445d831925d63a0a081c0b70b86084c108915100160cdc0c38b5125922e1c16440d981b20964324810311d604ac096813baabe01e2095c0d905a60cdc4679389093d040e06c82590006004c2e182130422002c19b8187068e208413d40d984b2000c017c0132cb5001e128813a800700cc01780a30bc202dc05d8007006a004c1e7843102c603649aa825d000500be003923f04ba02dc05d818f025606740c881d10066069c0bc803501ce004c0df81030766572420180950aa2165c2d0847525760a640d68a4d04ae0d3c01741ad8b2e4aec2d080bb006645340ec8be314b1063e0038179017600cc0c781ac837f13ec9f08078835b00d426980b700260f3c21885930b3e18a408188bd0c9a1d649f08228831f001c05d8035006602dc00984f7079e10c40814187910e02a624f8e82800f05e405d8033016e01a44048087084a02a400386cf04ba045e88c8078815313f4450933f0e3223ec03c4007817600d40438403006602dc1e78069101205e412e8007307e23943a88d01031e3f92003c25d030e02ec01a80b702f2134c03b807909f6001c10880a9016e02ec01a803309f6061c0438425101205c403480e7076a06b47dd8919022e45345de41ad88f2066c371867b2c9a1b84475851e8337124c3138dca800f039c0059519000e58a40cbc479069d061e05d8035010e00cc21280b7079e20240bc80e7088e11241cd839707d6435c7aa96d7242e272496581ad268e05fca8c83951fde001a0bfc32d132505e605d8251006a04ee09d8e7482c702dc27b80d90aa6040a09dc013092643cc807866b21e104ae01a83ce8207164c2cf86292b9240a206fd34521d9034e15780cc8177039c3ba40b7803a02ec06980b72cda419a05bc0bb00b202dc73a90ed078a0f2444b90da816f097406980df055e5a540e180b681bf097406980bb003a1b3c02c80df042203e6066807881bf0074367800b2d2a0d9c7918ba681a7016405d8e5100b202ec06985c1112e05fa069c0bb00b2034c73a90ed079243c2069c0bb003a44ec0098177048a0fdc073802900660164443800b0422034c1c28e9c81a71b6436b813d1d7d033613f848b046260d205dc05904ba007436780bb295e01e2062c3191076142a05dc89723090146a43801d912e0074081842d019a0144019966d2a361dac0cd81a7102a016400e805101ce040cb3680cd0dd610b4019951b0ed6069c05d819b0a8e1d44269853900ee52cc280861b193a605431680c503c6034c2f540bb973e56ac7dd405180b2394402c8d210176007421680b704b2014408180cd00b2004c28c8f1b230a0bac17c830101f2445425a80df25423894b9887d5114638446478492817702dc028810300b2004c30c8d4302c603e400582bd02f2124a05bc0bb00b1014600e8103085a033402c801329ea542c2cb951b00a204ec70f4051a9ea166415d800b2a1656cc98092bf066e18040cb8c3f2a8e27a414f80b6803b040c06680590e8e0d5400e80511892542c01b9277049e34840f08ccc80a30074066874701da0da200ec89700a2040c066874700b2004cb3685c3057a54f4008812b192a337c908801d1c3e0bf4ba685a727d104ae0288103057a002c02c80f99e36445414e91848177004c8b780bb0296090c1b84051819a040c3a386e70d76093c93b86eb06aa016412e80f9001604ac54b8b5303c2131c17f818700a2461400981bd1fbe3f0c14f8ed104863e220dec2ab2c4d03e612e80cd0e8e1b9c35e824f00b208449ce871d019a4cac0818329049e49dca8d874700b2004c00a861f046a387c30480f907ea2882095c12b2a8d06568e882451c59064e0098e668207) (q (ReplayFast.packedGroup 6 0x10c8978e830d6e22bc1138fca808700cc14c8011001a004c021809b019202a2021c35f085a02dc1da80130b96010c106805323761f5c8204053880609142d7847b291e2f9445783648087172c21680b7076a094400990b70b62178c43d9223296e402c1228eec8057003421680b7076a004c01594130086035c06980c4808744bc892901926b64262015c6cf001a10b405b83b5002600ac04391311d0644bc89290190b6a055a00ac00d085a02dc27d86cf002200cc2a880130b4219a42d28dfd0d3e1aec2068217010a548c11d8053002a006c2ee83b308ee17d4002802b008603840439131223a3a0c8978f2f025e4062043c013027a181a021d1872332465c89088051e9d00ae0098fcd017a3b62002c00d085a02dc1da8251002600ac00294b7244621ec0218fdf1f5640047fb82451dc9010e070813d1bf10016009800501c2407481b9047208a201477c402b801a004c0158005027a3a0c6fc8e4b1c2e1e247264005802600147d5402b86be10b405b82510b9e52dc0219223043621ec1da8087215e3f7c0158f66810f44bc3ec809a810b00cc34f86bb001a10b405b84fb0022154420682170cd2168402a86cf041e0a641da8251205241841438085010e16d404880a1296e1ebc43c8694814310b405b83b501423a8c9ad8e62814310b405b83b50026055c09e87488123024472282431c2d024609e8f7e810f004c0438f85027a392a043c013239a10b405b83b5002616c40ab8278810b004c0a390b723a216bcb7680ca80ab557c5e64033801a0844008842d016e004c21b807d006653d4a09817911fa168c1cf92cb1e0a163409d825a8067084421681b10a62005c19692cb0b1a096caaf8079005d0096006842d016e004c0ff855308760f2c1be96952196311415d81aa8023003421680b7004a00cc0088cc707a2331c2fe4011802200ce0068025085a02dc26984fd198e17f41b8814b048a16e2012c00d085a02dc269852f198e009436784fd007600cc02a8085181a021c9708c6e810f3034189812918de274c6fd4055885a02dc1da80131c563ddc77f8f490b66055a019c56f0a0e37ec97082db062604a44e9861308890096663800d085a02dc009801109ee153c88983cf07f24a241e840118022003401f850680230034663842d04a2004c008850327c230b46f84011807e0036006801126564acc28480112cee1c5c00692b300664cac14c81fd00260ed402a8087012206bc0d481e30a06542c15a84ab1ae6130425e811900a601cca66825d046e17a405f80a11cea02e40128245202a442c84a90fb21c6082405940b980263bbc7938f0b1e523c7479582090b9a49bc33685af06be52a2050c3b5002602e404d80a10dae328c75a824508f6387205cc013017202a406b80c981923c5412290ba81af004c8ce82451ea10326064824508f6343477e81591e8d032600991df0fae4132054c013015102e600980c901a60e4ca2788170eca02e40b9904e81a7004c069935b1ea609148d040d3802640cc1228ef48193004c85b944f018b42b41228f10817f3a0c89780bf018a42dca279098818b44bc741869b26b6513c80c40bfa1223c6485f90c5041a0094059c0e30b0902a67bc824523e502860098194812307f40e9816104ba296a043c05500220034959932b041e021c0808900810f004402a820f042200349598033265607f40d781e30a060e741c3935480ab0044006803303fa004c0ea81db18ea3a9c15a8b971ccd004612e8011001a00cc0fe84d32e1633ac959871900aa06a401b80870779015600981d302be058416a8235017e3c12008c00d003a1b3c469400d865e0cac006825d12dd003612e800d065e002c019969500220074172801d0026451c8c286ee80230034197800b006601540d28011005e022600981bd1fbe0a7c7688f8904863e6a043d6952b8e0f3a008c033001a0cbcb4a8055034a0cac67482c3005e4f8400883b500264a8400582e5010e14948e882ab0e923e141a28e40810f140c2a98c7280ab0044197969506560d5c01981fd00aa021c19880890e5238f416a8db5006e3502044c6db01dd021e02a8033065e07f416781db1a8201fe01b8ccc80cb0b942f840558066004400684d3065e5a5400988a1017e451c83b843b1afd00461da832f2d2a0034005832b06ae00cc0fe80130d9e4544acb951b0dce559493b82670d7633a4008806100aa062ca7a803713625254667859913e6049c24382ef00264a8416b8a8701ae0d1445a814911ba3d1202ac531167a3eea008c00b00264c3400881091f423f7c16b829f17725f247684011880615446af8a651c863e047d197b1037a0532006c32f00160d5c019801304ba542cb4a953d0b86003400880550d4e565c27e8111296204d42c8826701d20f0471e94cb00c6347c093855480c7004c21d83dd116a0b5c5dc4055a8da0072019c25d00660ed400e86cf016659dc3a685088067039c01a81fd00aa164c3148033010e02ccb3b80a10c76019438b871b0e9a018c02c853d0f664d546b383b280ab100c033946501ce00d400980b3065e124c0a58fe50b6e09047c78e552006417483f8d3d2e7100fe01d84d3007e015408b81f880ab10b405b907900aa305203ed415079610ea02ac03b09a600fcb3a8863104e219c3f1842d016e0ed41288cfd186a140c25592f90596) (ReplayFast.packedGroup 6 0x190c031805b063245fc02f80412dc2002421680132d7214ec5db807d05e1017e21686430006004c02d8f0504ae4b2403183192dc200dc6cc857f00bd018e013842d0006016c78c40418026010202fc0130ab206dc020cf25220e0914013400f9f7617ca004c041000215c4281805f00ce00042b88041001a1d1c133807106aa0ca403d89b300be01c4194800d008200042b880670e8e099c1aa807b0dc2045400580130f1a26b4a0b85592d120024a9e80e9051a003c6dc806280f7045400580852d2a1b9c93b951b0d76021c2ac816d036601ea043cfbb0882343c6af808904ae330a042c11508f20bec17e807b2d2a3eea03dc55f0ab214b420e834e80e3017c000857100820034038825d010901c602f8041125201c4133874700ce004c1ac92772a360724187830d1abe0974b1e843714ce331c7dd407180be1d1c000857100820034370835903960d6c038855913664d2c12e805f00ce004cb1e950b086e331c1f74071a9d65b84b6f8a512c7901b623b834e80bf00042b88041001a134c281826703e615c412e80530a7e017c2198223091a110c19f80af0102049418f841e80bf010c18f844d2e0a2c82029c0f10405010e39e853f25d24c8c432844d020e5522000c00100820034959807b00024acc021800d066a0af4189820501da09740208053043e08d403582ff12e21ed44f0805f048e1f1c3df879b0f9601b40388a1b131211ec663407195f6186a036c203074e062432a8cfa80bf0ebc02f822304060774203844d074e062431b883680bf020402f8a7880a700049598043001a0cd418980ed04ba004c02988a1055e083c1088cc7070e1eb440c803d005e2f240c0805f945a126c4208a4880a7010c000800d25660cd40768013055e084415d805300be4a2440c8bb9021e31cc16f8fa080bf014c00092b30086003419a82af040a010402f87290bfe38f416883fd00e201b44a1405f801a097400080ed00a6021c9598043066a084402f4087945a080c24d8bbf14d218dc05781ef1059017e000800d0e9a0814076801311420f3c2ae851b0a3a169c2b981d11ff219040c0803c80a700049598043001a0cd415d82bd06261d3410280ed04ba010400984030f5a10d41e78017014e023c01e856900a602044c4861b16822fbc4208c9680a70aec0098a8314ea0374810404380021d34076825d00820034009806725660ca400586a7022a5a54029963d008616842d2859b051a1bec1458215001e017c3d683cf072a029c6b480891f423e8c0a1405f87fa0ffc71e816d1635014e08a86a704c610d44db404380260004076806725660ca4353800d00160454b4a8043228e3e84b2e84a50285010e020800100ce4acc194800d001603b435381152d2a1d34102825d01120bec17e80430026204a021c01300ca017c21a8289079e07442d380a7011e2a6c7fc82131111000612e8041001a004c1da808700861b3c21f826703ce022c5a481fb17ee0204083806701220d640e481cb06b62f3c000805301363ca2000c10703f602bc040897908fa32a419f801305ae002c3e483d30002026c77f8ee7058a0ad478b409b88fa07ec12089352559000604080131d063cdc778912f1e66000402686110c1e116c22c815310650246033801306260ca4029800b022a0b5c70a8ecf1dca2b7c773408b84ba2d2404381e70082022c05781fa8117088418f808b0e1e18dc0b381250989022e1108155063e094c31087cd023a2f143f682cf04de0bca042c559010a5f5a043c00d14f90216b1e96de80f70d5412e80130c3e079403394650bc2202419a8951055e084440c81348087140c020c4f7001a010453e84d3001a13ec27b8041076a010c03d849704ca008453493ad04ba128203dc4d3076a003427d84f70082010c3f8807b04ba1044bcf8a6900430e5c6ac80c70f560e8c1e7837b06fa16ac1568473004101ee26983b5001a13ec27b8041008659cc07840438fe2097402194fd10c6209c03d8a272e0a086203dc2032e0a28ac255970519fa4be43f293e11449010e07882648083010c27d84d304ba01042178b4f2e0a09a2020c4d309f6079c021825d001a4f8402080850e72021c083853f118e219c3c7887f011601ec11c408b8a7e4f8412e808b00f6103a045c4d32e0a4f8413a4087a7c2186c5a0970507060b7c35a83290685010627b81e709f612ac269831f02aa021c39c879d2526186c5a0804118d25c141c183250246105c05683aa810f022c083853f010d022e30d8b412e0a0d02043c155063e338c3ca87970fd621942bb87050e7a4dcc2614085810e041c0428b1f099e5c1422740878c362d04b828316810b1ce429f88c710ce1e3c43f845500f702042b0404389ee079c27d84d300f6041c0218313063e32e45fb825d27c213dc00684d300ce004c5a48bcf03f602bc16f8fa101163c143da92c9029e5d0203dc25d0b1d010e27b800d020e010c029cfa114660aec0738f19010207ea021d3e109ee13ec12e8b1927c213dc27d84d3008612740bd83e080870b7c5e7402b801a00440128116802b02ac03d86d50a5e033c3bf88690aea3eca002c00d042200440198551085a02dc27d801508ea01541db8ea704b6027c2d5802b0b461b3c002800d042200440198551085a02dc27d801508ea01541db8ea704b6027c2d5802b0bd21b3c20183b52826)))) (q (q (ReplayFast.packedGroup 6 0x1424353802d01ce228408a8553001a0e0405a893f2df500ee102874d142a0d6201ac075087622fc019c90906e900ae27c802a805f342c060402b89fa1d140158033057e00ba019d6b9008e01140ff8c93102900be93b8d90805713f43a2949507622d4c31e4027857e002a012c0b70859006e00d8af9004a009c00d84fd09ee134c015825d152a51c4ab0827f1906083c1088179117a1a8c2c68fef069e15f42a683cb11ea008c11682310e06152a015c25d0056154c5688413077e1f843b681ef26da2bba015c25d0162288c0158179020e3e82015ca230826041c557801f15a1009600d84f709fa009ca0a8389247e097401780330796009408d81df08460182012c01b09fa009401394150c9e342412e803309ee0e2401783cb00fa15f42a98d49005602c2017cac9011a2bda015d021057e253a013c01b09fa13dc12e8a9d0056193c013402b803613f427b825d153a1b0c012802b027200cc1e596328057006c27e84f704ba2a7436180250a7a0f2c45f92890c32096c2be95072885009e209849915a22c347a08aee804b009c27e8d190cc65a1c12e8025006a13dc00d802f01462a74314802b2dd64a1c91f901e805f009c27e86a72d0e009401a84f7079e4a6c01781e50c3e57241078a9a806711c4a38402f806a0f3c27e8d190cc61a9c27b81ff267e154c04e80950e661c5c218815d1a9610f4200402784ba00d427e84f70036009c0ff802f267e154c04e80950e6a1c6457c803328e223cc54a40338882019c5688489161900be00d8af9004e13f401282f704ba00d427b801b153a164c01596eb00d900ae34c8629006a329c05280690809009e27e8025006a13dc00d8bc115f202c40cb82c0804b09740158027006a13dc05181e5178200bc012854d00d90096017802b178207941998027006a13dc0128fbb08ee177ca0b402f8056028c5e0861f03ca009c01a84fd09ee006cb4383cf076648fc238842528e20f72015d66d09ee069c013803503423eec23c8171076a066a013c03509fa13dc00d8af715e22b24a2383a4804b0abc19b401b800a02da00cd1692ce900560eb92091595004620994712f5a1984238967527de1e7a002c009085a004c001800500b60dc4013824521e5001e7938eef1e5616c40ab4005802a0024216800309a6004401280051f42001c00c852f1bf6006c00581091939006e00d8009085a000c008802b003226cc2a880250c4a170c00280150026083c15e89eb1e0a096467f8895096a027c73e83b7074245fc5b7402b8036170c004842d00060044a3f867b09f61aac23a85510065006e00a8009000a10b400180110026006c038842d0aa2276c099819f005e095c12c80f513c1006e00c8007002a00240028fa1085a000c008802509a614bc6fd90dd1939001e00a8009000a3e8421680030022009400c8007041e084400d84ff1f7e00bc12b82590262453c67f890102fe00ac86e803f183500ae7ff84bd0d8e04ca00dc007001210b4001801100321544002801309f600ac23a84770b4a37f400d96590d1e08ec423847a805700240158015000a3e8487a90eb0922307a015c009085a001c02a84fb0422083c00180110032154400a89b3057a1a7cb2684b5177a27ac73e8351045a018a003d695001210b400280068033002421680030022004c0384005801210b40018011004a00ec00a801309a600140198d4100fa10dc02f802b07ae0d6c5ae808512f50016004842d00060044012801509a614bc002800b0082061c2e1939f2e1a109c06d830900310106216800300220094269831300920066020801880934f843c68503038626cc360951b1dad006663c800a800b002421680030022154429780250daa134c1078211000a0c4c19696cd0f1a00ac27d8041003230a460f8c2509aa2f82020d2e11f650016004842d0006004400a801313d631d402089b300925964015951b06b6096c00292cb079610d2024c211041e058459287c902fe0a141418305045a239c1d0875c80830054004842d000631d44f58211041e00442a880250266189402081c90092252445d8be3045a05fc39185431036018e5b783a1076d0126004842d000600ac02a84b50d3e39f412d4041802a0024216800318ea27ac1078011002606a4a10890502be5964024802b07960154c0484b4802b002421680032a1600dc0208011004a018c00a818d033206940338a670f1a00ac27d9277061a01ac08688fd000a42746b0406b8026002c666806b04f60d1a00ac06300f60054004842d000601040088025007600dc00984d3006601f421b802b07ae58040b480858e161f0c295407b801210b400180410022009401b8a670f1a018c4bd80330576043447e8a8f1ac230fc0024063802a0024216800300820044009806300e300ccb4a843a80c706948614015801210b400180410022009401b80fb09a60c4c02f819914ce1e34033801500c6095c6b08ccd0af6047461f800508fa007c61740678186193c2bd860280c7010402f852f0012134c216800300220094533878d03320c4c01b80fb002a095c6b08ccd0af6047461f9527000b002421680030022009401d84d3000a00aa00ac009085a000c1898192800b0054002405f801210b40018011004a00ec00984d3006601f421b800b07ae0c846178c150f861252020c037001210b400180d92592) (q (ReplayFast.packedGroup 6 0xe4011807f0036037c017930f07a900be00d90ed2c9601848614023805601bc008801b0072002ca38809327c2023404a80c900fe01240118087253e320cbfe848500d2331a008c075002200ac01c802f00de000caf44005800a037a017c00b0022018a011ca3b01720b22008c00b00f2008c037800300ea00ac01c80110192012a011c07f00161b54015806f08261984a3897ad27c202340178afd071253f4431882719fa1e7c42b90630152008a008c00b005601bc0029471005e001426983890021002e015800b0062454427e806baa16037a018c00b1cea01ac37590ed2a1600c2035c00b0056134c00286a0801700ac140803900de002c8a884fd2a1601ac001804a80d718745dd400b80560a0401c806f0016001400186eb2a16012e7f6800fb04e05ba005c00b0dd604445dd400b805600e40378bbb0092002c140808d012a03240178c83013602c408880bb07964b2c93b80c1001e10d4a66402b804a00ac2fc806f005e350c79180890a3100be0248095013a01fc04680bf11ea008c054804b017100ae0128041004a01bc03980ab1556225c0178e51112e17dc3a2800b009201fc015950b00d612d4370807b010e02b405a80b3145e11d2056c1d90c0a3cf4511902f1e3605d41b8402b912e17dc3a29277015a00ac69040ad9a420d3c19e8d9080e700945dd802500de002c02484130d824afc064835b29be02340618095011235d4056826f010e05440e981cb09c20304039821f24ee2414aa7831914463b545839269263e2ada055c11104d5015e0558a1d054e145c14d40559f4204247d083152c6a39d482c8e6f1e325dfc105810501fe015c1b9402d850200b2000c63f0001002e00080550015014e1288052808b0a6402240b7816e000202fc05f0015016e02d80008007000c00040c9800205e4005402d853200b2019c251006500460088000802b0a6400a401b8036000201bc299006d007e00f800a802f005c00540938126002a063c2990f75008e011800a818b295400540c3836a002a060c547000102fe4758000817b312400540bb9552002a05cd19b000102d6235800081672ef400040b1a0520002056ced7000102ae14c8622815308c400040a785322a52052c25128c9028614c87de813f09dc005409d917a000204dc83b0015025613f800a812359dc005408f85325a22046d5610015022e14c8a92811309f40054087856e002a042c2b5001501fe108800a80fb0964000407b857a002a038c2bb001501ae34f800a8093083c0054039862601ac216807109a6001400d80491f4e0a6401c8299021200da038c06b00db0a640dd406b80d60014269800b085a006c1578211019a2eec350406b80160aec15e86eb085a0abc10880cd00f2037a034d64b0631019e027822280cb00140124063a4161a82030d09f302d00ceb0c803280bf1d1c99582672b2e1a2c1ef803b07c5001e1fb8006807700ec00280bb0301011e12e80008087044c3bc403b816e00040578025010207a49be80430ef2044c0b2803a8087020405b8001015e007407b811e807703cc2544001807610b40008af3001603b45a086a702124a9400a8fdf0d222d3a01dc42d0086011c000803b06560ca4367800b086628b4548873d003a0014acb974d020a2d0c4ae8b1c808710b4023803b08665c2c39e8a91080e28b40408b410a7e041c2b0403b808e00ec021404782162ca403080468087010c5a340479692010e0238b4e8003010c0308b4f080e10cc5a48a9100022c74926805f00b10006021806115224f8403180010a09018e02192a5169101860768b4880872c84030843300860c4cb858a2d063e2a42021c06100860184367801d1521018601d8b4e8087565c5a184dd00c25d348768b1d05ae002c9958b411522010c516406180122a4202fc0012549011e01d875b165d0116005810505ca00da01dca91080e07dc5a084e5007628b40068045008e59dc1a187190e2e2c749e982d11aea4f845908fff16861354107821113660ad41c5862b168a0e1cbe0404796821a9c1a64045865e2a14005403f865e002a01dc40708661394b3a88690efe21943cb8a910a7e041c9304037a1da00547d04035a656002a018c14514c5007e55a8b0706862c3200ac0152a1600d200ac03f006210b400d80050016134c00a8a950a064f841c78852802b00fc018842d003652544b6800509a603ec27d80370076104c5578015003e1cf4565403b80160aa401ccb5d2af900d601f8031085a006c002800b09a603ec01a84fb167e00e201bc6c1006e0ee201cc075082644348878657002a04741ad8aae806b001454a90f4806304540188a67023100c601a803b0a0601d4022803f000a24fc353800b04ba00c4201804714e204544b6925d24ca00e2023d10900ca47c2018c96d04ba00d401d850300ea045401f8005127e1a9c00590f515662d6c92e92652a2200e40184045822a11fc07381150a5e192c12e803f000a00d449f86a7001601d42818b6b0ea61f4c1ab90f515662d6c92e843707d203ac2b54035822a5c2c986803f09fa039c00284d32d2a097401a403f807e011407687472a1652ca022d50b007e1b3c00e800b09a649dc02280470bee2cfc3504047822a14040ff807e808b10b401f81150d9e007400582570636299c6b181a31d0500fe01f8025152a01060d18e74807f) (ReplayFast.packedGroup 5 0x2e0008003000a002402c801d0026011c959803f0e9a08140b5800b0bb602f40a8807b1cea3b247358e3f1d96184c4bf88768017088c221849b015e010c35640078c6e080c0578910800b000400192b3007e288c023874d040a03b405e807b000a13dc00380a309322c3457c8ae90106041c150400780024acc01f8a23082618dc0b580ed0f5a2c345608af915fe20dc58140058002000c0238001082603b424c8b0d22960162001c005000607ec27383a68007000403a800b0006001402381fb000e43b40f982df001e080c1118001007e5e7c0dc801b04e9003e87682df001e000413a80d10fe61134042831f02dd003e876807b02a201c4014813d020e007a003c269000243b402386eb258e5d3c3a3857300f6009c043816f1fda003c04f8241014a0a92002c0010006002c0238005000e004427384f119450046b2b800780760044b8290ed000e014c21782df275a120400d8444803f050475f8e4918163b0a008d0ed00ea001c0298cb905be00442838bcf003700040488719012a1fcc16a8d75010a04fc4f5401182ee009c7f64007800200fc02940058002000c01d80470d9e1d1c01a801d04ce24bc1f180e480071264002920b0002104c5838005008e000c0578010800b0004023800300be001a001c4990002011c00284e900060162002c0010016011c963974f0e8e15cc35f8001006a288c18382672e9a02bc20980050036068c48f401b95b22f14090400b80160004004805080170004023800b0a121264000800b0826134c0578b0700230fc403b80110106024401f8719003e1fcc16a808513d50046209967510c6209c43388430032082c019805d06be245467e950112160084487400383de013c001400b89a61264003c001006a288c1338107060e104c5839675003224dc433820b107a01741ae8363094d000e20986370006123ca0784628007104c31b80af0d622434582400180160004001900507aa009400840018006401400586eb272a542c1ea80df004a5d3c375806f0b12001c7e992bf06b6000415989eb00ae445a005c06f0006002c011801b00ca029c26986a08047002c00180650023029c020400b80064014032801509a601bc016800b003600e400893950dc626cc0478111018e1034003807d01420152008c1870d41002e001900500ca134c00580ab000e00dc8c2810915a9002e032800309a61a846038007811655f2002c4e90bee0352001c031004600ac03780110036002c01c806b0006012403f801b21da39d404b83b5000a001c44d802f101e17c4062815a8063008c015806f0022006c03f804900b6592c40783d4804700ac03780110016))) (q (ReplayFast.packedGroup 3 0x3c0038005003a000c005847c801f001400e86cf016e452c04c40078002001400684d3003a000c00380450935001e02c8005016e02bc00e9653000e22740f38081127900160008005254a00040018015000a03b4b4686f91fbe042457c400b89e22a12002c499000a000c0368001000a011c0f780af08260ed400184d3160e00648fc86b107e240142f7804d1b6e124a002c001008e02bc2098b0702fa0162001c00100064a9400080050012011c00180590016019c000816b00b2003c110801d256600fc18980ed0c6e1cdc2ed80070492184c0a8936b007a06e49f082cf05a2005c0ee845309be0f92007c04f0899) (q (ReplayFast.packedGroup 1 0x2c27983ba801b0004002801d000e000c269800d008a080a007c005003a0b940014007800200140038009801201b400140078002003c00392a4801f) (ReplayFast.packedGroup 0 0x200140048001001a4a940068005003a001c001800f21da)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34722 : (runProg 6 (evenMask 217) (s34722,get4 s34722 0) p34722).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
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
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4283 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4291 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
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
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 51] [30] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6465 := (m.poolC false [27, 39] [30] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 43] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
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
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h12 h40 h62 h76 h82 h84 h86 h88 h92 h104 h106 h126
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u20 := (R u84 Z970 84)
  have u83 := (R u88 (R u84 (R u82 Z997 82) 84) 88)
  have u68 := (R u88 (R u84 (R u82 Z1008 82) 84) 88)
  have u116 := (R u88 (R u84 (R u82 Z1009 82) 84) 88)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s34722 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3620,(R Z7298 u83 83),(R u1 Z4 1)⟩,⟨(R u79 Z792 79),Z4890,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1923,(R Z5710 u106 106),Z1923,Z1923⟩,⟨(R u113 Z2739 113),Z6666,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z261,Z3797,(R (R Z7472 u40 40) u104 104),Z261⟩,⟨Z1265,(R (R Z5191 u62 62) u126 126),Z1265,Z1265⟩,⟨Z2138,Z5832,Z2138,Z2138⟩,⟨(R u113 Z2953 113),(R Z6829 u68 68),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u12 Z463 12),(R Z4268 u86 86),(R Z7680 u92 92),(R u12 Z463 12)⟩,⟨Z1482,(R Z5410 u86 86),Z1482,Z1482⟩,⟨(R (R Z2290 u76 76) u106 106),(R (R Z6074 u40 40) u104 104),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u127 Z3166 127),(R Z6931 u83 83),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z694,(R Z4752 u86 86),(R Z7766 u116 116),Z694⟩,⟨(R Z1760 u106 106),(R Z5552 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2501 u104 104),(R (R (R Z6465 u40 40) u92 92) u104 104),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3397,(R Z7062 u83 83),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3668,(R Z7349 u83 83),(R (R u65 Z34 65) u81 81)⟩,⟨Z1025,(R Z5086 u86 86),Z1025,Z1025⟩,⟨Z1957,Z5739,Z1957,Z1957⟩,⟨Z2791,(R (R (R Z6724 u40 40) u68 68) u104 104),Z2791,Z2791⟩⟩,⟨⟨(R Z296 u86 86),Z3837,Z7586,(R Z296 u86 86)⟩,⟨Z1294,(R Z5336 u86 86),Z1294,Z1294⟩,⟨Z2154,(R (R (R Z5851 u62 62) u106 106) u126 126),Z2154,Z2154⟩,⟨Z3006,(R Z6851 u68 68),Z3006,Z3006⟩⟩,⟨⟨(R u15 (R u12 Z517 12) 15),Z4340,Z7699,(R u15 (R u12 Z517 12) 15)⟩,⟨Z1511,(R (R Z5453 u62 62) u126 126),Z1511,Z1511⟩,⟨Z2339,(R Z6124 u92 92),Z2339,Z2339⟩,⟨(R u127 Z3253 127),(R (R (R Z6975 u40 40) u92 92) u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z714,(R (R Z4792 u86 86) u106 106),Z7796,Z714⟩,⟨Z1801,(R Z5601 u106 106),Z1801,Z1801⟩,⟨(R u113 Z2531 113),Z6512,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3462,(R (R (R Z7111 u40 40) u92 92) u104 104),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3718,(R (R (R Z7381 u40 40) u83 83) u104 104),(R u1 Z100 1)⟩,⟨Z1085,Z5127,Z1085,Z1085⟩,⟨(R Z1999 u40 40),(R (R Z5767 u62 62) u126 126),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u127 Z2837 127),(R Z6746 u68 68),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z344 79),Z3880,(R Z7635 u92 92),(R u79 Z344 79)⟩,⟨(R Z1337 u92 92),(R (R (R Z5362 u62 62) u86 86) u126 126),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2224,(R Z5958 u68 68),Z2224,Z2224⟩,⟨(R u127 Z3051 127),(R Z6876 u68 68),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u12 Z581 12),Z4476,Z7729,(R u12 Z581 12)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R (R Z5493 u62 62) u106 106) u126 126),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2363,(R Z6288 u83 83),Z2363,Z2363⟩,⟨(R u63 Z3274 63),Z6995,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4826,(R (R (R Z7824 u40 40) u104 104) u116 116),(R u15 Z735 15)⟩,⟨Z1828,(R Z5636 u106 106),Z1828,Z1828⟩,⟨(R u113 Z2575 113),Z6566,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3528,(R Z7134 u116 116),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3756,(R (R Z7431 u92 92) u116 116),(R u1 Z213 1)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R (R Z5156 u62 62) u126 126),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2093,(R (R Z5788 u62 62) u126 126),Z2093,Z2093⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6808 u68 68),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4045 u62 62) u126 126),(R (R (R Z7653 u40 40) u92 92) u104 104),(R u1 Z415 1)⟩,⟨(R u12 Z1406 12),(R Z5384 u86 86),(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨(R u12 Z2251 12),(R Z6022 u68 68),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3100,Z6896,Z3100,Z3100⟩⟩,⟨⟨(R u79 Z647 79),Z4640,(R (R Z7750 u40 40) u104 104),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5519,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6342,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3326,(R (R Z7018 u40 40) u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z754 79),(R Z4861 u106 106),(R Z7841 u116 116),(R u79 Z754 79)⟩,⟨Z1893,(R (R Z5662 u62 62) u126 126),Z1893,Z1893⟩,⟨(R Z2670 u20 20),(R (R Z6636 u40 40) u104 104),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3572,Z7158,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3637,(R (R (R Z7325 u40 40) u83 83) u104 104),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4899,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1931,(R (R Z5716 u62 62) u126 126),Z1931,Z1931⟩,⟨Z2750,Z6684,Z2750,Z2750⟩⟩,⟨⟨Z267,Z3811,(R Z7480 u116 116),Z267⟩,⟨Z1273,(R Z5318 u86 86),Z1273,Z1273⟩,⟨Z2142,(R Z5838 u106 106),Z2142,Z2142⟩,⟨Z2961,(R Z6835 u68 68),Z2961,Z2961⟩⟩,⟨⟨(R u12 Z475 12),(R Z4279 u86 86),(R Z7684 u92 92),(R u12 Z475 12)⟩,⟨Z1494,(R Z5415 u86 86),Z1494,Z1494⟩,⟨(R (R Z2294 u76 76) u106 106),Z6080,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨(R u63 Z3234 63),Z6945,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z702,Z4758,(R (R Z7776 u40 40) u104 104),Z702⟩,⟨Z1765,(R (R (R Z5571 u62 62) u106 106) u126 126),Z1765,Z1765⟩,⟨(R Z2505 u104 104),(R Z6470 u92 92),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3418,Z7069,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3682,(R Z7356 u83 83),(R u1 Z39 1)⟩,⟨Z1048,Z5099,Z1048,Z1048⟩,⟨Z1967,(R (R Z5746 u62 62) u126 126),Z1967,Z1967⟩,⟨(R (R Z2803 u86 86) u126 126),(R (R Z6728 u68 68) u116 116),(R (R Z2803 u86 86) u126 126),(R (R Z2803 u86 86) u126 126)⟩⟩,⟨⟨Z300,Z3848,(R Z7594 u116 116),Z300⟩,⟨Z1301,(R Z5341 u86 86),Z1301,Z1301⟩,⟨Z2162,(R (R Z5859 u62 62) u126 126),Z2162,Z2162⟩,⟨(R Z3015 u106 106),(R (R (R Z6856 u40 40) u68 68) u104 104),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u15 Z531 15),Z4384,(R (R Z7712 u40 40) u104 104),(R u15 Z531 15)⟩,⟨Z1527,Z5460,Z1527,Z1527⟩,⟨Z2344,(R (R Z6143 u40 40) u104 104),Z2344,Z2344⟩,⟨(R u127 Z3257 127),(R Z6980 u92 92),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z718,(R (R (R Z4798 u62 62) u86 86) u126 126),(R (R (R Z7800 u40 40) u104 104) u116 116),Z718⟩,⟨Z1811,(R (R Z5607 u62 62) u126 126),Z1811,Z1811⟩,⟨(R u113 Z2537 113),Z6532,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3467,Z7118,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),Z3724,(R (R Z7389 u83 83) u116 116),(R (R Z139 u68 68) u83 83)⟩,⟨(R (R Z1098 u18 18) u24 24),(R (R Z5137 u62 62) u126 126),(R (R Z1098 u18 18) u24 24),(R (R Z1098 u18 18) u24 24)⟩,⟨Z2016,(R Z5771 u106 106),Z2016,Z2016⟩,⟨(R u127 Z2847 127),(R (R Z6774 u68 68) u83 83),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z354,Z3886,(R Z7639 u92 92),Z354⟩,⟨Z1364,(R (R Z5366 u86 86) u106 106),Z1364,Z1364⟩,⟨Z2236,(R Z5978 u68 68),Z2236,Z2236⟩,⟨(R u127 Z3062 127),(R (R Z6881 u68 68) u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u12 Z587 12),(R (R Z4512 u62 62) u126 126),(R (R Z7734 u40 40) u104 104),(R u12 Z587 12)⟩,⟨Z1606,(R (R Z5505 u62 62) u126 126),Z1606,Z1606⟩,⟨(R Z2373 u62 62),Z6310,(R Z2373 u62 62),(R Z2373 u62 62)⟩,⟨(R u127 Z3298 127),Z6999,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4836,(R (R Z7828 u40 40) u104 104),(R u79 Z742 79)⟩,⟨Z1838,(R (R Z5646 u62 62) u126 126),Z1838,Z1838⟩,⟨(R u49 Z2596 49),(R (R Z6603 u40 40) u104 104),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3534,Z7141,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3761,(R (R Z7437 u40 40) u104 104),(R u65 Z227 65)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R (R Z5164 u62 62) u126 126),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2104,(R (R (R Z5801 u62 62) u106 106) u126 126),Z2104,Z2104⟩,⟨Z2912,(R Z6813 u68 68),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z437 65),Z4132,(R Z7665 u92 92),(R u65 Z437 65)⟩,⟨(R Z1416 u20 20),(R (R (R Z5389 u62 62) u86 86) u126 126),(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨(R u12 Z2257 12),Z6030,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R Z3120 u92 92),Z6900,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4668 u106 106),Z7754,(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5533,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6410,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3352,Z7022,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z760 15),(R Z4869 u106 106),(R Z7847 u116 116),(R u15 Z760 15)⟩,⟨Z1899,Z5676,Z1899,Z1899⟩,⟨Z2700,(R (R (R Z6642 u40 40) u104 104) u116 116),Z2700,Z2700⟩,⟨Z3581,Z7163,Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3644,(R (R Z7338 u83 83) u92 92),(R u65 Z21 65)⟩,⟨(R u84 (R u82 Z905 82) 84),(R (R Z4903 u62 62) u126 126),(R u84 (R u82 Z905 82) 84),(R u84 (R u82 Z905 82) 84)⟩,⟨Z1941,Z5729,Z1941,Z1941⟩,⟨Z2766,(R Z6706 u116 116),Z2766,Z2766⟩⟩,⟨⟨Z275,Z3817,(R Z7567 u92 92),Z275⟩,⟨(R Z1283 u81 81),(R (R (R Z5326 u62 62) u86 86) u126 126),(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨Z2146,(R Z5843 u106 106),Z2146,Z2146⟩,⟨Z2981,(R (R (R Z6841 u40 40) u68 68) u104 104),Z2981,Z2981⟩⟩,⟨⟨(R Z506 u76 76),(R Z4292 u86 86),(R (R Z7690 u40 40) u104 104),(R Z506 u76 76)⟩,⟨Z1499,Z5421,Z1499,Z1499⟩,⟨Z2318,Z6094,Z2318,Z2318⟩,⟨(R u63 Z3241 63),Z6962,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z706,Z4765,(R (R Z7780 u40 40) u104 104),Z706⟩,⟨Z1788,(R (R Z5585 u62 62) u126 126),Z1788,Z1788⟩,⟨(R u49 Z2515 49),(R Z6486 u92 92),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3437,Z7077,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3688,(R Z7365 u83 83),(R u65 Z66 65)⟩,⟨Z1065,Z5105,Z1065,Z1065⟩,⟨(R Z1971 u104 104),Z5750,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u63 Z2808 63),(R (R Z6736 u68 68) u92 92),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u15 Z309 15),Z3858,(R (R Z7614 u40 40) u104 104),(R u15 Z309 15)⟩,⟨Z1320,(R Z5348 u86 86),Z1320,Z1320⟩,⟨Z2210,(R (R Z5865 u62 62) u126 126),Z2210,Z2210⟩,⟨(R u63 Z3025 63),(R (R (R Z6865 u40 40) u68 68) u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4424,(R (R Z7716 u40 40) u104 104),(R u79 Z556 79)⟩,⟨(R (R Z1548 u86 86) u126 126),Z5464,(R (R Z1548 u86 86) u126 126),(R (R Z1548 u86 86) u126 126)⟩,⟨Z2349,(R Z6158 u116 116),Z2349,Z2349⟩,⟨(R u127 Z3261 127),(R (R Z6985 u40 40) u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z722,Z4813,(R Z7815 u116 116),Z722⟩,⟨Z1815,Z5614,Z1815,Z1815⟩,⟨(R u49 Z2543 49),(R (R Z6544 u40 40) u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3505,Z7126,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3733,Z7412,(R Z164 u20 20)⟩,⟨Z1129,Z5144,Z1129,Z1129⟩,⟨(R Z2028 u104 104),Z5777,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2855,(R (R Z6781 u68 68) u92 92),Z2855,Z2855⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4000,(R Z7644 u92 92),(R (R Z378 u24 24) u40 40)⟩,⟨(R (R Z1389 u83 83) u92 92),(R (R (R Z5372 u62 62) u86 86) u126 126),(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨Z2241,(R Z5988 u68 68),Z2241,Z2241⟩,⟨Z3079,Z6888,Z3079,Z3079⟩⟩,⟨⟨(R u15 Z619 15),Z4568,Z7739,(R u15 Z619 15)⟩,⟨(R Z1630 u24 24),Z5510,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2383,(R (R Z6322 u40 40) u104 104),Z2383,Z2383⟩,⟨Z3317,(R Z7006 u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4848 u62 62) u126 126),(R (R Z7832 u40 40) u104 104),(R u79 Z746 79)⟩,⟨(R (R Z1868 u68 68) u116 116),Z5650,(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨(R u113 Z2632 113),Z6622,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3542,Z7148,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3765,(R (R Z7446 u40 40) u104 104),(R u65 Z238 65)⟩,⟨Z1236,(R Z5175 u106 106),Z1236,Z1236⟩,⟨Z2122,(R (R Z5815 u62 62) u126 126),Z2122,Z2122⟩,⟨(R u49 Z2929 49),(R (R Z6818 u68 68) u92 92),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u65 Z447 65),Z4160,(R (R (R (R Z7670 u40 40) u92 92) u104 104) u116 116),(R u65 Z447 65)⟩,⟨Z1456,(R (R Z5397 u86 86) u106 106),Z1456,Z1456⟩,⟨(R u12 Z2261 12),Z6052,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3124,(R Z6921 u83 83),Z3124,Z3124⟩⟩,⟨⟨Z671,(R (R Z4692 u62 62) u126 126),Z7758,Z671⟩,⟨Z1733,Z5539,Z1733,Z1733⟩,⟨Z2454,Z6436,Z2454,Z2454⟩,⟨Z3372,Z7030,Z3372,Z3372⟩⟩,⟨⟨(R u15 (R u12 Z764 12) 15),Z4878,Z7851,(R u15 (R u12 Z764 12) 15)⟩,⟨Z1906,(R (R Z5701 u62 62) u126 126),Z1906,Z1906⟩,⟨(R u49 Z2712 49),(R (R Z6648 u40 40) u104 104),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3596,(R Z7167 u116 116),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3661,(R Z7344 u83 83),(R u65 Z27 65)⟩,⟨(R Z938 u20 20),(R Z5078 u86 86),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1948 u40 40),(R Z5733 u106 106),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R Z2777 u62 62),(R Z6718 u68 68),(R Z2777 u62 62),(R Z2777 u62 62)⟩⟩,⟨⟨Z286,Z3829,Z7579,Z286⟩,⟨Z1288,(R Z5331 u86 86),Z1288,Z1288⟩,⟨Z2150,(R Z5847 u106 106),Z2150,Z2150⟩,⟨Z2989,(R (R Z6845 u68 68) u116 116),Z2989,Z2989⟩⟩,⟨⟨(R Z510 u106 106),Z4316,Z7695,(R Z510 u106 106)⟩,⟨Z1503,Z5439,Z1503,Z1503⟩,⟨Z2328,Z6110,Z2328,Z2328⟩,⟨(R u127 Z3249 127),(R Z6971 u92 92),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z710,(R Z4786 u86 86),Z7786,Z710⟩,⟨Z1797,(R (R Z5597 u62 62) u126 126),Z1797,Z1797⟩,⟨(R u113 Z2526 113),(R (R Z6506 u40 40) u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3454,Z7103,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3706,(R (R (R Z7377 u40 40) u83 83) u104 104),(R u65 Z70 65)⟩,⟨(R (R Z1072 u81 81) u86 86),Z5116,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z1975,Z5757,Z1975,Z1975⟩,⟨(R u63 Z2820 63),(R (R (R Z6741 u40 40) u68 68) u104 104),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u79 Z335 79),Z3864,(R Z7624 u116 116),(R u79 Z335 79)⟩,⟨Z1324,(R Z5353 u86 86),Z1324,Z1324⟩,⟨Z2217,(R (R Z5871 u62 62) u126 126),Z2217,Z2217⟩,⟨Z3042,(R Z6870 u68 68),Z3042,Z3042⟩⟩,⟨⟨(R u12 Z573 12),Z4448,Z7723,(R u12 Z573 12)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5477,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2355,(R Z6264 u83 83),Z2355,Z2355⟩,⟨(R u63 Z3270 63),Z6991,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4819 u106 106),(R (R (R Z7820 u40 40) u104 104) u116 116),(R u15 Z728 15)⟩,⟨Z1821,(R (R Z5624 u62 62) u126 126),Z1821,Z1821⟩,⟨(R u49 Z2549 49),Z6556,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3521,(R (R Z7130 u40 40) u104 104),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3742,(R Z7423 u92 92),(R u1 Z201 1)⟩,⟨(R u88 Z1159 88),Z5148,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2086,Z5784,Z2086,Z2086⟩,⟨(R Z2881 u24 24),(R Z6789 u68 68),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),(R Z4021 u106 106),(R Z7648 u92 92),(R (R Z401 u68 68) u104 104)⟩,⟨Z1398,(R Z5378 u86 86),Z1398,Z1398⟩,⟨(R u12 Z2246 12),(R (R (R Z6002 u40 40) u68 68) u104 104),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3087,Z6892,Z3087,Z3087⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4587 u62 62) u126 126),Z7746,(R u15 Z630 15)⟩,⟨(R Z1655 u92 92),Z5515,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R (R Z2397 u106 106) u126 126),Z6328,(R (R Z2397 u106 106) u126 126),(R (R Z2397 u106 106) u126 126)⟩,⟨Z3321,Z7014,Z3321,Z3321⟩⟩,⟨⟨(R u79 Z750 79),Z4856,(R Z7837 u116 116),(R u79 Z750 79)⟩,⟨Z1873,Z5654,Z1873,Z1873⟩,⟨Z2658,(R (R Z6631 u40 40) u104 104),Z2658,Z2658⟩,⟨Z3557,(R (R Z7154 u40 40) u104 104),Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z249,Z3774,(R (R Z7468 u40 40) u104 104),Z249⟩,⟨Z1259,(R (R Z5186 u62 62) u126 126),Z1259,Z1259⟩,⟨(R Z2133 u106 106),(R Z5821 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2943 113),(R (R Z6824 u68 68) u92 92),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z455,(R (R Z4188 u62 62) u126 126),(R Z7674 u92 92),Z455⟩,⟨Z1478,(R (R (R (R Z5402 u62 62) u86 86) u106 106) u126 126),Z1478,Z1478⟩,⟨Z2274,Z6060,Z2274,Z2274⟩,⟨(R u127 Z3162 127),(R Z6926 u83 83),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z690,(R (R Z4719 u62 62) u126 126),Z7762,Z690⟩,⟨Z1737,Z5543,Z1737,Z1737⟩,⟨(R Z2478 u40 40),(R Z6450 u92 92),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3392,(R Z7035 u116 116),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z768 15),(R Z4884 u106 106),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1918,Z5705,Z1918,Z1918⟩,⟨(R u113 Z2731 113),(R (R Z6652 u40 40) u104 104),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3616,(R Z7171 u116 116),Z3616,Z3616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3632,(R (R (R Z7300 u40 40) u83 83) u104 104),(R u1 Z5 1)⟩,⟨(R u79 Z793 79),Z4891,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1924,Z5713,Z1924,Z1924⟩,⟨(R u113 Z2743 113),Z6668,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z262,Z3799,(R (R Z7473 u40 40) u104 104),Z262⟩,⟨Z1267,(R (R Z5192 u62 62) u126 126),Z1267,Z1267⟩,⟨Z2139,Z5833,Z2139,Z2139⟩,⟨(R u113 Z2955 113),(R (R (R Z6832 u40 40) u68 68) u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u12 Z470 12),(R Z4275 u86 86),(R Z7681 u92 92),(R u12 Z470 12)⟩,⟨Z1490,(R (R (R Z5411 u62 62) u86 86) u126 126),Z1490,Z1490⟩,⟨(R (R Z2291 u76 76) u106 106),(R (R Z6075 u40 40) u104 104),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨(R Z3175 u126 126),Z6933,(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨Z695,Z4753,(R Z7767 u116 116),Z695⟩,⟨Z1761,(R (R Z5558 u62 62) u126 126),Z1761,Z1761⟩,⟨(R Z2502 u104 104),(R (R (R Z6466 u40 40) u92 92) u104 104),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3399,(R Z7064 u83 83),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z35,Z3670,(R Z7351 u83 83),Z35⟩,⟨Z1026,(R (R (R Z5087 u62 62) u86 86) u126 126),Z1026,Z1026⟩,⟨Z1958,Z5740,Z1958,Z1958⟩,⟨(R Z2800 u126 126),(R Z6725 u68 68),(R Z2800 u126 126),(R Z2800 u126 126)⟩⟩,⟨⟨(R Z297 u86 86),Z3842,Z7588,(R Z297 u86 86)⟩,⟨Z1295,(R Z5337 u86 86),Z1295,Z1295⟩,⟨Z2155,(R (R (R Z5852 u62 62) u106 106) u126 126),Z2155,Z2155⟩,⟨(R (R Z3012 u106 106) u126 126),(R (R Z6853 u68 68) u116 116),(R (R Z3012 u106 106) u126 126),(R (R Z3012 u106 106) u126 126)⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z4360,Z7700,(R u15 (R u12 Z518 12) 15)⟩,⟨Z1512,Z5455,Z1512,Z1512⟩,⟨Z2340,Z6128,Z2340,Z2340⟩,⟨(R u127 Z3254 127),(R Z6977 u92 92),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z715,(R Z4793 u86 86),(R (R Z7797 u40 40) u104 104),Z715⟩,⟨Z1808,Z5604,Z1808,Z1808⟩,⟨(R u113 Z2532 113),Z6513,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3463,(R Z7112 u92 92),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3719,(R (R (R Z7382 u40 40) u83 83) u104 104),(R u1 Z104 1)⟩,⟨Z1086,Z5128,Z1086,Z1086⟩,⟨(R Z2001 u40 40),(R Z5768 u106 106),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z2840 127),(R Z6747 u68 68),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z346 79),Z3881,(R (R (R Z7636 u40 40) u92 92) u104 104),(R u79 Z346 79)⟩,⟨Z1341,(R Z5363 u86 86),Z1341,Z1341⟩,⟨Z2229,(R (R Z5967 u68 68) u83 83),Z2229,Z2229⟩,⟨(R u127 Z3056 127),(R Z6877 u68 68),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u12 Z582 12),Z4484,(R Z7730 u116 116),(R u12 Z582 12)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5498 u62 62) u126 126),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2366,(R Z6292 u83 83),Z2366,Z2366⟩,⟨(R u127 Z3295 127),Z6996,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z737 15),Z4827,(R (R Z7825 u40 40) u104 104),(R u15 Z737 15)⟩,⟨Z1832,(R (R (R Z5637 u62 62) u106 106) u126 126),Z1832,Z1832⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6568,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3530,Z7135,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3758,(R Z7432 u92 92),(R u65 Z221 65)⟩,⟨(R u88 Z1218 88),(R Z5158 u106 106),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2095,Z5792,Z2095,Z2095⟩,⟨(R u88 Z2889 88),(R Z6809 u68 68),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4047 u62 62) u126 126),(R Z7658 u92 92),(R u1 Z426 1)⟩,⟨Z1407,(R Z5386 u86 86),Z1407,Z1407⟩,⟨(R u12 Z2252 12),(R Z6024 u68 68),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3109,Z6897,Z3109,Z3109⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4648 u62 62) u126 126),(R (R (R Z7751 u40 40) u104 104) u116 116),(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5520 u62 62) u126 126),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6348,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3327,(R (R (R Z7019 u40 40) u104 104) u116 116),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z757 79),Z4864,Z7842,(R u79 Z757 79)⟩,⟨Z1894,Z5663,Z1894,Z1894⟩,⟨(R Z2671 u20 20),(R (R Z6638 u40 40) u104 104),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3575,Z7159,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3639,(R Z7330 u83 83),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4900 u62 62) u126 126),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1932,Z5723,Z1932,Z1932⟩,⟨Z2753,Z6688,Z2753,Z2753⟩⟩,⟨⟨Z269,Z3813,Z7482,Z269⟩,⟨Z1274,(R Z5319 u86 86),Z1274,Z1274⟩,⟨Z2143,(R Z5839 u106 106),Z2143,Z2143⟩,⟨Z2965,(R (R Z6836 u68 68) u116 116),Z2965,Z2965⟩⟩,⟨⟨Z484,(R Z4283 u86 86),(R (R Z7685 u92 92) u116 116),Z484⟩,⟨Z1495,(R (R (R Z5416 u62 62) u86 86) u126 126),Z1495,Z1495⟩,⟨Z2300,Z6084,Z2300,Z2300⟩,⟨(R u63 Z3235 63),(R Z6959 u92 92),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z703,Z4760,(R (R Z7777 u40 40) u104 104),Z703⟩,⟨Z1770,(R (R Z5576 u62 62) u126 126),Z1770,Z1770⟩,⟨(R u49 Z2509 49),(R Z6472 u92 92),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3420,(R Z7070 u92 92),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3683,(R Z7357 u83 83),(R u1 Z40 1)⟩,⟨Z1049,Z5100,Z1049,Z1049⟩,⟨Z1968,Z5747,Z1968,Z1968⟩,⟨(R (R Z2804 u86 86) u126 126),(R Z6729 u68 68),(R (R Z2804 u86 86) u126 126),(R (R Z2804 u86 86) u126 126)⟩⟩,⟨⟨(R u15 Z302 15),Z3849,(R Z7602 u116 116),(R u15 Z302 15)⟩,⟨Z1304,(R Z5342 u86 86),Z1304,Z1304⟩,⟨Z2189,Z5860,Z2189,Z2189⟩,⟨(R (R Z3016 u106 106) u126 126),(R Z6857 u68 68),(R (R Z3016 u106 106) u126 126),(R (R Z3016 u106 106) u126 126)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4417 u62 62) u126 126),(R (R Z7713 u40 40) u104 104),(R u79 Z550 79)⟩,⟨Z1529,Z5461,Z1529,Z1529⟩,⟨Z2345,(R (R Z6144 u40 40) u104 104),Z2345,Z2345⟩,⟨(R u127 Z3258 127),(R Z6981 u92 92),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z719,Z4800,(R (R Z7801 u40 40) u104 104),Z719⟩,⟨Z1812,Z5608,Z1812,Z1812⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6540,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3498,(R (R Z7121 u40 40) u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3725,(R Z7393 u83 83),(R u12 Z146 12)⟩,⟨(R (R Z1099 u18 18) u24 24),Z5138,(R (R Z1099 u18 18) u24 24),(R (R Z1099 u18 18) u24 24)⟩,⟨(R Z2024 u104 104),(R Z5772 u106 106),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z2849 127),(R (R Z6777 u68 68) u83 83),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z374 u24 24),(R (R Z3970 u62 62) u126 126),(R (R Z7640 u92 92) u116 116),(R Z374 u24 24)⟩,⟨Z1366,(R Z5369 u86 86),Z1366,Z1366⟩,⟨Z2237,(R Z5979 u68 68),Z2237,Z2237⟩,⟨(R u127 Z3063 127),(R (R Z6882 u68 68) u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u12 Z588 12),(R (R Z4552 u62 62) u126 126),Z7735,(R u12 Z588 12)⟩,⟨(R Z1627 u24 24),Z5506,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R Z2374 u62 62),Z6312,(R Z2374 u62 62),(R Z2374 u62 62)⟩,⟨(R u127 Z3299 127),Z7000,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4837 u62 62) u126 126),(R (R Z7829 u40 40) u104 104),(R u79 Z743 79)⟩,⟨Z1846,Z5647,Z1846,Z1846⟩,⟨(R u49 Z2597 49),(R (R Z6604 u40 40) u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3536,(R Z7142 u116 116),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3762,Z7438,(R u65 Z232 65)⟩,⟨(R u88 Z1228 88),(R Z5165 u106 106),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2107,(R (R Z5806 u62 62) u126 126),Z2107,Z2107⟩,⟨(R u49 Z2920 49),(R (R Z6815 u68 68) u116 116),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z440 65),Z4140,(R (R (R Z7667 u40 40) u92 92) u104 104),(R u65 Z440 65)⟩,⟨Z1447,(R (R Z5390 u86 86) u106 106),Z1447,Z1447⟩,⟨(R u12 Z2258 12),Z6032,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨(R (R Z3121 u92 92) u116 116),(R Z6917 u83 83),(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩⟩,⟨⟨(R u79 Z659 79),(R (R (R Z4672 u62 62) u106 106) u126 126),Z7755,(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5534,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6412,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3353,Z7023,Z3353,Z3353⟩⟩,⟨⟨(R u15 Z761 15),Z4872,Z7848,(R u15 Z761 15)⟩,⟨Z1900,(R (R Z5679 u62 62) u126 126),Z1900,Z1900⟩,⟨(R u49 Z2705 49),(R (R (R Z6643 u40 40) u104 104) u116 116),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3589,(R Z7164 u116 116),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3645,(R (R Z7339 u83 83) u92 92),(R u65 Z23 65)⟩,⟨(R u84 (R u82 Z906 82) 84),(R Z5074 u86 86),(R u84 (R u82 Z906 82) 84),(R u84 (R u82 Z906 82) 84)⟩,⟨Z1942,Z5730,Z1942,Z1942⟩,⟨Z2769,Z6712,Z2769,Z2769⟩⟩,⟨⟨Z277,Z3823,(R (R (R Z7571 u40 40) u92 92) u104 104),Z277⟩,⟨(R Z1285 u81 81),(R Z5327 u86 86),(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨Z2147,(R Z5844 u106 106),Z2147,Z2147⟩,⟨(R Z2986 u62 62),(R Z6842 u68 68),(R Z2986 u62 62),(R Z2986 u62 62)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4305 u86 86),Z7691,(R (R Z507 u76 76) u106 106)⟩,⟨Z1500,(R (R Z5430 u62 62) u126 126),Z1500,Z1500⟩,⟨Z2319,Z6096,Z2319,Z2319⟩,⟨(R u63 Z3244 63),(R (R Z6964 u40 40) u104 104),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z707,Z4766,(R (R Z7781 u40 40) u104 104),Z707⟩,⟨Z1789,(R (R Z5586 u62 62) u126 126),Z1789,Z1789⟩,⟨(R u49 Z2518 49),(R Z6488 u92 92),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3439,(R Z7079 u116 116),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3697,(R Z7368 u83 83),(R u82 (R u65 Z67 65) 82)⟩,⟨Z1069,Z5111,Z1069,Z1069⟩,⟨(R Z1972 u104 104),(R (R Z5751 u62 62) u126 126),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u63 Z2811 63),(R Z6737 u68 68),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u15 Z320 15),Z3860,(R (R (R Z7615 u40 40) u104 104) u116 116),(R u15 Z320 15)⟩,⟨Z1321,(R Z5350 u86 86),Z1321,Z1321⟩,⟨Z2211,(R (R Z5868 u62 62) u126 126),Z2211,Z2211⟩,⟨(R u63 Z3031 63),(R (R (R (R Z6866 u40 40) u68 68) u104 104) u116 116),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4432,(R (R Z7717 u40 40) u104 104),(R u79 Z557 79)⟩,⟨(R (R Z1550 u86 86) u126 126),Z5465,(R (R Z1550 u86 86) u126 126),(R (R Z1550 u86 86) u126 126)⟩,⟨Z2350,Z6162,Z2350,Z2350⟩,⟨(R u127 Z3263 127),Z6986,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z723,Z4815,Z7817,Z723⟩,⟨Z1817,Z5615,Z1817,Z1817⟩,⟨(R u49 Z2544 49),Z6546,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3506,Z7127,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z194,Z3735,Z7413,Z194⟩,⟨(R Z1153 u24 24),Z5145,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2029,(R (R Z5778 u62 62) u126 126),Z2029,Z2029⟩,⟨Z2859,(R Z6782 u68 68),Z2859,Z2859⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4004,(R (R (R Z7645 u40 40) u92 92) u104 104),(R (R Z379 u24 24) u40 40)⟩,⟨(R Z1390 u92 92),(R Z5373 u86 86),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2242,(R Z5990 u68 68),Z2242,Z2242⟩,⟨Z3080,(R Z6889 u92 92),Z3080,Z3080⟩⟩,⟨⟨(R u15 Z620 15),Z4572,Z7740,(R u15 Z620 15)⟩,⟨(R Z1631 u24 24),Z5511,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2389,(R (R Z6323 u40 40) u104 104),Z2389,Z2389⟩,⟨Z3318,Z7008,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z747 79),Z4849,Z7833,(R u79 Z747 79)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R Z5651 u62 62) u126 126),(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116)⟩,⟨(R u113 Z2634 113),Z6624,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3543,Z7150,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3767,(R Z7450 u116 116),(R u65 Z239 65)⟩,⟨Z1254,(R Z5176 u106 106),Z1254,Z1254⟩,⟨Z2125,(R (R Z5816 u62 62) u126 126),Z2125,Z2125⟩,⟨(R u49 Z2932 49),(R (R Z6819 u68 68) u92 92),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4164 u106 106),(R (R (R Z7671 u40 40) u92 92) u104 104),(R u65 Z449 65)⟩,⟨Z1468,(R (R Z5398 u86 86) u106 106),Z1468,Z1468⟩,⟨(R u12 Z2262 12),(R Z6054 u92 92),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨(R u63 Z3137 63),(R Z6922 u83 83),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z676,Z4696,Z7759,Z676⟩,⟨Z1734,Z5540,Z1734,Z1734⟩,⟨(R Z2475 u40 40),Z6442,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3375,Z7032,Z3375,Z3375⟩⟩,⟨⟨(R u15 (R u12 Z765 12) 15),Z4879,(R Z7852 u116 116),(R u15 (R u12 Z765 12) 15)⟩,⟨Z1907,Z5702,Z1907,Z1907⟩,⟨(R u49 Z2717 49),(R (R Z6649 u40 40) u104 104),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3613,Z7168,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3663,(R (R (R Z7346 u40 40) u83 83) u104 104),(R u65 Z28 65)⟩,⟨(R Z940 u20 20),(R (R Z5081 u86 86) u106 106),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1950 u40 40),(R Z5734 u106 106),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R Z2778 u62 62),(R Z6720 u68 68),(R Z2778 u62 62),(R Z2778 u62 62)⟩⟩,⟨⟨Z288,Z3830,(R (R Z7581 u40 40) u104 104),Z288⟩,⟨Z1289,(R Z5332 u86 86),Z1289,Z1289⟩,⟨Z2151,(R Z5848 u106 106),Z2151,Z2151⟩,⟨(R Z2990 u62 62),(R Z6846 u68 68),(R Z2990 u62 62),(R Z2990 u62 62)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4320,Z7696,(R (R Z511 u76 76) u106 106)⟩,⟨Z1505,Z5441,Z1505,Z1505⟩,⟨Z2329,Z6112,Z2329,Z2329⟩,⟨(R u127 Z3250 127),(R Z6972 u92 92),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z711,(R Z4788 u86 86),(R Z7788 u116 116),Z711⟩,⟨Z1798,Z5598,Z1798,Z1798⟩,⟨(R u113 Z2527 113),(R (R Z6507 u40 40) u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3456,Z7105,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3708,(R (R (R Z7378 u40 40) u83 83) u104 104),(R u82 (R u65 Z71 65) 82)⟩,⟨(R (R Z1074 u81 81) u86 86),Z5124,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R Z1976 u104 104),Z5759,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u63 Z2823 63),(R Z6742 u68 68),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u79 Z340 79),Z3866,(R Z7630 u116 116),(R u79 Z340 79)⟩,⟨(R u82 Z1331 82),(R (R Z5356 u86 86) u106 106),(R u82 Z1331 82),(R u82 Z1331 82)⟩,⟨Z2218,(R (R Z5872 u62 62) u126 126),Z2218,Z2218⟩,⟨(R u127 Z3045 127),(R Z6872 u68 68),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u12 Z574 12),Z4452,(R Z7724 u116 116),(R u12 Z574 12)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5481 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2357,(R (R (R Z6266 u40 40) u83 83) u104 104),Z2357,Z2357⟩,⟨(R u63 Z3271 63),Z6992,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4822,(R (R Z7821 u40 40) u104 104),(R u15 Z730 15)⟩,⟨Z1822,(R (R Z5631 u62 62) u126 126),Z1822,Z1822⟩,⟨(R u113 Z2572 113),(R Z6558 u116 116),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3524,Z7131,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3745,(R Z7424 u92 92),(R u1 Z206 1)⟩,⟨(R Z1181 u83 83),(R Z5150 u106 106),(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨Z2087,(R (R Z5785 u62 62) u126 126),Z2087,Z2087⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6791 u68 68),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨Z406,Z4028,(R (R Z7649 u92 92) u116 116),Z406⟩,⟨(R u12 Z1400 12),(R Z5380 u86 86),(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨Z2248,(R (R (R Z6003 u40 40) u68 68) u104 104),Z2248,Z2248⟩,⟨Z3091,Z6893,Z3091,Z3091⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4588 u62 62) u126 126),Z7747,(R u15 Z634 15)⟩,⟨Z1659,Z5516,Z1659,Z1659⟩,⟨(R Z2398 u126 126),Z6332,(R Z2398 u126 126),(R Z2398 u126 126)⟩,⟨Z3323,Z7015,Z3323,Z3323⟩⟩,⟨⟨(R u79 Z751 79),Z4857,Z7838,(R u79 Z751 79)⟩,⟨Z1874,Z5659,Z1874,Z1874⟩,⟨Z2664,(R (R Z6632 u40 40) u104 104),Z2664,Z2664⟩,⟨Z3559,(R (R (R Z7155 u40 40) u104 104) u116 116),Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z250,Z3793,(R (R Z7469 u40 40) u104 104),Z250⟩,⟨Z1260,Z5188,Z1260,Z1260⟩,⟨(R Z2134 u106 106),(R (R (R Z5822 u62 62) u106 106) u126 126),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u113 Z2946 113),(R (R Z6825 u68 68) u92 92),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z459,(R Z4256 u86 86),(R Z7676 u92 92),Z459⟩,⟨Z1479,(R Z5404 u86 86),Z1479,Z1479⟩,⟨Z2276,Z6062,Z2276,Z2276⟩,⟨(R u127 Z3163 127),(R Z6927 u83 83),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z691,(R (R Z4720 u62 62) u126 126),(R Z7763 u116 116),Z691⟩,⟨Z1750,(R Z5544 u106 106),Z1750,Z1750⟩,⟨(R Z2479 u40 40),(R Z6454 u92 92),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3393,Z7036,Z3393,Z3393⟩⟩,⟨⟨(R u79 Z786 79),(R Z4885 u106 106),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1919,(R (R Z5706 u62 62) u126 126),Z1919,Z1919⟩,⟨(R u113 Z2732 113),Z6656,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3617,(R (R Z7295 u83 83) u92 92),Z3617,Z3617⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3633,(R Z7303 u83 83),(R u1 Z8 1)⟩,⟨(R u79 Z794 79),(R (R Z4893 u62 62) u126 126),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1929,Z5714,Z1929,Z1929⟩,⟨(R u113 Z2744 113),Z6672,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z263,Z3800,Z7474,Z263⟩,⟨Z1268,(R Z5313 u86 86),Z1268,Z1268⟩,⟨Z2140,Z5835,Z2140,Z2140⟩,⟨(R u113 Z2956 113),(R Z6833 u68 68),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u12 Z471 12),(R Z4276 u86 86),(R (R Z7682 u92 92) u116 116),(R u12 Z471 12)⟩,⟨Z1491,(R Z5413 u86 86),Z1491,Z1491⟩,⟨(R (R Z2292 u76 76) u106 106),(R (R Z6076 u40 40) u104 104),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R u63 Z3232 63),(R Z6934 u92 92),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z696,Z4754,Z7768,Z696⟩,⟨(R Z1762 u106 106),(R (R Z5565 u62 62) u126 126),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2503,(R (R (R Z6467 u40 40) u92 92) u104 104),Z2503,Z2503⟩,⟨Z3410,(R Z7066 u83 83),Z3410,Z3410⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3672,(R Z7352 u83 83),(R u1 Z36 1)⟩,⟨Z1038,Z5089,Z1038,Z1038⟩,⟨Z1959,(R (R Z5742 u62 62) u126 126),Z1959,Z1959⟩,⟨(R (R Z2801 u86 86) u126 126),(R Z6726 u68 68),(R (R Z2801 u86 86) u126 126),(R (R Z2801 u86 86) u126 126)⟩⟩,⟨⟨(R Z298 u86 86),Z3843,(R (R Z7590 u40 40) u104 104),(R Z298 u86 86)⟩,⟨Z1298,(R (R (R Z5339 u62 62) u86 86) u126 126),Z1298,Z1298⟩,⟨Z2156,Z5857,Z2156,Z2156⟩,⟨(R Z3013 u126 126),(R Z6854 u68 68),(R Z3013 u126 126),(R Z3013 u126 126)⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),(R (R Z4368 u62 62) u126 126),Z7704,(R u15 (R u12 Z519 12) 15)⟩,⟨Z1514,Z5456,Z1514,Z1514⟩,⟨Z2342,Z6130,Z2342,Z2342⟩,⟨(R u127 Z3255 127),(R Z6978 u92 92),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z716,(R Z4795 u86 86),(R (R Z7798 u40 40) u104 104),Z716⟩,⟨Z1809,Z5605,Z1809,Z1809⟩,⟨(R u113 Z2534 113),(R Z6522 u116 116),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3464,(R Z7114 u92 92),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3721,(R Z7386 u83 83),(R u65 Z127 65)⟩,⟨Z1096,Z5135,Z1096,Z1096⟩,⟨(R Z2002 u40 40),(R Z5769 u106 106),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z2841 127),(R (R Z6764 u68 68) u83 83),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z349,Z3882,(R Z7637 u92 92),Z349⟩,⟨Z1343,(R Z5364 u86 86),Z1343,Z1343⟩,⟨Z2230,(R Z5970 u68 68),Z2230,Z2230⟩,⟨(R u127 Z3057 127),(R Z6879 u68 68),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u12 Z585 12),Z4492,(R Z7731 u116 116),(R u12 Z585 12)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5502 u62 62) u126 126),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2369 u62 62),(R Z6302 u92 92),(R Z2369 u62 62),(R Z2369 u62 62)⟩,⟨(R u127 Z3296 127),Z6997,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z739 15),(R Z4831 u106 106),(R (R Z7826 u40 40) u104 104),(R u15 Z739 15)⟩,⟨Z1833,Z5639,Z1833,Z1833⟩,⟨(R u113 (R u82 Z2577 82) 113),(R (R Z6575 u40 40) u104 104),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3531,Z7136,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3759,(R Z7433 u92 92),(R u65 Z225 65)⟩,⟨(R u88 (R u84 Z1225 84) 88),Z5160,(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2096,(R (R Z5795 u62 62) u126 126),Z2096,Z2096⟩,⟨(R u88 Z2900 88),(R (R (R Z6811 u40 40) u68 68) u104 104),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨Z429,(R (R Z4048 u62 62) u126 126),(R (R (R Z7660 u40 40) u92 92) u104 104),Z429⟩,⟨(R u12 Z1410 12),(R Z5387 u86 86),(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨Z2254,(R Z6026 u68 68),Z2254,Z2254⟩,⟨(R Z3118 u116 116),(R Z6898 u116 116),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4652 u106 106),(R (R Z7752 u40 40) u104 104),(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5531 u62 62) u126 126),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6402 u92 92),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3328,(R (R Z7020 u40 40) u104 104),Z3328,Z3328⟩⟩,⟨⟨Z758,Z4866,Z7845,Z758⟩,⟨Z1896,(R Z5665 u106 106),Z1896,Z1896⟩,⟨(R Z2672 u20 20),(R (R Z6639 u40 40) u104 104),(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3578,(R Z7160 u116 116),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3641,(R (R Z7332 u83 83) u92 92),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4901,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1933,(R (R Z5724 u62 62) u126 126),Z1933,Z1933⟩,⟨Z2756,Z6700,Z2756,Z2756⟩⟩,⟨⟨Z270,Z3814,(R Z7487 u116 116),Z270⟩,⟨Z1280,(R (R Z5320 u86 86) u106 106),Z1280,Z1280⟩,⟨Z2144,(R Z5841 u106 106),Z2144,Z2144⟩,⟨Z2968,(R Z6837 u68 68),Z2968,Z2968⟩⟩,⟨⟨Z491,(R Z4284 u86 86),(R (R Z7686 u92 92) u116 116),Z491⟩,⟨Z1496,(R (R (R Z5417 u62 62) u86 86) u126 126),Z1496,Z1496⟩,⟨Z2312,(R Z6089 u116 116),Z2312,Z2312⟩,⟨(R u63 Z3237 63),Z6960,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z704,(R Z4761 u106 106),(R (R Z7778 u40 40) u104 104),Z704⟩,⟨Z1782,(R (R Z5580 u62 62) u126 126),Z1782,Z1782⟩,⟨(R u49 Z2510 49),(R Z6480 u92 92),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3432,Z7071,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3684,(R Z7361 u83 83),(R u1 Z42 1)⟩,⟨Z1063,(R (R Z5101 u62 62) u126 126),Z1063,Z1063⟩,⟨Z1969,Z5748,Z1969,Z1969⟩,⟨(R (R Z2805 u86 86) u126 126),(R Z6730 u68 68),(R (R Z2805 u86 86) u126 126),(R (R Z2805 u86 86) u126 126)⟩⟩,⟨⟨(R u15 Z305 15),Z3854,Z7603,(R u15 Z305 15)⟩,⟨Z1307,(R (R Z5345 u86 86) u106 106),Z1307,Z1307⟩,⟨Z2191,(R (R Z5861 u62 62) u126 126),Z2191,Z2191⟩,⟨(R (R Z3017 u106 106) u126 126),(R (R (R Z6863 u40 40) u68 68) u104 104),(R (R Z3017 u106 106) u126 126),(R (R Z3017 u106 106) u126 126)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4419 u62 62) u126 126),(R (R Z7714 u40 40) u104 104),(R u79 Z551 79)⟩,⟨Z1532,Z5462,Z1532,Z1532⟩,⟨Z2347,Z6146,Z2347,Z2347⟩,⟨(R u127 Z3259 127),Z6982,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z720,Z4811,(R (R Z7802 u40 40) u104 104),Z720⟩,⟨Z1813,(R Z5610 u106 106),Z1813,Z1813⟩,⟨Z2541,(R (R Z6542 u40 40) u104 104),Z2541,Z2541⟩,⟨Z3500,Z7123,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3726,(R (R Z7395 u83 83) u116 116),(R u12 Z152 12)⟩,⟨(R Z1100 u24 24),Z5140,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R Z2025 u104 104),(R (R (R Z5773 u62 62) u106 106) u126 126),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z2850 127),(R (R Z6778 u68 68) u83 83),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z3988 u86 86),(R Z7641 u92 92),(R (R Z376 u24 24) u40 40)⟩,⟨Z1383,(R Z5370 u86 86),Z1383,Z1383⟩,⟨Z2238,(R (R Z5982 u68 68) u92 92),Z2238,Z2238⟩,⟨Z3068,(R Z6883 u68 68),Z3068,Z3068⟩⟩,⟨⟨(R u12 Z590 12),Z4560,Z7736,(R u12 Z590 12)⟩,⟨(R Z1628 u24 24),(R (R Z5507 u62 62) u126 126),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2376,Z6316,Z2376,Z2376⟩,⟨(R u127 Z3300 127),(R (R Z7002 u40 40) u104 104),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4842 u106 106),(R (R (R Z7830 u40 40) u104 104) u116 116),(R u79 Z744 79)⟩,⟨(R (R Z1866 u68 68) u104 104),Z5648,(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u49 Z2598 49),Z6608,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3538,Z7143,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3763,(R Z7441 u116 116),(R u65 Z233 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z5169,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2108,(R (R Z5810 u62 62) u126 126),Z2108,Z2108⟩,⟨(R u49 Z2921 49),(R Z6816 u68 68),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z441 65),Z4144,(R (R (R Z7668 u40 40) u92 92) u104 104),(R u65 Z441 65)⟩,⟨Z1452,(R Z5395 u86 86),Z1452,Z1452⟩,⟨Z2259,(R Z6040 u83 83),Z2259,Z2259⟩,⟨(R (R Z3122 u92 92) u116 116),(R Z6919 u83 83),(R (R Z3122 u92 92) u116 116),(R (R Z3122 u92 92) u116 116)⟩⟩,⟨⟨(R u79 Z660 79),Z4676,(R Z7756 u116 116),(R u79 Z660 79)⟩,⟨Z1712,(R Z5535 u106 106),Z1712,Z1712⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6423 u40 40) u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3357,Z7026,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4875 u62 62) u126 126),(R Z7849 u116 116),(R u15 Z762 15)⟩,⟨Z1901,(R (R Z5686 u62 62) u126 126),Z1901,Z1901⟩,⟨(R u49 Z2706 49),(R (R (R Z6644 u40 40) u104 104) u116 116),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3591,Z7165,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3649,(R (R Z7341 u83 83) u92 92),(R u65 Z24 65)⟩,⟨(R (R u82 (R Z915 u81 81) 82) u86 86),(R Z5075 u86 86),(R (R u82 (R Z915 u81 81) 82) u86 86),(R (R u82 (R Z915 u81 81) 82) u86 86)⟩,⟨Z1943,(R (R Z5731 u62 62) u126 126),Z1943,Z1943⟩,⟨(R Z2775 u62 62),(R Z6713 u68 68),(R Z2775 u62 62),(R Z2775 u62 62)⟩⟩,⟨⟨Z282,Z3826,(R Z7576 u92 92),Z282⟩,⟨(R Z1286 u81 81),(R Z5329 u86 86),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨Z2148,(R Z5845 u106 106),Z2148,Z2148⟩,⟨(R Z2987 u62 62),(R Z6843 u68 68),(R Z2987 u62 62),(R Z2987 u62 62)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4307 u86 86),Z7692,(R (R Z508 u76 76) u106 106)⟩,⟨Z1501,Z5432,Z1501,Z1501⟩,⟨Z2326,Z6098,Z2326,Z2326⟩,⟨(R u63 Z3247 63),(R Z6968 u116 116),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z708,(R (R Z4767 u62 62) u126 126),Z7783,Z708⟩,⟨Z1791,Z5587,Z1791,Z1791⟩,⟨(R u49 Z2524 49),(R Z6490 u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3451,Z7097,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3701,(R (R (R Z7370 u40 40) u83 83) u104 104),(R u65 Z68 65)⟩,⟨(R (R Z1070 u81 81) u86 86),Z5112,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R Z1973 u104 104),(R (R Z5752 u62 62) u126 126),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u63 Z2814 63),(R Z6738 u68 68),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z328 79),Z3861,(R (R Z7616 u40 40) u104 104),(R u79 Z328 79)⟩,⟨(R u82 Z1322 82),(R (R (R Z5351 u62 62) u86 86) u126 126),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨Z2212,Z5869,Z2212,Z2212⟩,⟨(R u63 Z3035 63),(R (R (R Z6867 u40 40) u68 68) u104 104),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R Z562 u76 76),Z4440,Z7718,(R Z562 u76 76)⟩,⟨(R (R Z1551 u86 86) u126 126),(R Z5466 u106 106),(R (R Z1551 u86 86) u126 126),(R (R Z1551 u86 86) u126 126)⟩,⟨Z2352,Z6168,Z2352,Z2352⟩,⟨Z3264,(R Z6989 u116 116),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z726 15),Z4816,(R (R Z7818 u40 40) u104 104),(R u15 Z726 15)⟩,⟨Z1818,(R (R Z5616 u62 62) u126 126),Z1818,Z1818⟩,⟨(R u49 Z2546 49),Z6548,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3517,Z7128,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3737,Z7414,(R u1 Z199 1)⟩,⟨(R Z1154 u24 24),Z5146,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2083,(R (R Z5782 u62 62) u126 126),Z2083,Z2083⟩,⟨Z2860,(R (R (R Z6786 u40 40) u68 68) u104 104),Z2860,Z2860⟩⟩,⟨⟨(R u88 Z382 88),Z4012,(R Z7646 u92 92),(R u88 Z382 88)⟩,⟨(R (R Z1392 u83 83) u92 92),(R (R Z5375 u86 86) u106 106),(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨Z2243,(R Z5992 u68 68),Z2243,Z2243⟩,⟨Z3085,Z6890,Z3085,Z3085⟩⟩,⟨⟨(R u15 Z621 15),Z4580,(R (R Z7741 u40 40) u104 104),(R u15 Z621 15)⟩,⟨(R u88 Z1646 88),Z5512,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R (R Z2395 u106 106) u126 126),(R (R Z6324 u40 40) u104 104),(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩,⟨Z3319,(R (R Z7009 u40 40) u104 104),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z748 79),(R Z4852 u106 106),Z7835,(R u79 Z748 79)⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R Z5652 u62 62) u126 126),(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,⟨(R (R Z2645 u83 83) u116 116),Z6628,(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,⟨Z3553,(R (R Z7152 u40 40) u104 104),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z244,Z3771,(R (R Z7454 u40 40) u104 104),Z244⟩,⟨Z1256,(R (R (R Z5177 u62 62) u106 106) u126 126),Z1256,Z1256⟩,⟨(R Z2130 u106 106),(R Z5818 u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2935,(R (R (R (R Z6822 u40 40) u68 68) u92 92) u104 104),Z2935,Z2935⟩⟩,⟨⟨(R u65 Z450 65),Z4172,(R (R (R Z7672 u40 40) u92 92) u104 104),(R u65 Z450 65)⟩,⟨Z1470,(R (R Z5399 u86 86) u106 106),Z1470,Z1470⟩,⟨Z2263,(R Z6056 u92 92),Z2263,Z2263⟩,⟨(R u63 Z3139 63),(R Z6923 u83 83),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z688,(R (R Z4708 u62 62) u126 126),(R Z7760 u116 116),Z688⟩,⟨Z1735,(R (R Z5541 u62 62) u126 126),Z1735,Z1735⟩,⟨(R Z2476 u40 40),Z6444,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3378,Z7033,Z3378,Z3378⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4882 u62 62) u126 126),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1911,Z5703,Z1911,Z1911⟩,⟨(R u49 Z2719 49),(R (R Z6650 u40 40) u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3614,Z7169,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3665,(R Z7347 u83 83),(R u65 Z30 65)⟩,⟨(R Z941 u20 20),(R Z5084 u86 86),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1955,(R Z5736 u106 106),Z1955,Z1955⟩,⟨(R Z2779 u62 62),(R Z6721 u68 68),(R Z2779 u62 62),(R Z2779 u62 62)⟩⟩,⟨⟨Z291,Z3831,Z7583,Z291⟩,⟨Z1291,(R (R Z5333 u86 86) u106 106),Z1291,Z1291⟩,⟨Z2152,(R (R (R Z5849 u62 62) u106 106) u126 126),Z2152,Z2152⟩,⟨(R Z2991 u62 62),(R Z6847 u68 68),(R Z2991 u62 62),(R Z2991 u62 62)⟩⟩,⟨⟨Z512,Z4324,Z7697,Z512⟩,⟨Z1506,(R (R Z5442 u62 62) u126 126),Z1506,Z1506⟩,⟨Z2330,Z6120,Z2330,Z2330⟩,⟨(R u127 Z3251 127),(R Z6973 u92 92),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z712,(R Z4789 u86 86),(R Z7794 u116 116),Z712⟩,⟨Z1799,Z5599,Z1799,Z1799⟩,⟨(R u113 Z2528 113),(R (R Z6508 u40 40) u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3458,(R Z7107 u92 92),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3710,(R (R (R Z7379 u40 40) u83 83) u104 104),(R u1 Z91 1)⟩,⟨(R Z1075 u81 81),Z5125,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z1977,(R (R Z5760 u62 62) u126 126),Z1977,Z1977⟩,⟨(R u63 Z2826 63),(R Z6744 u68 68),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z341 79),Z3868,(R Z7633 u92 92),(R u79 Z341 79)⟩,⟨(R u82 Z1332 82),(R Z5360 u86 86),(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨Z2219,(R Z5954 u68 68),Z2219,Z2219⟩,⟨(R u127 Z3049 127),(R Z6873 u68 68),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u12 Z579 12),Z4456,Z7726,(R u12 Z579 12)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5484,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2359,(R Z6272 u83 83),Z2359,Z2359⟩,⟨(R u63 Z3272 63),Z6993,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4823,(R (R Z7822 u40 40) u104 104),(R u15 Z731 15)⟩,⟨Z1826,(R Z5634 u106 106),Z1826,Z1826⟩,⟨(R u113 Z2573 113),Z6562,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3525,Z7132,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3746,(R (R (R Z7427 u40 40) u92 92) u104 104),(R u1 Z211 1)⟩,⟨(R u88 (R u84 Z1213 84) 88),Z5153,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2089,Z5786,Z2089,Z2089⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6792 u68 68),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z411 1),Z4032,(R Z7650 u92 92),(R u1 Z411 1)⟩,⟨Z1401,(R (R (R Z5381 u62 62) u86 86) u126 126),Z1401,Z1401⟩,⟨(R u12 Z2249 12),(R (R (R Z6004 u40 40) u68 68) u104 104),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3094,(R (R Z6894 u40 40) u104 104),Z3094,Z3094⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4620 u62 62) u126 126),(R (R Z7748 u40 40) u104 104),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5517,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2399 u106 106) u126 126),Z6336,(R (R Z2399 u106 106) u126 126),(R (R Z2399 u106 106) u126 126)⟩,⟨Z3324,(R (R Z7016 u40 40) u104 104),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4858 u62 62) u126 126),Z7839,(R u79 Z752 79)⟩,⟨Z1885,Z5660,Z1885,Z1885⟩,⟨Z2668,(R (R Z6634 u40 40) u104 104),Z2668,Z2668⟩,⟨Z3560,(R (R Z7156 u40 40) u104 104),Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z251,Z3794,(R (R Z7470 u40 40) u104 104),Z251⟩,⟨Z1262,(R (R Z5189 u62 62) u126 126),Z1262,Z1262⟩,⟨Z2135,(R (R Z5827 u62 62) u126 126),Z2135,Z2135⟩,⟨(R u113 Z2947 113),(R (R Z6827 u68 68) u92 92),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u12 Z460 12),(R Z4260 u86 86),(R Z7677 u92 92),(R u12 Z460 12)⟩,⟨Z1480,(R Z5406 u86 86),Z1480,Z1480⟩,⟨Z2285,Z6064,Z2285,Z2285⟩,⟨(R u127 Z3164 127),(R (R Z6929 u83 83) u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z692,(R (R Z4728 u62 62) u126 126),Z7764,Z692⟩,⟨Z1751,Z5547,Z1751,Z1751⟩,⟨Z2492,(R Z6456 u92 92),Z2492,Z2492⟩,⟨Z3394,(R Z7058 u83 83),Z3394,Z3394⟩⟩,⟨⟨(R u79 Z787 79),(R Z4887 u106 106),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1920,(R (R Z5707 u62 62) u126 126),Z1920,Z1920⟩,⟨(R u113 Z2733 113),Z6660,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3618,(R Z7296 u83 83),Z3618,Z3618⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3635,(R Z7306 u83 83),(R u1 Z9 1)⟩,⟨(R Z810 u76 76),(R (R Z4897 u62 62) u126 126),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1930,Z5715,Z1930,Z1930⟩,⟨(R u113 Z2745 113),Z6676,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z264,Z3810,Z7479,Z264⟩,⟨Z1271,(R Z5316 u86 86),Z1271,Z1271⟩,⟨Z2141,(R (R Z5837 u62 62) u126 126),Z2141,Z2141⟩,⟨(R u113 Z2958 113),(R Z6834 u68 68),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u12 Z472 12),(R Z4277 u86 86),(R Z7683 u92 92),(R u12 Z472 12)⟩,⟨Z1493,(R (R (R Z5414 u62 62) u86 86) u126 126),Z1493,Z1493⟩,⟨(R Z2293 u76 76),Z6078,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R u63 Z3233 63),(R (R Z6939 u40 40) u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z697,Z4757,Z7770,Z697⟩,⟨(R Z1763 u106 106),(R Z5568 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2504 u104 104),(R (R (R Z6468 u40 40) u92 92) u104 104),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3412,(R Z7067 u83 83),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3680,(R (R (R Z7355 u40 40) u83 83) u104 104),(R u1 Z37 1)⟩,⟨Z1039,Z5094,Z1039,Z1039⟩,⟨Z1960,Z5743,Z1960,Z1960⟩,⟨(R Z2802 u86 86),(R Z6727 u68 68),(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨(R Z299 u86 86),Z3847,Z7592,(R Z299 u86 86)⟩,⟨Z1300,(R Z5340 u86 86),Z1300,Z1300⟩,⟨Z2158,Z5858,Z2158,Z2158⟩,⟨(R (R Z3014 u106 106) u126 126),(R Z6855 u68 68),(R (R Z3014 u106 106) u126 126),(R (R Z3014 u106 106) u126 126)⟩⟩,⟨⟨(R u15 Z525 15),Z4376,(R (R Z7705 u40 40) u104 104),(R u15 Z525 15)⟩,⟨Z1517,(R Z5457 u106 106),Z1517,Z1517⟩,⟨Z2343,(R (R Z6142 u40 40) u104 104),Z2343,Z2343⟩,⟨(R u127 Z3256 127),(R (R Z6979 u92 92) u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z717,(R Z4797 u86 86),(R (R Z7799 u40 40) u104 104),Z717⟩,⟨Z1810,Z5606,Z1810,Z1810⟩,⟨(R u113 Z2535 113),Z6526,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3465,(R Z7117 u92 92),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3722,(R Z7387 u83 83),(R u65 Z129 65)⟩,⟨(R (R Z1097 u18 18) u24 24),Z5136,(R (R Z1097 u18 18) u24 24),(R (R Z1097 u18 18) u24 24)⟩,⟨Z2015,(R Z5770 u106 106),Z2015,Z2015⟩,⟨(R u127 Z2846 127),(R (R (R (R Z6772 u40 40) u68 68) u83 83) u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z353,Z3885,(R Z7638 u92 92),Z353⟩,⟨Z1357,(R Z5365 u86 86),Z1357,Z1357⟩,⟨Z2235,(R Z5972 u68 68),Z2235,Z2235⟩,⟨(R u127 Z3061 127),(R Z6880 u68 68),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u12 Z586 12),Z4504,Z7732,(R u12 Z586 12)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5504,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2370,(R Z6304 u92 92),Z2370,Z2370⟩,⟨(R u127 Z3297 127),(R Z6998 u116 116),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4835,(R (R (R Z7827 u40 40) u104 104) u116 116),(R u15 Z741 15)⟩,⟨Z1834,Z5640,Z1834,Z1834⟩,⟨Z2594,Z6584,Z2594,Z2594⟩,⟨Z3533,(R (R Z7138 u40 40) u104 104),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3760,Z7434,(R u65 Z226 65)⟩,⟨(R u88 (R u84 Z1226 84) 88),Z5161,(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2102,(R Z5797 u106 106),Z2102,Z2102⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z6812 u68 68),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4128 u86 86),(R Z7663 u92 92),(R u65 Z434 65)⟩,⟨(R u12 Z1413 12),(R Z5388 u86 86),(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨(R u12 Z2255 12),(R Z6028 u68 68),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R (R Z3119 u92 92) u116 116),Z6899,(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4660 u106 106),(R (R Z7753 u40 40) u104 104),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5532,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6406,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3351,(R (R Z7021 u40 40) u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u15 (R u12 Z759 12) 15),(R (R Z4867 u62 62) u126 126),(R Z7846 u116 116),(R u15 (R u12 Z759 12) 15)⟩,⟨Z1897,(R (R Z5671 u62 62) u126 126),Z1897,Z1897⟩,⟨(R Z2673 u20 20),(R (R Z6640 u40 40) u104 104),(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3579,Z7162,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3642,(R (R (R (R Z7336 u40 40) u83 83) u92 92) u104 104),(R u65 Z20 65)⟩,⟨(R u84 (R u82 Z904 82) 84),(R (R Z4902 u62 62) u126 126),(R u84 (R u82 Z904 82) 84),(R u84 (R u82 Z904 82) 84)⟩,⟨Z1934,(R Z5725 u106 106),Z1934,Z1934⟩,⟨Z2757,(R Z6702 u116 116),Z2757,Z2757⟩⟩,⟨⟨Z272,Z3816,Z7488,Z272⟩,⟨(R Z1282 u81 81),(R Z5325 u86 86),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨Z2145,(R (R (R Z5842 u62 62) u106 106) u126 126),Z2145,Z2145⟩,⟨Z2979,(R Z6839 u68 68),Z2979,Z2979⟩⟩,⟨⟨Z502,(R Z4291 u86 86),(R Z7687 u92 92),Z502⟩,⟨Z1497,Z5418,Z1497,Z1497⟩,⟨Z2314,(R Z6090 u116 116),Z2314,Z2314⟩,⟨(R u63 Z3238 63),Z6961,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z705,Z4764,(R (R (R Z7779 u40 40) u104 104) u116 116),Z705⟩,⟨Z1786,(R (R Z5583 u62 62) u126 126),Z1786,Z1786⟩,⟨(R u49 Z2511 49),(R (R Z6482 u92 92) u116 116),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3434,(R (R Z7075 u40 40) u104 104),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3686,(R (R (R Z7363 u40 40) u83 83) u104 104),(R u1 Z44 1)⟩,⟨Z1064,Z5104,Z1064,Z1064⟩,⟨Z1970,(R (R Z5749 u62 62) u126 126),Z1970,Z1970⟩,⟨Z2806,(R Z6733 u68 68),Z2806,Z2806⟩⟩,⟨⟨(R u15 Z308 15),Z3855,(R (R Z7612 u40 40) u104 104),(R u15 Z308 15)⟩,⟨(R u82 Z1319 82),(R Z5346 u86 86),(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨Z2197,Z5864,Z2197,Z2197⟩,⟨(R u63 Z3024 63),(R (R (R Z6864 u40 40) u68 68) u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4420 u62 62) u126 126),(R (R (R Z7715 u40 40) u104 104) u116 116),(R u79 Z555 79)⟩,⟨Z1538,(R (R Z5463 u62 62) u126 126),Z1538,Z1538⟩,⟨Z2348,Z6156,Z2348,Z2348⟩,⟨(R u127 Z3260 127),Z6983,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z721,(R (R Z4812 u62 62) u126 126),Z7813,Z721⟩,⟨Z1814,Z5613,Z1814,Z1814⟩,⟨(R u49 Z2542 49),(R (R Z6543 u40 40) u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3503,(R Z7125 u116 116),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3729,(R Z7397 u83 83),(R u12 Z159 12)⟩,⟨(R (R Z1102 u18 18) u24 24),(R Z5141 u106 106),(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨(R Z2027 u104 104),Z5775,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z2852 127),(R Z6780 u68 68),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3992,(R Z7642 u92 92),(R (R Z377 u24 24) u40 40)⟩,⟨(R (R Z1388 u83 83) u92 92),(R Z5371 u86 86),(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨Z2240,(R Z5986 u68 68),Z2240,Z2240⟩,⟨Z3071,(R Z6885 u83 83),Z3071,Z3071⟩⟩,⟨⟨Z618,(R Z4564 u106 106),Z7737,Z618⟩,⟨Z1629,(R (R Z5508 u62 62) u126 126),Z1629,Z1629⟩,⟨Z2378,Z6320,Z2378,Z2378⟩,⟨(R Z3316 u126 126),Z7003,(R Z3316 u126 126),(R Z3316 u126 126)⟩⟩,⟨⟨(R u79 Z745 79),Z4847,(R (R (R Z7831 u40 40) u104 104) u116 116),(R u79 Z745 79)⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R Z5649 u62 62) u126 126),(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨(R u49 Z2610 49),Z6612,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3540,(R (R Z7145 u40 40) u104 104),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3764,Z7443,(R u65 Z237 65)⟩,⟨Z1235,(R Z5174 u106 106),Z1235,Z1235⟩,⟨Z2121,(R (R Z5813 u62 62) u126 126),Z2121,Z2121⟩,⟨(R u49 Z2927 49),(R Z6817 u68 68),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z446 65),Z4152,(R (R (R Z7669 u40 40) u92 92) u104 104),(R u65 Z446 65)⟩,⟨Z1455,(R (R (R Z5396 u62 62) u86 86) u126 126),Z1455,Z1455⟩,⟨(R u12 Z2260 12),Z6050,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R (R Z3123 u92 92) u116 116),(R (R Z6920 u83 83) u92 92),(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨Z669,Z4684,Z7757,Z669⟩,⟨Z1723,Z5538,Z1723,Z1723⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6428,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3359,(R Z7028 u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u15 (R u12 Z763 12) 15),(R Z4876 u106 106),(R Z7850 u116 116),(R u15 (R u12 Z763 12) 15)⟩,⟨Z1905,(R (R (R Z5692 u62 62) u106 106) u126 126),Z1905,Z1905⟩,⟨(R u49 Z2707 49),(R (R Z6647 u40 40) u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3595,Z7166,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3651,(R Z7343 u83 83),(R u65 Z25 65)⟩,⟨Z935,(R Z5077 u86 86),Z935,Z935⟩,⟨Z1944,(R Z5732 u106 106),Z1944,Z1944⟩,⟨Z2776,(R (R Z6715 u68 68) u83 83),Z2776,Z2776⟩⟩,⟨⟨Z284,Z3828,Z7578,Z284⟩,⟨(R Z1287 u81 81),(R Z5330 u86 86),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2149,(R (R (R Z5846 u62 62) u106 106) u126 126),Z2149,Z2149⟩,⟨(R Z2988 u62 62),(R Z6844 u68 68),(R Z2988 u62 62),(R Z2988 u62 62)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R (R Z4312 u62 62) u86 86) u126 126),(R Z7694 u116 116),(R (R Z509 u76 76) u106 106)⟩,⟨Z1502,(R Z5436 u106 106),Z1502,Z1502⟩,⟨Z2327,Z6100,Z2327,Z2327⟩,⟨(R u127 Z3248 127),Z6969,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z709,(R Z4785 u86 86),Z7785,Z709⟩,⟨Z1796,Z5596,Z1796,Z1796⟩,⟨(R u113 Z2525 113),(R Z6492 u92 92),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3452,(R (R Z7100 u40 40) u104 104),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3703,(R Z7371 u83 83),(R u82 (R u65 Z69 65) 82)⟩,⟨(R (R Z1071 u81 81) u86 86),(R (R Z5114 u62 62) u126 126),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨(R Z1974 u104 104),Z5756,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u63 Z2815 63),(R Z6739 u68 68),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z331 79),Z3863,(R (R Z7617 u40 40) u104 104),(R u79 Z331 79)⟩,⟨(R u82 Z1323 82),(R Z5352 u86 86),(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨Z2214,(R (R Z5870 u62 62) u126 126),Z2214,Z2214⟩,⟨(R u63 Z3037 63),(R (R (R Z6868 u40 40) u68 68) u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u12 Z567 12),(R Z4444 u106 106),Z7722,(R u12 Z567 12)⟩,⟨(R (R Z1552 u86 86) u126 126),(R (R Z5472 u62 62) u126 126),(R (R Z1552 u86 86) u126 126),(R (R Z1552 u86 86) u126 126)⟩,⟨Z2353,(R Z6256 u83 83),Z2353,Z2353⟩,⟨(R u63 Z3269 63),Z6990,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4817,(R (R Z7819 u40 40) u104 104),(R u15 Z727 15)⟩,⟨Z1820,Z5623,Z1820,Z1820⟩,⟨(R u49 Z2547 49),Z6552,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3519,Z7129,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3739,(R Z7420 u116 116),(R u1 Z200 1)⟩,⟨(R u88 Z1158 88),(R (R Z5147 u62 62) u126 126),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2084,Z5783,Z2084,Z2084⟩,⟨Z2870,(R Z6788 u68 68),Z2870,Z2870⟩⟩,⟨⟨(R u88 Z393 88),Z4020,(R Z7647 u92 92),(R u88 Z393 88)⟩,⟨(R u12 Z1397 12),(R Z5376 u86 86),(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨Z2245,(R Z6000 u68 68),Z2245,Z2245⟩,⟨Z3086,Z6891,Z3086,Z3086⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4585 u62 62) u126 126),Z7744,(R u15 Z622 15)⟩,⟨(R u88 Z1647 88),(R Z5514 u106 106),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R Z2396 u106 106),Z6326,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3320,Z7012,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z749 79),Z4855,Z7836,(R u79 Z749 79)⟩,⟨Z1871,Z5653,Z1871,Z1871⟩,⟨Z2652,(R (R Z6630 u40 40) u104 104),Z2652,Z2652⟩,⟨Z3555,(R (R Z7153 u40 40) u104 104),Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z247,Z3773,(R (R Z7461 u40 40) u104 104),Z247⟩,⟨Z1257,Z5179,Z1257,Z1257⟩,⟨(R Z2131 u106 106),(R Z5819 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u113 Z2940 113),(R (R Z6823 u68 68) u92 92),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z452 65),Z4176,(R Z7673 u92 92),(R u65 Z452 65)⟩,⟨Z1471,(R (R Z5401 u86 86) u106 106),Z1471,Z1471⟩,⟨Z2273,Z6058,Z2273,Z2273⟩,⟨(R u63 Z3140 63),(R (R (R Z6925 u40 40) u83 83) u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z689,Z4716,Z7761,Z689⟩,⟨Z1736,Z5542,Z1736,Z1736⟩,⟨Z2477,Z6448,Z2477,Z2477⟩,⟨Z3380,(R Z7034 u116 116),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z767 15),(R Z4883 u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1913,(R (R Z5704 u62 62) u126 126),Z1913,Z1913⟩,⟨(R u113 Z2727 113),(R (R Z6651 u40 40) u104 104),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3615,(R Z7170 u116 116),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3666,(R Z7348 u83 83),(R u65 Z32 65)⟩,⟨Z1023,(R Z5085 u86 86),Z1023,Z1023⟩,⟨Z1956,(R (R (R Z5737 u62 62) u106 106) u126 126),Z1956,Z1956⟩,⟨Z2782,(R Z6722 u68 68),Z2782,Z2782⟩⟩,⟨⟨(R Z294 u86 86),Z3832,Z7584,(R Z294 u86 86)⟩,⟨Z1292,(R Z5335 u86 86),Z1292,Z1292⟩,⟨Z2153,(R Z5850 u106 106),Z2153,Z2153⟩,⟨Z2995,(R (R (R Z6849 u40 40) u68 68) u104 104),Z2995,Z2995⟩⟩,⟨⟨(R u15 (R u12 Z513 12) 15),Z4332,(R (R Z7698 u40 40) u104 104),(R u15 (R u12 Z513 12) 15)⟩,⟨Z1508,Z5452,Z1508,Z1508⟩,⟨Z2338,(R Z6122 u92 92),Z2338,Z2338⟩,⟨(R u127 Z3252 127),(R Z6974 u92 92),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z713,(R Z4790 u86 86),(R Z7795 u116 116),Z713⟩,⟨Z1800,Z5600,Z1800,Z1800⟩,⟨(R u113 Z2530 113),Z6510,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3460,(R Z7108 u92 92),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3716,(R (R (R (R Z7380 u40 40) u83 83) u104 104) u116 116),(R u1 Z92 1)⟩,⟨Z1084,(R (R Z5126 u62 62) u126 126),Z1084,Z1084⟩,⟨Z1989,(R Z5761 u106 106),Z1989,Z1989⟩,⟨(R u127 Z2834 127),(R (R Z6745 u68 68) u116 116),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z343 79),Z3875,(R Z7634 u92 92),(R u79 Z343 79)⟩,⟨(R u82 Z1334 82),(R Z5361 u86 86),(R u82 Z1334 82),(R u82 Z1334 82)⟩,⟨Z2223,(R Z5956 u68 68),Z2223,Z2223⟩,⟨(R u127 Z3050 127),(R (R Z6875 u68 68) u116 116),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u12 Z580 12),(R (R Z4468 u62 62) u126 126),(R Z7727 u116 116),(R u12 Z580 12)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5486,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2361,(R Z6280 u83 83),Z2361,Z2361⟩,⟨(R u63 Z3273 63),(R (R Z6994 u40 40) u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4825 u62 62) u126 126),(R (R Z7823 u40 40) u104 104),(R u15 Z732 15)⟩,⟨Z1827,(R Z5635 u106 106),Z1827,Z1827⟩,⟨(R u113 (R u82 Z2574 82) 113),Z6564,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨Z3527,Z7133,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3747,(R Z7429 u92 92),(R u1 Z212 1)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z5155,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2090,(R (R Z5787 u62 62) u126 126),Z2090,Z2090⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z6806 u68 68) u92 92),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z414 1),Z4040,(R Z7651 u92 92),(R u1 Z414 1)⟩,⟨(R u12 Z1404 12),(R (R Z5383 u86 86) u106 106),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨Z2250,(R (R Z6018 u68 68) u116 116),Z2250,Z2250⟩,⟨Z3096,Z6895,Z3096,Z3096⟩⟩,⟨⟨(R u79 Z646 79),Z4628,(R (R Z7749 u40 40) u104 104),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5518,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2400 u106 106) u126 126),(R Z6338 u116 116),(R (R Z2400 u106 106) u126 126),(R (R Z2400 u106 106) u126 126)⟩,⟨Z3325,(R (R Z7017 u40 40) u104 104),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z753 79),Z4859,(R Z7840 u116 116),(R u79 Z753 79)⟩,⟨Z1892,Z5661,Z1892,Z1892⟩,⟨(R Z2669 u20 20),(R (R Z6635 u40 40) u104 104),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3561,(R (R Z7157 u40 40) u104 104),Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z255,Z3795,(R (R (R Z7471 u40 40) u104 104) u116 116),Z255⟩,⟨Z1264,Z5190,Z1264,Z1264⟩,⟨Z2137,Z5829,Z2137,Z2137⟩,⟨(R u113 Z2952 113),(R (R Z6828 u68 68) u92 92),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u12 Z462 12),(R Z4264 u86 86),(R (R Z7679 u92 92) u116 116),(R u12 Z462 12)⟩,⟨Z1481,(R (R (R Z5407 u62 62) u86 86) u126 126),Z1481,Z1481⟩,⟨(R Z2289 u106 106),Z6068,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u127 Z3165 127),(R Z6930 u83 83),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z693,(R (R Z4732 u62 62) u126 126),Z7765,Z693⟩,⟨(R Z1759 u106 106),(R (R Z5550 u62 62) u126 126),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2493,(R Z6464 u92 92),Z2493,Z2493⟩,⟨Z3395,(R (R (R Z7061 u40 40) u83 83) u104 104),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z788 79),(R (R (R Z4888 u62 62) u106 106) u126 126),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1922,Z5708,Z1922,Z1922⟩,⟨(R u113 Z2738 113),(R Z6662 u116 116),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3619,(R Z7297 u83 83),Z3619,Z3619⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34722 ok34722)
