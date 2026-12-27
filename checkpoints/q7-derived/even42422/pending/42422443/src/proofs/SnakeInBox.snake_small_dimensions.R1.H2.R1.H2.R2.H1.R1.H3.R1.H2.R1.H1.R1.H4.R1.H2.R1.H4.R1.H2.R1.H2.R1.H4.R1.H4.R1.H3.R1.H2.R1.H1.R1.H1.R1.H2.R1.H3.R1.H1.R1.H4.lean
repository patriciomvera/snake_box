import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s24746 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473791) (lf 57349) (lf 57349)) (node (lf 2214830105) (lf 13825065004) (lf 2214830105) (lf 2214830105)) (node (lf 15503843527) (lf 6789032397843495747592) (lf 15503843527) (lf 15503843527)) (node (lf 62129722695761) (lf 936849882931986480) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 756683911430455428) (lf 7084369458605781860368) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 128655344099466) (lf 15033172020) (lf 128655344099466) (lf 128655344099466)) (node (lf 102158438020455122562727954) (lf 6936642381429482881036) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 14020088513050138345532) (lf 9003002001051137835064) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 79724190736521) (lf 1008911876090232856) (lf 79724190736521) (lf 79724190736521)) (node (lf 64325524299827) (lf 8265096221399022469198) (lf 64325524299827) (lf 64325524299827)) (node (lf 1549304248956272724) (lf 846758097833033748) (lf 1549304248956272724) (lf 1549304248956272724)) (lf 3440927)) (node (node (lf 3825410069) (lf 136349911810076) (lf 3825410069) (lf 3825410069)) (node (lf 35738222026797) (lf 882798990016897066) (lf 35738222026797) (lf 35738222026797)) (node (lf 1876069) (lf 828753597881057318) (lf 1876069) (lf 1876069)) (lf 3162451))) (node (node (node (lf 873778601320824964) (lf 79168327057424) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 352291) (lf 1117015860944044076) (lf 352291) (lf 352291)) (node (lf 1663051) (lf 6789149491433807593480) (lf 1663051) (lf 1663051)) (node (lf 16443662515) (lf 945863679390810160) (lf 16443662515) (lf 16443662515))) (node (node (lf 13624369291) (lf 138548129792016) (lf 13624369291) (lf 13624369291)) (node (lf 91277957943850287122169870) (lf 9150539923744552026166) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 64327672045651) (lf 765688909446594572) (lf 64327672045651) (lf 64327672045651)) (node (lf 974943) (lf 8707800059272789360708) (lf 974943) (lf 974943))) (node (node (lf 3422773267) (lf 1080977167783411736) (lf 3422773267) (lf 3422773267)) (node (lf 100617327796375) (lf 9150666041026793046100) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725718605909) (lf 8707691946493453205524) (lf 68725718605909) (lf 68725718605909)) (lf 3506479)) (node (node (lf 1286173) (lf 864783491727261736) (lf 1286173) (lf 1286173)) (node (lf 68723570810925) (lf 134148203995184) (lf 68723570810925) (lf 68723570810925)) (node (lf 7047274567) (lf 8707809049979369701414) (lf 7047274567) (lf 7047274567)) (lf 3318163))) (node (node (node (lf 13221666949) (lf 7822122127965194256400) (lf 13221666949) (lf 13221666949)) (node (lf 96218610196615) (lf 123156980039726) (lf 96218610196615) (lf 96218610196615)) (node (lf 100949364644899552838074382) (lf 846751500763267080) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139104933028053) (lf 120953259130928) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 702640716170477700) (lf 1080956277062172696) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 62126769446959) (lf 7896134310629814681664) (lf 62126769446959) (lf 62126769446959)) (node (lf 134705007206611) (lf 8117396131735627300876) (lf 134705007206611) (lf 134705007206611)) (node (lf 3195139) (lf 1099008059235991656) (lf 3195139) (lf 3195139))) (node (node (lf 46731190542357) (lf 7084306414808068325404) (lf 46731190542357) (lf 46731190542357)) (node (lf 35737953542169) (lf 990866691188293640) (lf 35737953542169) (lf 35737953542169)) (node (lf 123709890928797) (lf 9002920916466635718676) (lf 123709890928797) (lf 123709890928797)) (lf 3408193)) (node (node (lf 121506572230797) (lf 8855446054063609479208) (lf 121506572230797) (lf 121506572230797)) (node (lf 35738222010417) (lf 107759119622212) (lf 35738222010417) (lf 35738222010417)) (node (lf 7449976939) (lf 9002812842170206535722) (lf 7449976939) (lf 7449976939)) (lf 3178861))) (node (node (node (lf 13355901063) (lf 954842291477250064) (lf 13355901063) (lf 13355901063)) (node (lf 12416524455) (lf 864791188308672564) (lf 12416524455) (lf 12416524455)) (node (lf 1513271052884099088) (lf 8117414143935113560072) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16712114361) (lf 9003074055346641010738) (lf 16712114361) (lf 16712114361))) (node (node (lf 11745222791) (lf 1080959575597105176) (lf 11745222791) (lf 11745222791)) (node (lf 1466419) (lf 138552693194836) (lf 1466419) (lf 1466419)) (node (lf 5839151175) (lf 9002947933666353479692) (lf 5839151175) (lf 5839151175)) (lf 3375377)) (node (node (lf 1677910035) (lf 1080949679992504348) (lf 1677910035) (lf 1677910035)) (node (lf 136352328261800) (lf 1062926485121916940) (lf 136352328261800) (lf 136352328261800)) (node (lf 843877) (lf 8707628905994274553894) (lf 843877) (lf 843877)) (lf 3293511)) (node (node (lf 8117414155484147122316) (lf 131948911951916) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1728707) (lf 114356189388880) (lf 1728707) (lf 1728707)) (node (lf 13429788193594314407980) (lf 936842187961401386) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3252619)))) (node (node (node (node (lf 548869) (lf 548888) (lf 548869) (lf 548869)) (node (lf 2214797329) (lf 15033172012) (lf 2214797329) (lf 2214797329)) (node (lf 127008023109831) (lf 9002641686692668473352) (lf 127008023109831) (lf 127008023109831)) (node (lf 13577312605488510992464) (lf 1062950674377408560) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 2885787659) (lf 7822284257551779889168) (lf 2885787659) (lf 2885787659)) (node (lf 33538124898317) (lf 1008922871206674484) (lf 33538124898317) (lf 33538124898317)) (node (lf 118211795902611) (lf 6272640659568023879692) (lf 118211795902611) (lf 118211795902611)) (node (lf 16980549821) (lf 8117450201319434911804) (lf 16980549821) (lf 16980549821))) (node (node (lf 114908697043081) (lf 13825064984) (lf 114908697043081) (lf 114908697043081)) (node (lf 64325255864341) (lf 8855401038958056620110) (lf 64325255864341) (lf 64325255864341)) (node (lf 104576584825608357357961242) (lf 945837291111579668) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3162407)) (node (node (lf 6107144219) (lf 9150539909450900865052) (lf 6107144219) (lf 6107144219)) (node (lf 33539064504349) (lf 936842187357421610) (lf 33539064504349) (lf 33539064504349)) (node (lf 7852630117) (lf 8117414160427787976742) (lf 7852630117) (lf 7852630117)) (lf 3178841))) (node (node (node (lf 4630585349) (lf 9663873040) (lf 4630585349) (lf 4630585349)) (node (lf 1867944) (lf 864786790262145070) (lf 1867944) (lf 1867944)) (node (lf 12175328519691862294538) (lf 7748380183268449107976) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 66528306159669) (lf 1098986069003108400) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 15944059559947) (lf 8265105194513416765456) (lf 15944059559947) (lf 15944059559947)) (node (lf 11745444006) (lf 8855301948771138011194) (lf 11745444006) (lf 11745444006)) (node (lf 64327135158293) (lf 846753699786522636) (lf 64327135158293) (lf 64327135158293)) (node (lf 2072817) (lf 8707854102468317904964) (lf 2072817) (lf 2072817))) (node (node (lf 12013707411) (lf 1080980466318344216) (lf 12013707411) (lf 12013707411)) (node (lf 101167352037526) (lf 9150593984532266614870) (lf 101167352037526) (lf 101167352037526)) (node (lf 68725987057693) (lf 7674692292762348781588) (lf 68725987057693) (lf 68725987057693)) (lf 3162419)) (node (node (lf 51129237020685) (lf 7896071247040891846696) (lf 51129237020685) (lf 51129237020685)) (node (lf 139101174472891) (lf 936849883938816056) (lf 139101174472891) (lf 139101174472891)) (node (lf 6912794663) (lf 9003001991155533185062) (lf 6912794663) (lf 6912794663)) (lf 3473761))) (node (node (node (lf 1543577607) (lf 756683905725431824) (lf 1543577607) (lf 1543577607)) (node (lf 1035923583082487942) (lf 8265069182209072152622) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 113813078204559) (lf 945830694041813000) (lf 113813078204559) (lf 113813078204559)) (node (lf 1135041812513980628) (lf 134148204068912) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 85771571798148) (lf 102258474057752) (lf 85771571798148) (lf 85771571798148)) (node (lf 62125695672361) (lf 116562057658446) (lf 62125695672361) (lf 62125695672361)) (node (lf 134704470319253) (lf 7231970430594467725324) (lf 134704470319253) (lf 134704470319253)) (lf 3293443)) (node (node (lf 83418980840616371656237074) (lf 837755296490553372) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 66524279119897) (lf 666609717040283660) (lf 66524279119897) (lf 66524279119897)) (node (lf 1135030266232520860) (lf 8117513229723985657876) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3522881)) (node (node (lf 121506840682645) (lf 864786790262095916) (lf 121506840682645) (lf 121506840682645)) (node (lf 11806208975238779502624) (lf 945864779774967878) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 7181262891) (lf 828755796904312874) (lf 7181262891) (lf 7181262891)) (lf 3285391))) (node (node (node (lf 22541666164743) (lf 783705503489703952) (lf 22541666164743) (lf 22541666164743)) (node (lf 101166412513416) (lf 12482723892) (lf 101166412513416) (lf 101166412513416)) (node (lf 16174948559) (lf 882780300735184904) (lf 16174948559) (lf 16174948559)) (node (lf 8389615707) (lf 8707709980683172020280) (lf 8389615707) (lf 8389615707))) (node (node (lf 1187857) (lf 426008) (lf 1187857) (lf 1187857)) (node (lf 92487031301390908245950482) (lf 136353804124246) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14430126230) (lf 747678905225494548) (lf 14430126230) (lf 14430126230)) (lf 3490065)) (node (node (lf 12282159251) (lf 105563585773596) (lf 12282159251) (lf 12282159251)) (node (lf 94905178124558541550665754) (lf 801722103908155412) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 942183) (lf 882796790993518630) (lf 942183) (lf 942183)) (lf 3260747)) (node (node (lf 221207) (lf 1116992771199516716) (lf 221207) (lf 221207)) (node (lf 1459221259480481796) (lf 1062964968028889170) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1135039063399416036) (lf 828760191729549360) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3539321)))) (node (node (node (node (lf 77978150488493595035746308) (lf 14227767331) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6509830161) (lf 1008919572671741996) (lf 6509830161) (lf 6509830161)) (node (lf 14027382921) (lf 6936642379230459625480) (lf 14027382921) (lf 14027382921)) (node (lf 13577312604388730732592) (lf 936852081955274800) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 5033517067) (lf 9150449830861283524624) (lf 5033517067) (lf 5033517067)) (node (lf 59927477755949) (lf 105565330604086) (lf 59927477755949) (lf 59927477755949)) (node (lf 8929206032956583854226) (lf 7674593209172499939340) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 139104664527069) (lf 8707800054874742849596) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 936828446616682632) (lf 15033171992) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 11363716799950966136852) (lf 9150566958536455831630) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 120960977617098) (lf 1098959680723877908) (lf 120960977617098) (lf 120960977617098)) (lf 3244331)) (node (node (lf 10537361547) (lf 92362466754600) (lf 10537361547) (lf 10537361547)) (node (lf 68723570860061) (lf 111057050353712) (lf 68723570860061) (lf 68723570860061)) (node (lf 15906676933) (lf 7674728331454972461094) (lf 15906676933) (lf 15906676933)) (lf 3342681))) (node (node (node (lf 9463472261) (lf 1080943082922508304) (lf 9463472261) (lf 9463472261)) (node (lf 30239724216359) (lf 7084387489496965791790) (lf 30239724216359) (lf 30239724216359)) (node (lf 1053962173398212802) (lf 9002758780282980319240) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 66528305913909) (lf 1062960569982206000) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 9887580933094851559428) (lf 9298239956233342550032) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 26941189365801) (lf 113262583201856) (lf 26941189365801) (lf 26941189365801)) (node (lf 7852433477) (lf 990868890009862156) (lf 7852433477) (lf 7852433477)) (node (lf 2040033) (lf 9003074065242245660740) (lf 2040033) (lf 2040033))) (node (node (lf 12013756563) (lf 1080981565829988376) (lf 12013756563) (lf 12013756563)) (node (lf 31339772813353) (lf 630578720997998600) (lf 31339772813353) (lf 31339772813353)) (node (lf 105181121531399715726983196) (lf 9002857866071852417044) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (lf 3359031)) (node (node (lf 85837127537679366701088780) (lf 9298023796645367906344) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1135012671898730652) (lf 909830485197799484) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 66528037642341) (lf 828755793683021866) (lf 66528037642341) (lf 66528037642341)) (lf 3162467))) (node (node (node (lf 79187223900077411688054791) (lf 8264898028930557345808) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 26940786663433) (lf 8265096203806836424750) (lf 26940786663433) (lf 26940786663433)) (node (lf 113813011087502) (lf 1098953083654111240) (lf 113813011087502) (lf 113813011087502)) (node (lf 8121147447) (lf 828760194950823986) (lf 8121147447) (lf 8121147447))) (node (node (lf 3154239499) (lf 123151745122328) (lf 3154239499) (lf 3154239499)) (node (lf 35737416572945) (lf 131955220676686) (lf 35737416572945) (lf 35737416572945)) (node (lf 134704470204565) (lf 9002857861673805905932) (lf 134704470204565) (lf 134704470204565)) (lf 3293449)) (node (node (lf 117108525670547) (lf 1080949679992438812) (lf 117108525670547) (lf 117108525670547)) (node (lf 66524279021593) (lf 846753702135431180) (lf 66524279021593) (lf 66524279021593)) (node (lf 778327) (lf 9003001981259928535060) (lf 778327) (lf 778327)) (lf 3227973)) (node (node (lf 103914386137229) (lf 1080959575597105196) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115490054304) (lf 1098987168514957382) (lf 106115490054304) (lf 106115490054304)) (node (lf 129758144315562) (lf 7674692304856976687146) (lf 129758144315562) (lf 129758144315562)) (lf 3457393))) (node (node (node (lf 9740061028098481635332) (lf 8855220860888101011472) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 90068884532266470469812234) (lf 954868679756480564) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 16175079633) (lf 9002956938666584981512) (lf 16175079633) (lf 16175079633)) (node (lf 68727732019293) (lf 8707746009480191049784) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 44531361882121) (lf 864791188308672536) (lf 44531361882121) (lf 44531361882121)) (node (lf 102266796662930) (lf 136354072559706) (lf 102266796662930) (lf 102266796662930)) (node (lf 5839167513) (lf 9002758786880050085908) (lf 5839167513) (lf 5839167513)) (lf 3326229)) (node (node (lf 14429905047) (lf 9150449837458353291292) (lf 14429905047) (lf 14429905047)) (node (lf 103916399583387) (lf 936830092729516052) (lf 103916399583387) (lf 103916399583387)) (node (lf 1925349) (lf 990883183661023270) (lf 1925349) (lf 1925349)) (lf 3490127)) (node (node (lf 86441664369572614215221262) (lf 1008908577555300396) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 14295801989) (lf 1098999263142862940) (lf 14295801989) (lf 14295801989)) (node (lf 138554573168868) (lf 990889780730806320) (lf 138554573168868) (lf 138554573168868)) (lf 3391869)))) (node (node (node (node (lf 1597573) (lf 702640708586242064) (lf 1597573) (lf 1597573)) (node (lf 15100813469) (lf 1135023662652096556) (lf 15100813469) (lf 15100813469)) (node (lf 114362498449544) (lf 9002677715489687502856) (lf 114362498449544) (lf 114362498449544)) (node (lf 7852679251) (lf 1062952873400696880) (lf 7852679251) (lf 7852679251))) (node (node (lf 13624254603) (lf 119856431841296) (lf 13624254603) (lf 13624254603)) (node (lf 90673421238059478307651596) (lf 116560447045686) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5704933445) (lf 765688905688498188) (lf 5704933445) (lf 5704933445)) (node (lf 1139544861982818492) (lf 1062952873401057340) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 1204243) (lf 954876376337989656) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123407757334) (lf 9150548947436481200212) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1810525) (lf 7231952420594004721684) (lf 1810525) (lf 1810525)) (lf 3457325)) (node (node (lf 14698111123) (lf 1080956277062205480) (lf 14698111123) (lf 14698111123)) (node (lf 35738221912093) (lf 6979838000) (lf 35738221912093) (lf 35738221912093)) (node (lf 1876165) (lf 909818391173873702) (lf 1876165) (lf 1876165)) (lf 3539291))) (node (node (node (lf 10000375941) (lf 6420169578360718196752) (lf 10000375941) (lf 10000375941)) (node (lf 88859811084653856798556166) (lf 9150449847353957941294) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1695823) (lf 765686710423339016) (lf 1695823) (lf 1695823)) (node (lf 112434528969722038816768052) (lf 1098992666072973360) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 9887652997286160605188) (lf 1080949679992307736) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 35737416622121) (lf 123158187999296) (lf 35737416622121) (lf 35737416622121)) (node (lf 51132995510293) (lf 6936777489418304241676) (lf 51132995510293) (lf 51132995510293)) (node (lf 1843393) (lf 9003074071839315427408) (lf 1843393) (lf 1843393))) (node (node (lf 1220629) (lf 1117015860944044056) (lf 1220629) (lf 1220629)) (node (lf 35737953558553) (lf 882780300131205128) (lf 35737953558553) (lf 35737953558553)) (node (lf 139103053766869) (lf 8707745989688981749780) (lf 139103053766869) (lf 139103053766869)) (lf 3440955)) (node (node (lf 86322065875085) (lf 123156577386536) (lf 86322065875085) (lf 86322065875085)) (node (lf 516155) (lf 909834883244310596) (lf 516155) (lf 516155)) (node (lf 13282196222757368004648) (lf 93465468076074) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3211625))) (node (node (node (lf 13355786375) (lf 783705503087034384) (lf 13355786375) (lf 13355786375)) (node (lf 57727112241161) (lf 8855446057362144362542) (lf 57727112241161) (lf 57727112241161)) (node (lf 62127843434513) (lf 7231952413996934955016) (lf 62127843434513) (lf 62127843434513)) (node (lf 66528306077753) (lf 9002920932959310135346) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 11745239183) (lf 864786790262095896) (lf 11745239183) (lf 11745239183)) (node (lf 91882494649641645491191848) (lf 119860995244116) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 1098995421161226388) (lf 8707745985290935238668) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3244301)) (node (node (lf 116558702747794) (lf 864776894657495068) (lf 116558702747794) (lf 116558702747794)) (node (lf 136902151184553) (lf 936825694683004940) (lf 136902151184553) (lf 136902151184553)) (node (lf 12986944728738600452128) (lf 765703199339659302) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3162439)) (node (node (lf 6936696433977169445004) (lf 105557411659820) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 680003) (lf 1062960569982378058) (lf 680003) (lf 680003)) (node (lf 68727060930661) (lf 7453367404769078444074) (lf 68727060930661) (lf 68727060930661)) (lf 3178869))) (node (node (node (lf 9731907719) (lf 864770297587728400) (lf 9731907719) (lf 9731907719)) (node (lf 129204361715851) (lf 13825065012) (lf 129204361715851) (lf 129204361715851)) (node (lf 1728595) (lf 9003074032256896827400) (lf 1728595) (lf 1728595)) (node (lf 68726792364093) (lf 8707800052675719594040) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 82209907429028706310520840) (lf 1116992771199516696) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 33538930286643) (lf 138553498501216) (lf 33538930286643) (lf 33538930286643)) (node (lf 8120967253) (lf 8707628896098669903892) (lf 8120967253) (lf 8120967253)) (lf 3391773)) (node (node (lf 1677910025) (lf 117658213859356) (lf 1677910025) (lf 1677910025)) (node (lf 103366643761306) (lf 1062930883168428052) (lf 103366643761306) (lf 103366643761306)) (node (lf 1990887) (lf 801732000116785190) (lf 1990887) (lf 1990887)) (lf 3244369)) (node (node (lf 1269911) (lf 1008911876090232876) (lf 1269911) (lf 1269911)) (node (lf 12027664488512300269574) (lf 5460866824533992112136) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7584210991) (lf 846777889042399280) (lf 7584210991) (lf 7584210991)) (lf 3359103))))) (node (node (node (node (node (lf 90117) (lf 3506559) (lf 90117) (lf 90117)) (node (lf 2214830097) (lf 14227767340) (lf 2214830097) (lf 2214830097)) (node (lf 13893165191) (lf 6936606350433440595976) (lf 13893165191) (lf 13893165191)) (node (lf 62129722695729) (lf 945857082320945200) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1138699) (lf 100065222246416) (lf 1138699) (lf 1138699)) (node (lf 33538393350187) (lf 16107044916) (lf 33538393350187) (lf 33538393350187)) (node (lf 102158438020456222074355730) (lf 7674512144379207122956) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 14020088509751603462204) (lf 1062950674377801784) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 114908697059469) (lf 1080969471201902616) (lf 114908697059469) (lf 114908697059469)) (node (lf 64324987412501) (lf 9298113889528636407886) (lf 64324987412501) (lf 64324987412501)) (node (lf 1549291054145634328) (lf 882786895388868628) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 3473695)) (node (node (lf 3825410057) (lf 138548935098396) (lf 3825410057) (lf 3825410057)) (node (lf 35738222026781) (lf 882798991828877354) (lf 35738222026781) (lf 35738222026781)) (node (lf 7315726437) (lf 8707691956389057855526) (lf 7315726437) (lf 7315726437)) (lf 3195219))) (node (node (node (lf 1089541) (lf 819734300642705424) (lf 1089541) (lf 1089541)) (node (lf 417827) (lf 1135030259721961516) (lf 417827) (lf 417827)) (node (lf 12175328519692063694914) (lf 6936723444023752441864) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16309182643) (lf 990899676335603760) (lf 16309182643) (lf 16309182643))) (node (node (lf 13624500363) (lf 8855391997673941401616) (lf 13624500363) (lf 13624500363)) (node (lf 91277957943850287122137102) (lf 9150666024534118629430) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 51132995624981) (lf 8707628891700623392780) (lf 51132995624981) (lf 51132995624981)) (node (lf 909407) (lf 8117513256112264724548) (lf 909407) (lf 909407))) (node (node (lf 5570453523) (lf 963886874261880856) (lf 5570453523) (lf 5570453523)) (node (lf 828762948696850582) (lf 9298239993616737894484) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 68725718605853) (lf 9002839851673342902292) (lf 68725718605853) (lf 68725718605853)) (lf 3522863)) (node (node (lf 15944730714125) (lf 1080956277062271016) (lf 15944730714125) (lf 15944730714125)) (node (lf 68723570810909) (lf 891810589130145842) (lf 68723570810909) (lf 68723570810909)) (node (lf 7047274535) (lf 9002956955159259398182) (lf 7047274535) (lf 7047274535)) (lf 3375457))) (node (node (node (lf 1613957) (lf 8855139796094808195088) (lf 1613957) (lf 1613957)) (node (lf 127005338443943) (lf 131953073193006) (lf 127005338443943) (lf 127005338443943)) (node (lf 114912858300615) (lf 882780298319101960) (lf 114912858300615) (lf 114912858300615)) (node (lf 139104664461525) (lf 1062970465587003440) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 79174300680324) (lf 95660598984728) (lf 79174300680324) (lf 79174300680324)) (node (lf 62125695688721) (lf 8855392024062220468288) (lf 62125695688721) (lf 62125695688721)) (node (lf 121510330785941) (lf 828739304229896204) (lf 121510330785941) (lf 121510330785941)) (lf 3219847)) (node (node (lf 46732801155093) (lf 8855193845887406506012) (lf 46732801155093) (lf 46732801155093)) (node (lf 66524816023605) (lf 74773770788872) (lf 66524816023605) (lf 66524816023605)) (node (lf 139103053717661) (lf 936830093333495828) (lf 139103053717661) (lf 139103053717661)) (lf 3440961)) (node (node (lf 121508719730843) (lf 9150666016837537234984) (lf 121508719730843) (lf 121508719730843)) (node (lf 96716463925156082222497824) (lf 1062957271447494724) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 8255283307) (lf 6936804527508742930474) (lf 8255283307) (lf 8255283307)) (lf 3195245))) (node (node (node (lf 13356032135) (lf 1008885487811002384) (lf 13356032135) (lf 13356032135)) (node (lf 11342766217) (lf 954863182198259764) (lf 11342766217) (lf 11342766217)) (node (lf 12396716473473078771728) (lf 846751503716155400) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16712106168) (lf 7231970454783723536440) (lf 16712106168) (lf 16712106168))) (node (node (lf 13892706439) (lf 1116988373152940056) (lf 13892706439) (lf 13892706439)) (node (lf 32439284441139) (lf 119861129461846) (lf 32439284441139) (lf 32439284441139)) (node (lf 118211661586583) (lf 1062926485121990668) (lf 118211661586583) (lf 118211661586583)) (lf 3408145)) (node (node (lf 3691192343) (lf 100066027552796) (lf 3691192343) (lf 3691192343)) (node (lf 1531963) (lf 1098955282677751820) (lf 1531963) (lf 1531963)) (node (lf 876645) (lf 801731996492890150) (lf 876645) (lf 876645)) (lf 3162443)) (node (node (lf 8117414157133615890572) (lf 864791188308672556) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1613893) (lf 1062963868517261392) (lf 1613893) (lf 1613893)) (node (lf 13429788191944845590572) (lf 8707800044979138199594) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3424633)))) (node (node (node (node (lf 90119) (lf 1597464) (lf 90119) (lf 90119)) (node (lf 4362346521) (lf 16107044908) (lf 4362346521) (lf 4362346521)) (node (lf 8486466157489704943750) (lf 6124985639985762959368) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13577312605488510992432) (lf 1098979471933243440) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 5033271307) (lf 7896071233846752313360) (lf 5033271307) (lf 5033271307)) (node (lf 59927477723179) (lf 1080980466318344244) (lf 59927477723179) (lf 59927477723179)) (node (lf 133605361361107) (lf 747674507178983436) (lf 133605361361107) (lf 133605361361107)) (node (lf 16980484317) (lf 882808888037507132) (lf 16980484317) (lf 16980484317))) (node (node (lf 114909770817677) (lf 14227767320) (lf 114909770817677) (lf 114909770817677)) (node (lf 64325524299797) (lf 9150548944137946316878) (lf 64325524299797) (lf 64325524299797)) (node (lf 104576584825608357357895706) (lf 990873288056373268) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3227943)) (node (node (lf 3959644179) (lf 9298167905236374257692) (lf 3959644179) (lf 3959644179)) (node (lf 68723570860085) (lf 93465468461098) (lf 68723570860085) (lf 68723570860085)) (node (lf 7315693637) (lf 846767996390572070) (lf 7315693637) (lf 7315693637)) (lf 3211609))) (node (node (node (lf 1409392645) (lf 954842291477086224) (lf 1409392645) (lf 1409392645)) (node (lf 15302197380) (lf 11677368366) (lf 15302197380) (lf 15302197380)) (node (lf 99740291233317385788735498) (lf 8117315064743311228936) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 68727329415221) (lf 1062958370958917680) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 24740152582155) (lf 9150548910053085855760) (lf 24740152582155) (lf 24740152582155)) (node (lf 11745443982) (lf 116560715481146) (lf 11745443982) (lf 11745443982)) (node (lf 6241820741) (lf 882782497342357516) (lf 6241820741) (lf 6241820741)) (node (lf 2072801) (lf 9003002007648207601732) (lf 2072801) (lf 2072801))) (node (node (lf 14161191059) (lf 1117009263874179096) (lf 14161191059) (lf 14161191059)) (node (lf 100617260679318) (lf 9150666042126304673878) (lf 100617260679318) (lf 100617260679318)) (node (lf 68725718556701) (lf 8117414150532183326740) (lf 68725718556701) (lf 68725718556701)) (lf 3375413)) (node (node (lf 51131384569877) (lf 8265006128515753967656) (lf 51131384569877) (lf 51131384569877)) (node (lf 139100906021021) (lf 101162049855544) (lf 139100906021021) (lf 139100906021021)) (node (lf 15503777959) (lf 1062940778773151782) (lf 15503777959) (lf 15503777959)) (lf 3490145))) (node (node (node (lf 2617319431) (lf 7084306408210998558736) (lf 2617319431) (lf 2617319431)) (node (lf 1035927981128999046) (lf 8855364992568851546158) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 114363102478534) (lf 990866690986606600) (lf 114363102478534) (lf 114363102478534)) (node (lf 1135043461982748884) (lf 1099008059235991600) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 1171471) (lf 105557411594264) (lf 1171471) (lf 1171471)) (node (lf 35737416605713) (lf 117661569302606) (lf 35737416605713) (lf 35737416605713)) (node (lf 134705007206597) (lf 7674692288364302270476) (lf 134705007206597) (lf 134705007206597)) (lf 3424519)) (node (node (lf 83418980840614172431630340) (lf 864776894657429532) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 35737953443865) (lf 765688908842614796) (lf 35737953443865) (lf 35737953443865)) (node (lf 1135030266232471708) (lf 9002956945263654748180) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 3547567)) (node (node (lf 103914654638221) (lf 11677319212) (lf 103914654638221) (lf 103914654638221)) (node (lf 11806208975238511067168) (lf 990900776048754758) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 15906726091) (lf 8707691958588081111082) (lf 15906726091) (lf 15906726091)) (lf 3375473))) (node (node (node (lf 22541666230281) (lf 7084333429808762830864) (lf 22541666230281) (lf 22541666230281)) (node (lf 1400875) (lf 954865381221548084) (lf 1400875) (lf 1400875)) (node (lf 14027448465) (lf 9002893888271801679880) (lf 14027448465) (lf 14027448465)) (node (lf 8389615675) (lf 9002857885863061717048) (lf 8389615675) (lf 8389615675))) (node (node (lf 9346855575561) (lf 116553870114840) (lf 9346855575561) (lf 9346855575561)) (node (lf 92487031319405306755432466) (lf 138552827412566) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 14430027926) (lf 6936723450620822208532) (lf 14430027926) (lf 14430027926)) (lf 3522833)) (node (node (lf 14429642899) (lf 7822284264148849655836) (lf 14429642899) (lf 14429642899)) (node (lf 94905178124558541550600218) (lf 882786897200971796) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 942187) (lf 891803990382477350) (lf 942187) (lf 942187)) (lf 3342667)) (node (node (lf 221199) (lf 864793387331960876) (lf 221199) (lf 221199)) (node (lf 11953940565910645915652) (lf 1098993765584724050) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 131957302051044) (lf 846774590507466800) (lf 131957302051044) (lf 131957302051044)) (lf 3187075)))) (node (node (node (node (lf 1106053) (lf 14227767363) (lf 1106053) (lf 1106053)) (node (lf 6510092321) (lf 1008922871206674476) (lf 6510092321) (lf 6510092321)) (node (lf 14027366537) (lf 7231790284410349322248) (lf 14027366537) (lf 14027366537)) (node (lf 16175177937) (lf 945859281344233520) (lf 16175177937) (lf 16175177937))) (node (node (lf 9597722763) (lf 9298023783451228373008) (lf 9597722763) (lf 9597722763)) (node (lf 59926672416781) (lf 7822284278442500816950) (lf 59926672416781) (lf 59926672416781)) (node (lf 8929206034056095482002) (lf 747674510937079820) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139104664527037) (lf 9002947960054632546364) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 936836693155233932) (lf 16107044888) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 1499191) (lf 9298140911126400680014) (lf 1499191) (lf 1499191)) (node (lf 120960977617050) (lf 8117369114535909539860) (lf 120960977617050) (lf 120960977617050)) (lf 3309867)) (node (node (lf 12550643867) (lf 864783491727196200) (lf 12550643867) (lf 12550643867)) (node (lf 35738221977645) (lf 114355585286192) (lf 35738221977645) (lf 35738221977645)) (node (lf 1941733) (lf 882796793409601574) (lf 1941733) (lf 1941733)) (lf 3359067))) (node (node (node (lf 10000343173) (lf 1116971880478343184) (lf 10000343173) (lf 10000343173)) (node (lf 30239724199943) (lf 105564793733166) (lf 30239724199943) (lf 30239724199943)) (node (lf 981897982089117834) (lf 765686706665242632) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 68727329169461) (lf 1098989367538040880) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 9887652990688889487364) (lf 9298275985030361579536) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 35737416622125) (lf 116561118134336) (lf 35737416622125) (lf 35737416622125)) (node (lf 5704818709) (lf 76972793659404) (lf 5704818709) (lf 5704818709)) (node (lf 2040001) (lf 9003002014245277368400) (lf 2040001) (lf 2040001))) (node (node (lf 14161240211) (lf 1117010363385823256) (lf 14161240211) (lf 14161240211)) (node (lf 31339772813337) (lf 666607518017028104) (lf 31339772813337) (lf 31339772813337)) (node (lf 123709890978005) (lf 7748515297854340235284) (lf 123709890978005) (lf 123709890978005)) (lf 3424567)) (node (node (lf 85837127663781805736280084) (lf 113260972589096) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 138551150198940) (lf 936852082962071612) (lf 138551150198940) (lf 138551150198940)) (node (lf 66528037642281) (lf 846770192460939306) (lf 66528037642281) (lf 66528037642281)) (lf 3195235))) (node (node (node (lf 9597689991) (lf 8855193839290336739344) (lf 9597689991) (lf 9597689991)) (node (lf 57727649128487) (lf 9150539919346505515054) (lf 57727649128487) (lf 57727649128487)) (node (lf 1712209) (lf 801715507442368520) (lf 1712209) (lf 1712209)) (node (lf 2039929) (lf 9002839868166017318962) (lf 2039929) (lf 2039929))) (node (node (lf 5301985295) (lf 131948911886360) (lf 5301985295) (lf 5301985295)) (node (lf 62126769446953) (lf 136353267253326) (lf 62126769446953) (lf 62126769446953)) (node (lf 1098999269653364932) (lf 7453367388276404027404) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3326217)) (node (node (lf 117108525670533) (lf 1134992876326191132) (lf 117108525670533) (lf 117108525670533)) (node (lf 106115288719529) (lf 882782499154460684) (lf 106115288719529) (lf 106115288719529)) (node (lf 778319) (lf 1062930883168501780) (lf 778319) (lf 778319)) (lf 3260741)) (node (node (lf 121506572181645) (lf 1116988373152940076) (lf 121506572181645) (lf 121506572181645)) (node (lf 565315) (lf 936859779543466058) (lf 565315) (lf 565315)) (node (lf 1941613) (lf 8117414162626811232298) (lf 1941613) (lf 1941613)) (lf 3482023))) (node (node (node (lf 9740061028098951421958) (lf 9150368766067990708240) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 90068884532267569981440010) (lf 1008911876090232884) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 15101206673) (lf 990866691792273416) (lf 15101206673) (lf 15101206673)) (node (lf 68727329366109) (lf 9002893914660080746552) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 44533509398541) (lf 12214255640) (lf 44533509398541) (lf 44533509398541)) (node (lf 133053390700723) (lf 138553095848026) (lf 133053390700723) (lf 133053390700723)) (node (lf 8120967255) (lf 765693303735009300) (lf 8120967255) (lf 8120967255)) (lf 3408153)) (node (node (lf 963870385950048390) (lf 9298023790048298139676) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 846779546229620890) (lf 945837291984273428) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1990885) (lf 91266444820518) (lf 1990885) (lf 1990885)) (lf 3539279)) (node (node (lf 1319067) (lf 1116994970222805036) (lf 1319067) (lf 1319067)) (node (lf 1026937276495052932) (lf 129749620686943) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7584211051) (lf 97863514603568) (lf 7584211051) (lf 7584211051)) (lf 3416479)))) (node (node (node (node (lf 1138823) (lf 756683904919994384) (lf 1138823) (lf 1138823)) (node (lf 12953329809) (lf 1080981565829988396) (lf 12953329809) (lf 12953329809)) (node (lf 13289160840) (lf 6272640657369000624136) (lf 13289160840) (lf 13289160840)) (node (lf 7852679219) (lf 1098981670956531760) (lf 7852679219) (lf 7852679219))) (node (node (lf 11476787339) (lf 123154966773776) (lf 11476787339) (lf 11476787339)) (node (lf 11068532865974057410572) (lf 123157516910646) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 7852433491) (lf 6789167508031340363788) (lf 7852433491) (lf 7852433491)) (node (lf 1007727) (lf 1098981670956892220) (lf 1007727) (lf 1007727))) (node (node (lf 1543675923) (lf 963883575726948376) (lf 1543675923) (lf 1543675923)) (node (lf 101717107957927) (lf 8855446078252865290324) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332555817045) (lf 7674674278363839266836) (lf 53332555817045) (lf 53332555817045)) (lf 3359023)) (node (node (lf 12550627467) (lf 1116985074618040360) (lf 12550627467) (lf 12550627467)) (node (lf 68723839311917) (lf 6980100144) (lf 68723839311917) (lf 68723839311917)) (node (lf 1892455) (lf 936839988938145830) (lf 1892455) (lf 1892455)) (lf 3178845))) (node (node (node (lf 1155205) (lf 702640710196887568) (lf 1155205) (lf 1155205)) (node (lf 88859811120682653817520134) (lf 9298023799943902789678) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 100949364644900102929465414) (lf 8707628889501600137224) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 112434676543674628493180980) (lf 115455700910128) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 86321394720907) (lf 1116978477548142616) (lf 86321394720907) (lf 86321394720907)) (node (lf 26941189333009) (lf 131954281152576) (lf 26941189333009) (lf 26941189333009)) (node (lf 64327672045589) (lf 9002812825677532119052) (lf 64327672045589) (lf 64327672045589)) (node (lf 1135043461647171776) (lf 9003002015344788996178) (lf 1135043461647171776) (lf 1135043461647171776))) (node (node (lf 15944596496403) (lf 1117024657037197336) (lf 15944596496403) (lf 15944596496403)) (node (lf 66524816023607) (lf 891787499385962504) (lf 66524816023607) (lf 66524816023607)) (node (lf 121510733455517) (lf 9002893894868871446548) (lf 121510733455517) (lf 121510733455517)) (lf 3506491)) (node (node (lf 103914386186389) (lf 131952670539816) (lf 103914386186389) (lf 103914386186389)) (node (lf 516151) (lf 936856481008582724) (lf 516151) (lf 516151)) (node (lf 13282196226605860044840) (lf 1062942977795948586) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3228009))) (node (node (node (lf 11208351879) (lf 79168327221264) (lf 11208351879) (lf 11208351879)) (node (lf 31339370061833) (lf 9150593962542034059310) (lf 31339370061833) (lf 31339370061833)) (node (lf 62128917192721) (lf 828737105206640648) (lf 62128917192721) (lf 62128917192721)) (node (lf 8121131065) (lf 8707800049377184710706) (lf 8121131065) (lf 8121131065))) (node (node (lf 13892722831) (lf 11677319192) (lf 13892722831) (lf 13892722831)) (node (lf 91882494582086001678942224) (lf 123159530176596) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 9003002017000365523092) (lf 9002893890470824935436) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3260685)) (node (node (lf 116558232961156) (lf 10469408796) (lf 116558232961156) (lf 116558232961156)) (node (lf 105565532897448) (lf 945832893937762316) (lf 105565532897448) (lf 105565532897448)) (node (lf 15101305041) (lf 6936741474914936373286) (lf 15101305041) (lf 15101305041)) (lf 3211591)) (node (node (lf 8117288054694580748428) (lf 426028) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1614019) (lf 1098989367538212938) (lf 1614019) (lf 1614019)) (node (lf 68727060930605) (lf 7674728333653995716650) (lf 68727060930605) (lf 68727060930605)) (lf 3195253))) (node (node (node (lf 92918464454789) (lf 954842291477315600) (lf 92918464454789) (lf 92918464454789)) (node (lf 102266259726474) (lf 14227767348) (lf 102266259726474) (lf 102266259726474)) (node (lf 50033618214931) (lf 6272559594774731063308) (lf 50033618214931) (lf 50033618214931)) (node (lf 14020088513050675347548) (lf 9002947957855609290808) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 82209907429036952849072140) (lf 12482723864) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 31339638579221) (lf 136355548954736) (lf 31339638579221) (lf 31339638579221)) (node (lf 6510256153) (lf 9002776801278559600660) (lf 6510256153) (lf 6510256153)) (lf 3490077)) (node (node (lf 18143619751945) (lf 119857237147676) (lf 18143619751945) (lf 18143619751945)) (node (lf 102816283967642) (lf 1098959680724262932) (lf 102816283967642) (lf 102816283967642)) (node (lf 1990891) (lf 9002812839971183280166) (lf 1990891) (lf 1990891)) (lf 3260753)) (node (node (lf 1269903) (lf 1080969471201902636) (lf 1269903) (lf 1269903)) (node (lf 12027736546106338197510) (lf 6124949611188743929864) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7449731119) (lf 882806686598234160) (lf 7449731119) (lf 7449731119)) (lf 3383707))))) (node (node (node (node (node (lf 155653) (lf 3539327) (lf 155653) (lf 155653)) (node (lf 4362346525) (lf 14362001452) (lf 4362346525) (lf 4362346525)) (node (lf 15503909063) (lf 630578721601978376) (lf 15503909063) (lf 15503909063)) (node (lf 62129722499121) (lf 990893079265738800) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1006739467) (lf 9150404794865009737744) (lf 1006739467) (lf 1006739467)) (node (lf 26941055131661) (lf 16643981364) (lf 26941055131661) (lf 26941055131661)) (node (lf 120410953392339) (lf 8707529812508821061644) (lf 120410953392339) (lf 120410953392339)) (node (lf 16980549869) (lf 1098979471933636664) (lf 16980549869) (lf 16980549869))) (node (node (lf 114908697059465) (lf 1116998268757737496) (lf 114908697059465) (lf 114908697059465)) (node (lf 33538930286613) (lf 8043744299713359953998) (lf 33538930286613) (lf 33538930286613)) (node (lf 1794139) (lf 909808493555744788) (lf 1794139) (lf 1794139)) (lf 3490079)) (node (node (lf 84626873552489231146975240) (lf 8265096193911231774748) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 68723839311931) (lf 891806191083634730) (lf 68723839311931) (lf 68723839311931)) (node (lf 7852597349) (lf 9002839861568947552294) (lf 7852597349) (lf 7852597349)) (lf 3227987))) (node (node (node (lf 872488965) (lf 837748699420622864) (lf 872488965) (lf 872488965)) (node (lf 15369314437) (lf 1117024657037197356) (lf 15369314437) (lf 15369314437)) (node (lf 12175256455500754599946) (lf 7231871349203642138632) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 134156727763122) (lf 107759119401008) (lf 134156727763122) (lf 134156727763122))) (node (node (lf 7453250302387237781643) (lf 9150539902853831098384) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 96218744414351) (lf 105565599039546) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327135158341) (lf 801717702841729036) (lf 64327135158341) (lf 64327135158341)) (node (lf 14093861976347205419070) (lf 9002956971651933814852) (lf 14093861976347205419070) (lf 14093861976347205419070))) (node (node (lf 10134659219) (lf 981901273039798296) (lf 10134659219) (lf 10134659219)) (node (lf 101167352135846) (lf 8265123247394833252438) (lf 101167352135846) (lf 101167352135846)) (node (lf 68725987057749) (lf 7231970434992514236436) (lf 68725987057749) (lf 68725987057749)) (lf 3244337)) (node (node (lf 18143888187405) (lf 100066832859176) (lf 18143888187405) (lf 18143888187405)) (node (lf 68723570745373) (lf 1098976173398679602) (lf 68723570745373) (lf 68723570745373)) (node (lf 7449927719) (lf 990883184466690086) (lf 7449927719) (lf 7449927719)) (lf 3408225))) (node (node (node (lf 1105927) (lf 756683905188560912) (lf 1105927) (lf 1105927)) (node (lf 100616656707719) (lf 136351119769646) (lf 100616656707719) (lf 100616656707719)) (node (lf 114912858300559) (lf 909801896485978120) (lf 114912858300559) (lf 114912858300559)) (node (lf 1135043461982863588) (lf 1098999263142838320) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 85771571798154) (lf 3490021400) (lf 85771571798154) (lf 85771571798154)) (node (lf 35737416605737) (lf 9150539929242110165056) (lf 35737416605737) (lf 35737416605737)) (node (lf 134704470319301) (lf 8707691942095406694412) (lf 134704470319301) (lf 134704470319301)) (lf 3227907)) (node (node (lf 46732801187861) (lf 9297915703657241051164) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339638497305) (lf 1062924286098661384) (lf 31339638497305) (lf 31339638497305)) (node (lf 1135030266232520916) (lf 8707800032884510294036) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 3473729)) (node (node (lf 88521223348365) (lf 9298239969427482083368) (lf 88521223348365) (lf 88521223348365)) (node (lf 11806208975238779568176) (lf 1098986069003329604) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7315742795) (lf 7231952432688632627242) (lf 7315742795) (lf 7315742795)) (lf 3244397))) (node (node (node (lf 1122313) (lf 1080943082922672144) (lf 1122313) (lf 1122313)) (node (lf 101716168335497) (lf 1080963973643681844) (lf 101716168335497) (lf 101716168335497)) (node (lf 1513271053890756624) (lf 8707709954294892953608) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 8389615731) (lf 8117414170323392626744) (lf 8389615731) (lf 8389615731))) (node (node (lf 13892968591) (lf 100059182432280) (lf 13892968591) (lf 13892968591)) (node (lf 30240126951443) (lf 123159664394326) (lf 30240126951443) (lf 30240126951443)) (node (lf 14430126278) (lf 1098955282677825548) (lf 14430126278) (lf 14430126278)) (lf 3440913)) (node (node (lf 3691175955) (lf 102265050841116) (lf 3691175955) (lf 3691175955)) (node (lf 33539064487979) (lf 765693306889125908) (lf 33539064487979) (lf 33539064487979)) (node (lf 942181) (lf 828753594659766310) (lf 942181) (lf 942181)) (lf 3195211)) (node (node (lf 270351) (lf 12214255660) (lf 270351) (lf 270351)) (node (lf 1459221260487139394) (lf 990907373118521426) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 13429788193594314358828) (lf 9002947950159027896362) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3449251)))) (node (node (node (node (lf 155655) (lf 12885426211) (lf 155655) (lf 155655)) (node (lf 6509830169) (lf 16643981356) (lf 6509830169) (lf 6509830169)) (node (lf 14027382981) (lf 666607514862911496) (lf 14027382981) (lf 14027382981)) (node (lf 13577312605488510795824) (lf 882808885621522480) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 2885902347) (lf 8265006115321614434320) (lf 2885902347) (lf 2885902347)) (node (lf 59926403964941) (lf 1135023662652096564) (lf 59926403964941) (lf 59926403964941)) (node (lf 120410819158163) (lf 6789149493632830849036) (lf 120410819158163) (lf 120410819158163)) (node (lf 16980484285) (lf 8707746011679214305340) (lf 16980484285) (lf 16980484285))) (node (node (lf 720655664502898824) (lf 14362001432) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 11363464596172608782356) (lf 9298122896727891165262) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 121510733439179) (lf 81370840170516) (lf 121510733439179) (lf 121510733439179)) (lf 3309863)) (node (node (lf 6107127827) (lf 9298275991627431346204) (lf 6107127827) (lf 6107127827)) (node (lf 33539064438813) (lf 1062942977796333610) (lf 33539064438813) (lf 33539064438813)) (node (lf 7852564549) (lf 8707709970787567370278) (lf 7852564549) (lf 7852564549)) (lf 3227993))) (node (node (node (lf 4630618117) (lf 963849490866044944) (lf 4630618117) (lf 4630618117)) (node (lf 1867908) (lf 1080959575597154350) (lf 1867908) (lf 1867908)) (node (lf 129207314800843) (lf 747672311913824264) (lf 129207314800843) (lf 129207314800843)) (node (lf 68727597867093) (lf 936859778536783920) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 15944059559941) (lf 9150593946049359642640) (lf 15944059559941) (lf 15944059559941)) (node (lf 11745411214) (lf 136351925076026) (lf 11745411214) (lf 11745411214)) (node (lf 7852499029) (lf 936825693676109836) (lf 7852499029) (lf 7852499029)) (node (lf 2072769) (lf 1062957271447568452) (lf 2072769) (lf 2072769))) (node (node (lf 12013723795) (lf 1135023662652096536) (lf 12013723795) (lf 12013723795)) (node (lf 1515577) (lf 9150666047623862812768) (lf 1515577) (lf 1515577)) (node (lf 12839492374438441861204) (lf 846758100785922068) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 3391797)) (node (node (lf 51131384569869) (lf 8855301938875533361192) (lf 51131384569869) (lf 51131384569869)) (node (lf 105565801365660) (lf 1098979471933562936) (lf 105565801365660) (lf 105565801365660)) (node (lf 66528037642343) (lf 1098969576328986662) (lf 66528037642343) (lf 66528037642343)) (lf 3514795))) (node (node (node (lf 4764803079) (lf 92368640737296) (lf 4764803079) (lf 4764803079)) (node (lf 1035927981531652230) (lf 9150512897748741242926) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 114363102478478) (lf 74773770403848) (lf 114363102478478) (lf 114363102478478)) (node (lf 8121147507) (lf 6936804531906789441586) (lf 8121147507) (lf 8121147507))) (node (node (lf 3154255887) (lf 360472) (lf 3154255887) (lf 3154255887)) (node (lf 62126769446957) (lf 119860592590926) (lf 62126769446957) (lf 62126769446957)) (node (lf 121510330671253) (lf 846753702739410956) (lf 121510330671253) (lf 121510330671253)) (lf 3178761)) (node (node (lf 83418980840616371454885892) (lf 10469343260) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 66524816023593) (lf 76972189679628) (lf 66524816023593) (lf 66524816023593)) (node (lf 794719) (lf 990873288862040084) (lf 794719) (lf 794719)) (lf 3178821)) (node (node (lf 121506840682637) (lf 954858784151683116) (lf 121506840682637) (lf 121506840682637)) (node (lf 12953559225) (lf 108858631249990) (lf 12953559225) (lf 12953559225)) (node (lf 15906726059) (lf 9002839863767970807850) (lf 15906726059) (lf 15906726059)) (lf 3408241))) (node (node (node (lf 9739988966106397196292) (lf 95667175669776) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 32438747504683) (lf 1080966172666970164) (lf 32438747504683) (lf 32438747504683)) (node (lf 132506252353743) (lf 936823496263729160) (lf 132506252353743) (lf 132506252353743)) (node (lf 2072701) (lf 7748515317645549535288) (lf 2072701) (lf 2072701))) (node (node (lf 18143082815497) (lf 131948911951896) (lf 18143082815497) (lf 18143082815497)) (node (lf 102816619585683) (lf 123159932829786) (lf 102816619585683) (lf 102816619585683)) (node (lf 6510272597) (lf 747678908983590932) (lf 6510272597) (lf 6510272597)) (lf 3277077)) (node (node (lf 12282159239) (lf 8265006121918684200988) (lf 12282159239) (lf 12282159239)) (node (lf 103916399648939) (lf 891794096455729172) (lf 103916399648939) (lf 103916399648939)) (node (lf 106994141370981130044981282) (lf 936839987327270950) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3359055)) (node (node (lf 778267) (lf 12482723884) (lf 778267) (lf 778267)) (node (lf 11953940565910645915652) (lf 120953259155548) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 138554573168874) (lf 882803388063301680) (lf 138554573168874) (lf 138554573168874)) (lf 3219847)))) (node (node (node (node (lf 1138821) (lf 16643981347) (lf 1138821) (lf 1138821)) (node (lf 10805813393) (lf 1080980466318344236) (lf 10805813393) (lf 10805813393)) (node (lf 13960265924) (lf 7748299118475156291592) (lf 13960265924) (lf 13960265924)) (node (lf 16175169744) (lf 990895278289027120) (lf 16175169744) (lf 16175169744))) (node (node (lf 10403029131) (lf 113259361976336) (lf 10403029131) (lf 10403029131)) (node (lf 59927477723149) (lf 8855301946572114755638) (lf 59927477723149) (lf 59927477723149)) (node (lf 1744981) (lf 8707610877302113878028) (lf 1744981) (lf 1744981)) (node (lf 139104664395965) (lf 990895279094595644) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 936836693155233928) (lf 16643981336) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 65424767508519) (lf 9150593980134220103758) (lf 65424767508519) (lf 65424767508519)) (node (lf 120960977551514) (lf 9002812830075578630164) (lf 120960977551514) (lf 120960977551514)) (lf 3375405)) (node (node (lf 14698127515) (lf 11274649640) (lf 14698127515) (lf 14698127515)) (node (lf 35738221977629) (lf 115455096930352) (lf 35738221977629) (lf 35738221977629)) (node (lf 16443547845) (lf 8707745999584586399782) (lf 16443547845) (lf 16443547845)) (lf 3391835))) (node (node (node (lf 1122437) (lf 6198808649475800924176) (lf 1122437) (lf 1122437)) (node (lf 56628540137479) (lf 8265006131814288850990) (lf 56628540137479) (lf 56628540137479)) (node (lf 1053955576127045770) (lf 6789167505832317108232) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 112434676557187077582389332) (lf 114356189265968) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 9887652997286160605194) (lf 864776894657298456) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 26941189365777) (lf 117660629778496) (lf 26941189365777) (lf 26941189365777)) (node (lf 7852433429) (lf 1062926485121531916) (lf 7852433429) (lf 7852433429)) (node (lf 1974497) (lf 1062963868517335120) (lf 1974497) (lf 1974497))) (node (node (lf 14161436819) (lf 1008926169741606936) (lf 14161436819) (lf 14161436819)) (node (lf 66524279136309) (lf 74771018940424) (lf 66524279136309) (lf 66524279136309)) (node (lf 139103322218715) (lf 8117450179329202356244) (lf 139103322218715) (lf 139103322218715)) (lf 3359035)) (node (node (lf 85837127663781805736280076) (lf 116559507521576) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 138551351550108) (lf 1062952873400983612) (lf 138551351550108) (lf 138551351550108)) (node (lf 13282196226605860044900) (lf 882798990016774186) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3309923))) (node (node (node (lf 10134560903) (lf 9150341744470226436112) (lf 10134560903) (lf 10134560903)) (node (lf 31338833174537) (lf 9298113871936450363438) (lf 31338833174537) (lf 31338833174537)) (node (lf 62128917192783) (lf 9002812823478508863496) (lf 62128917192783) (lf 62128917192783)) (node (lf 8121147497) (lf 8117414167024857743410) (lf 8121147497) (lf 8121147497))) (node (node (lf 9731956875) (lf 136347495268376) (lf 9731956875) (lf 9731956875)) (node (lf 62125695639569) (lf 138552290541646) (lf 62125695639569) (lf 62125695639569)) (node (lf 990909030104334484) (lf 7674728317161321299980) (lf 990909030104334484) (lf 990909030104334484)) (lf 3178765)) (node (node (lf 85771907383428) (lf 7084333436405832597532) (lf 85771907383428) (lf 85771907383428)) (node (lf 136902151184567) (lf 891789698409218060) (lf 136902151184567) (lf 136902151184567)) (node (lf 1843297) (lf 1098959680724336660) (lf 1843297) (lf 1843297)) (lf 3293509)) (node (node (lf 121508719730837) (lf 100059182432300) (lf 121508719730837) (lf 121508719730837)) (node (lf 581699) (lf 990902975072010314) (lf 581699) (lf 581699)) (node (lf 68727060930667) (lf 846770195413827626) (lf 68727060930667) (lf 68727060930667)) (lf 3506545))) (node (node (node (lf 9740061028098951421956) (lf 9297942718657935556624) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 102816082649227) (lf 1080969471201902644) (lf 102816082649227) (lf 102816082649227)) (node (lf 16174948497) (lf 1062924286098735112) (lf 16174948497) (lf 16174948497)) (node (lf 68727329366077) (lf 8707755016679445807160) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 44533509398537) (lf 954863182198259736) (lf 44533509398537) (lf 44533509398537)) (node (lf 133053122240658) (lf 131956428636256) (lf 133053122240658) (lf 133053122240658)) (node (lf 6510272537) (lf 6789167512429386874900) (lf 6510272537) (lf 6510272537)) (lf 3473689)) (node (node (lf 13745439023113) (lf 113260167282716) (lf 13745439023113) (lf 13745439023113)) (node (lf 103366643826858) (lf 990873288258060308) (lf 103366643826858) (lf 103366643826858)) (node (lf 1876163) (lf 1062940778772693030) (lf 1876163) (lf 1876163)) (lf 3178833)) (node (node (lf 1319063) (lf 12885426220) (lf 1319063) (lf 1319063)) (node (lf 1630279) (lf 134148204068959) (lf 1630279) (lf 1630279)) (node (lf 7584211047) (lf 1062947375842476080) (lf 7584211047) (lf 7584211047)) (lf 3506557)))) (node (node (node (node (lf 1204359) (lf 79167790186512) (lf 1204359) (lf 1204359)) (node (lf 15100813457) (lf 1135024762163740716) (lf 15100813457) (lf 15100813457)) (node (lf 13960265864) (lf 747672308155727880) (lf 13960265864) (lf 13960265864)) (node (lf 7718199347) (lf 909834881834975280) (lf 7718199347) (lf 7718199347))) (node (node (lf 13624270987) (lf 131951059927056) (lf 13624270987) (lf 13624270987)) (node (lf 1433647) (lf 136351656640566) (lf 1433647) (lf 1433647)) (node (lf 5704933397) (lf 6936741460621285212172) (lf 5704933397) (lf 5704933397)) (node (lf 1007711) (lf 9003074060844199149628) (lf 1007711) (lf 1007711))) (node (node (lf 3422724115) (lf 981897974504865816) (lf 3422724115) (lf 3422724115)) (node (lf 101717107957911) (lf 9150593983432754987092) (lf 101717107957911) (lf 101717107957911)) (node (lf 68725987057755) (lf 7748461254658811691028) (lf 68725987057755) (lf 68725987057755)) (lf 3440943)) (node (node (lf 14698111115) (lf 7084333443002902364200) (lf 14698111115) (lf 14698111115)) (node (lf 68723839311901) (lf 129749620351024) (lf 68723839311901) (lf 68723839311901)) (node (lf 7449944167) (lf 8707800042780114944038) (lf 7449944167) (lf 7449944167)) (lf 3244381))) (node (node (node (lf 13221601413) (lf 7084252365015470014480) (lf 13221601413) (lf 13221601413)) (node (lf 88859811120685952352403462) (lf 113261375242286) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 100949364644900102929465358) (lf 801715503818473480) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 112434676557187076642734132) (lf 1062964968028782640) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 86321394720901) (lf 1134992876326060056) (lf 86321394720901) (lf 86321394720901)) (node (lf 62125695688745) (lf 136352327729216) (lf 62125695688745) (lf 62125695688745)) (node (lf 64327135043605) (lf 6936804511016068513804) (lf 64327135043605) (lf 64327135043605)) (node (lf 3162371) (lf 1098999263142936668) (lf 3162371) (lf 3162371))) (node (node (lf 29138736029715) (lf 1135043453861691416) (lf 29138736029715) (lf 29138736029715)) (node (lf 31339772715033) (lf 936823495659749384) (lf 31339772715033) (lf 31339772715033)) (node (lf 139103053766813) (lf 8707754996888236507156) (lf 139103053766813) (lf 139103053766813)) (lf 3350935)) (node (node (lf 121506572230805) (lf 136350717116456) (lf 121506572230805) (lf 121506572230805)) (node (lf 516143) (lf 945863680263340100) (lf 516143) (lf 516143)) (node (lf 13282196226605860028456) (lf 1098971775351783466) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3309929))) (node (node (node (lf 13355835527) (lf 864770297587662864) (lf 13355835527) (lf 13355835527)) (node (lf 57727649128457) (lf 9150666020136072118318) (lf 57727649128457) (lf 57727649128457)) (node (lf 1513271053890756686) (lf 8707691939896383438856) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 8121032761) (lf 1062947375842918450) (lf 8121032761) (lf 8121032761))) (node (node (lf 11745222795) (lf 927837185984806936) (lf 11745222795) (lf 11745222795)) (node (lf 91882494649641645491159056) (lf 131955623329876) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1098999269653250196) (lf 936825695286984716) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3293453)) (node (node (lf 954848892909928580) (lf 954848888547082268) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 136352328261814) (lf 990868890211549196) (lf 136352328261814) (lf 136352328261814)) (node (lf 123709890896033) (lf 7231889380094826070054) (lf 123709890896033) (lf 123709890896033)) (lf 3227975)) (node (node (lf 8117414157133615939732) (lf 116553870114860) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1630403) (lf 945870277333106768) (lf 1630403) (lf 1630403)) (node (lf 13429788193594314408036) (lf 8707746001783609655338) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3277173))) (node (node (node (lf 11342520453) (lf 1080943082922737680) (lf 11342520453) (lf 11342520453)) (node (lf 128655344124075) (lf 14362001460) (lf 128655344124075) (lf 128655344124075)) (node (lf 102158438020456222141603906) (lf 666609713886167052) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 14020088513050675347516) (lf 9002956965054864048184) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 82209907429036952849072136) (lf 12885426200) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 64325255864371) (lf 138555109113976) (lf 64325255864371) (lf 64325255864371)) (node (lf 8120868889) (lf 801722100888240148) (lf 8120868889) (lf 8120868889)) (lf 3522845)) (node (node (lf 31337759285257) (lf 123155772080156) (lf 31337759285257) (lf 31337759285257)) (node (lf 1548349) (lf 91266445205542) (lf 1548349) (lf 1548349)) (node (lf 1990851) (lf 7231952430489609371686) (lf 1990851) (lf 1990851)) (lf 3293521)) (node (node (lf 1237135) (lf 1116998268757737516) (lf 1237135) (lf 1237135)) (node (lf 12027736550504384708614) (lf 6272523563778688778248) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1974385) (lf 891813885987192880) (lf 1974385) (lf 1974385)) (lf 3408255))))) (node (node (node (node (node (lf 286725) (lf 286744) (lf 286725) (lf 286725)) (node (lf 6509830173) (lf 14630469676) (lf 6509830173) (lf 6509830173)) (node (lf 14430036103) (lf 8707493781512778776584) (lf 14430036103) (lf 14430036103)) (node (lf 62129454063665) (lf 101162049536048) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1812045835) (lf 105562780467216) (lf 1812045835) (lf 1812045835)) (node (lf 59926672416811) (lf 16912449588) (lf 59926672416811) (lf 59926672416811)) (node (lf 133605092925651) (lf 9002677717688710758412) (lf 133605092925651) (lf 133605092925651)) (node (lf 16980549853) (lf 9003074058645175894072) (lf 16980549853) (lf 16980549853))) (node (node (lf 88520417976457) (lf 1135012667535654936) (lf 88520417976457) (lf 88520417976457)) (node (lf 64325524332597) (lf 8265105228598277226574) (lf 64325524332597) (lf 64325524332597)) (node (lf 51133398278219) (lf 936830091722620948) (lf 51133398278219) (lf 51133398278219)) (lf 3522847)) (node (node (lf 3959660571) (lf 8855392004271011168284) (lf 3959660571) (lf 3959660571)) (node (lf 33539064504365) (lf 909820589593149482) (lf 33539064504365) (lf 33539064504365)) (node (lf 7047258181) (lf 7231970444888118886438) (lf 7047258181) (lf 7047258181)) (lf 3277139))) (node (node (node (lf 1409359877) (lf 864770297587499024) (lf 1409359877) (lf 1409359877)) (node (lf 1376388) (lf 1135043453861691436) (lf 1376388) (lf 1376388)) (node (lf 12175328513094792527882) (lf 7453232278088559411208) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 2007157) (lf 1062957271447273520) (lf 2007157) (lf 2007157))) (node (node (lf 1155085) (lf 9298113855443775946768) (lf 1155085) (lf 1155085)) (node (lf 96218677297294) (lf 7822284280641524072506) (lf 96218677297294) (lf 96218677297294)) (node (lf 46734814781461) (lf 828739301008605196) (lf 46734814781461) (lf 46734814781461)) (node (lf 2072825) (lf 990899677141106756) (lf 2072825) (lf 2072825))) (node (node (lf 10403094675) (lf 1008922871206674456) (lf 10403094675) (lf 10403094675)) (node (lf 101167352135830) (lf 8855446079352376918102) (lf 101167352135830) (lf 101167352135830)) (node (lf 53332555767837) (lf 7305757411287486660628) (lf 53332555767837) (lf 53332555767837)) (lf 3326257)) (node (node (lf 33537050976269) (lf 105564391079976) (lf 33537050976269) (lf 33537050976269)) (node (lf 106115557187741) (lf 882806688410271800) (lf 106115557187741) (lf 106115557187741)) (node (lf 7986798631) (lf 8707854085975643488294) (lf 7986798631) (lf 7986798631)) (lf 3440993))) (node (node (node (lf 1006706695) (lf 6420223621556246741008) (lf 1006706695) (lf 1006706695)) (node (lf 127005875314855) (lf 7822347324439237607470) (lf 127005875314855) (lf 127005875314855)) (node (lf 114912858267791) (lf 936823494652854280) (lf 114912858267791) (lf 114912858267791)) (node (lf 1135043461982863572) (lf 129749620686896) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 85771370446980) (lf 100059182366744) (lf 85771370446980) (lf 85771370446980)) (node (lf 26941055115281) (lf 9150666030031676768320) (lf 26941055115281) (lf 26941055115281)) (node (lf 117112149942421) (lf 9002839847275296391180) (lf 117112149942421) (lf 117112149942421)) (lf 3285391)) (node (node (lf 83418980732527781374738436) (lf 85765396987932) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 66524279119913) (lf 1098953083654496264) (lf 66524279119913) (lf 66524279119913)) (node (lf 1008927827197329564) (lf 9002947938064399990804) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3506497)) (node (node (lf 103914654638229) (lf 95661001654316) (lf 103914654638229) (lf 103914654638229)) (node (lf 11806208975238779568160) (lf 909835982755938374) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7315742763) (lf 8117396148228301717546) (lf 7315742763) (lf 7315742763)) (lf 3342701))) (node (node (node (lf 22541129293831) (lf 1116971880478507024) (lf 22541129293831) (lf 22541129293831)) (node (lf 12416524425) (lf 1116992771199516724) (lf 12416524425) (lf 12416524425)) (node (lf 15101206735) (lf 7748515291257270468616) (lf 15101206735) (lf 15101206735)) (node (lf 8389615723) (lf 846777891995222072) (lf 8389615723) (lf 8389615723))) (node (node (lf 7600842263877932630150) (lf 105557411659800) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 63225610002451) (lf 131955757547606) (lf 63225610002451) (lf 63225610002451)) (node (lf 118211594469526) (lf 9003074034455920082956) (lf 118211594469526) (lf 118211594469526)) (lf 3457297)) (node (node (lf 3691175943) (lf 8855274910680699322396) (lf 3691175943) (lf 3691175943)) (node (lf 94902964506261946789871642) (lf 81370236190740) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 876647) (lf 846767993437683750) (lf 876647) (lf 876647)) (lf 3244363)) (node (node (lf 778273) (lf 954863182198259756) (lf 778273) (lf 778273)) (node (lf 1459212463387459588) (lf 115455701016658) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1135039063399416036) (lf 1062942977796407338) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3506553)))) (node (node (node (node (lf 155659) (lf 12885450816) (lf 155659) (lf 155659)) (node (lf 4362346513) (lf 16912449580) (lf 4362346513) (lf 4362346513)) (node (lf 13356277897) (lf 6789068426640514777096) (lf 13356277897) (lf 13356277897)) (node (lf 13577312605488242360368) (lf 909830483788398640) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 5033385995) (lf 8855301925681393827856) (lf 5033385995) (lf 5033385995)) (node (lf 33538393350157) (lf 1135039055815114804) (lf 33538393350157) (lf 33538393350157)) (node (lf 8929188018558074372242) (lf 6936723446222775697420) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16980353213) (lf 9002893916859104002108) (lf 16980353213) (lf 16980353213))) (node (node (lf 7674566190327676371080) (lf 14630469656) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 11363716799950966136882) (lf 8265123242996786741326) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 120410684874907) (lf 1062930883168043028) (lf 120410684874907) (lf 120410684874907)) (lf 3162411)) (node (node (lf 10537361555) (lf 783718697226567720) (lf 10537361555) (lf 10537361555)) (node (lf 68723570860077) (lf 107758515421232) (lf 68723570860077) (lf 68723570860077)) (node (lf 16443613413) (lf 7453367402570055188518) (lf 16443613413) (lf 16443613413)) (lf 3277145))) (node (node (node (lf 4630683653) (lf 1008885487810838544) (lf 4630683653) (lf 4630683653)) (node (lf 1368103) (lf 9150404811357684154414) (lf 1368103) (lf 1368103)) (node (lf 120410416439435) (lf 8707610875103090622472) (lf 120410416439435) (lf 120410416439435)) (node (lf 68727597867061) (lf 111057654333488) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 24740957921293) (lf 9150666003643397701648) (lf 24740957921293) (lf 24740957921293)) (node (lf 96218677297294) (lf 138550948364346) (lf 96218677297294) (lf 96218677297294)) (node (lf 6241820693) (lf 945832893065068556) (lf 6241820693) (lf 6241820693)) (node (lf 2040049) (lf 1098986069003403332) (lf 2040049) (lf 2040049))) (node (node (lf 14161207443) (lf 1008923970718318616) (lf 14161207443) (lf 14161207443)) (node (lf 35737953558581) (lf 9298276037806919712880) (lf 35737953558581) (lf 35737953558581)) (node (lf 12839366271999406669852) (lf 8707709960891962720276) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 3424565)) (node (node (lf 85835946946058649289785356) (lf 9150449844055423057960) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 138551351550138) (lf 882808887433527356) (lf 138551351550138) (lf 138551351550138)) (node (lf 62129454243881) (lf 9003074048749571244070) (lf 62129454243881) (lf 62129454243881)) (lf 3539297))) (node (node (node (lf 4765048839) (lf 7895963147455695224848) (lf 4765048839) (lf 4765048839)) (node (lf 1384489) (lf 7896161322331974303790) (lf 1384489) (lf 1384489)) (node (lf 114363102445710) (lf 1062924286098276360) (lf 114363102445710) (lf 114363102445710)) (node (lf 8121147479) (lf 7674674294856513683506) (lf 8121147479) (lf 8121147479))) (node (node (lf 5301739535) (lf 116553870049304) (lf 5301739535) (lf 5301739535)) (node (lf 62125695672337) (lf 123159127523406) (lf 62125695672337) (lf 62125695672337)) (node (lf 134705007206549) (lf 8707709956493916209164) (lf 134705007206549) (lf 134705007206549)) (lf 3211529)) (node (node (lf 83418980840616371656237060) (lf 1008892084880769052) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 66524816023577) (lf 828739303625916428) (lf 66524816023577) (lf 66524816023577)) (node (lf 778331) (lf 8707854076080038838292) (lf 778331) (lf 778331)) (lf 3195205)) (node (node (lf 121508719763613) (lf 1008901980485435436) (lf 121508719763613) (lf 121508719763613)) (node (lf 12953559201) (lf 1062958370959122502) (lf 12953559201) (lf 12953559201)) (node (lf 15772246187) (lf 7231970447087142141994) (lf 15772246187) (lf 15772246187)) (lf 3441009))) (node (node (node (lf 9740061023700435124228) (lf 8264925050528321617936) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 90068884478223274941366282) (lf 12885426228) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 123709085573265) (lf 8707800026287440527368) (lf 123709085573265) (lf 123709085573265)) (node (lf 68727732084845) (lf 882806689014251576) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 26939175837705) (lf 136347495333912) (lf 26939175837705) (lf 26939175837705)) (node (lf 133603213631667) (lf 131956025983066) (lf 133603213631667) (lf 133603213631667)) (node (lf 8120885333) (lf 8707610881700160389140) (lf 8120885333) (lf 8120885333)) (lf 3293461)) (node (node (lf 14429642887) (lf 8855301932278463594524) (lf 14429642887) (lf 14429642887)) (node (lf 103916399648923) (lf 909808494965243924) (lf 103916399648923) (lf 103916399648923)) (node (lf 1892581) (lf 945847186716229670) (lf 1892581) (lf 1892581)) (lf 3457359)) (node (node (lf 778255) (lf 954865381221548076) (lf 778255) (lf 778255)) (node (lf 15369674949) (lf 1062970465587028060) (lf 15369674949) (lf 15369674949)) (node (lf 138554371817700) (lf 936846584397054000) (lf 138554371817700) (lf 138554371817700)) (lf 3375485)))) (node (node (node (node (lf 1204357) (lf 16643981379) (lf 1204357) (lf 1204357)) (node (lf 12953329821) (lf 1117009263874179116) (lf 12953329821) (lf 12953329821)) (node (lf 114362498449544) (lf 666607518621007880) (lf 114362498449544) (lf 114362498449544)) (node (lf 1990771) (lf 103361072824368) (lf 1990771) (lf 1990771))) (node (node (lf 11476770955) (lf 116557896908816) (lf 11476770955) (lf 11476770955)) (node (lf 11068532865974057410602) (lf 9150449851752004452406) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 6241820755) (lf 9002758782482003574796) (lf 6241820755) (lf 6241820755)) (node (lf 139104127525053) (lf 9003002003250161090620) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 936836693155217544) (lf 16912449560) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 93696104730989123407855638) (lf 8265105231896812109908) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 120410617757850) (lf 6936804515414115024916) (lf 120410617757850) (lf 120410617757850)) (lf 3391789)) (node (node (lf 12550627475) (lf 954855485616783400) (lf 12550627475) (lf 12550627475)) (node (lf 68723839311925) (lf 120952655151152) (lf 68723839311925) (lf 68723839311925)) (node (lf 2007269) (lf 9002893904764476096550) (lf 2007269) (lf 2007269)) (lf 3490139))) (node (node (node (lf 13221568645) (lf 702640709660016656) (lf 13221568645) (lf 13221568645)) (node (lf 88859811120685952419553314) (lf 8855301942174068244526) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1053962173196812426) (lf 6936741458422261956616) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 112434676557187077582258228) (lf 1062963868517138480) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 9887652997285959254020) (lf 10469212184) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 62125695688749) (lf 119859653066816) (lf 62125695688749) (lf 62125695688749)) (node (lf 64327672045637) (lf 1098955282677366796) (lf 64327672045637) (lf 64327672045637)) (node (lf 1974465) (lf 1098992666073170000) (lf 1974465) (lf 1974465))) (node (node (lf 7748434236364146507923) (lf 1080987063388209176) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737953558569) (lf 74773166424072) (lf 35737953558569) (lf 35737953558569)) (node (lf 123709890977949) (lf 882786897804951572) (lf 123709890977949) (lf 123709890977949)) (lf 3391803)) (node (node (lf 85837127663781805736230924) (lf 117659019165736) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 532543) (lf 891820484734795844) (lf 532543) (lf 532543)) (node (lf 13282160193960349040680) (lf 990885382684278826) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3178857))) (node (node (node (lf 11208302727) (lf 9297915697060171284496) (lf 11208302727) (lf 11208302727)) (node (lf 57728185999399) (lf 9150548926545760272430) (lf 57728185999399) (lf 57728185999399)) (node (lf 53331750412305) (lf 6936804508817045258248) (lf 53331750412305) (lf 53331750412305)) (node (lf 8121131113) (lf 9002893911361545863218) (lf 8121131113) (lf 8121131113))) (node (node (lf 9731956871) (lf 138546786959384) (lf 9731956871) (lf 9731956871)) (node (lf 62126769446929) (lf 117661971955796) (lf 62126769446929) (lf 62126769446929)) (node (lf 1098999269653364884) (lf 882782499758440460) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3195149)) (node (node (lf 954848892909928580) (lf 7822203199355556839452) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 136901614297257) (lf 909804096918732812) (lf 136901614297257) (lf 136901614297257)) (node (lf 6510321745) (lf 9003074038853966594068) (lf 6510321745) (lf 6510321745)) (lf 3342661)) (node (node (lf 121508719730829) (lf 102258474123308) (lf 121508719730829) (lf 121508719730829)) (node (lf 614467) (lf 111057654505546) (lf 614467) (lf 614467)) (node (lf 62129722712109) (lf 8707709972986590625834) (lf 62129722712109) (lf 62129722712109)) (lf 3539313))) (node (node (node (lf 92918464454791) (lf 819734300642934800) (lf 92918464454791) (lf 92918464454791)) (node (lf 129205167055019) (lf 1116998268757737524) (lf 129205167055019) (lf 129205167055019)) (node (lf 1080987069898670224) (lf 1098953083654569992) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 68727329235005) (lf 936849884542795832) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 82208726765350394861289480) (lf 1080963973643681816) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 133053390676114) (lf 136354475212896) (lf 133053390676114) (lf 133053390676114)) (node (lf 8120885273) (lf 6936741465019331723284) (lf 8120885273) (lf 8120885273)) (lf 3490073)) (node (node (lf 1677910037) (lf 116558702215196) (lf 1677910037) (lf 1677910037)) (node (lf 103366643826842) (lf 81370840555540) (lf 103366643826842) (lf 103366643826842)) (node (lf 1925351) (lf 1098969576328527910) (lf 1925351) (lf 1925351)) (lf 3211601)) (node (node (lf 1319055) (lf 954868679756480556) (lf 1319055) (lf 1319055)) (node (lf 12027736550504854511682) (lf 1099008059235991647) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7584211023) (lf 1098976173398310960) (lf 7584211023) (lf 7584211023)) (lf 3539325)))) (node (node (node (node (lf 1204363) (lf 783705503086870544) (lf 1204363) (lf 1204363)) (node (lf 319523) (lf 1008926169741606956) (lf 319523) (lf 319523)) (node (lf 13960249480) (lf 6567788562548890320904) (lf 13960249480) (lf 13960249480)) (node (lf 16443662547) (lf 936856480001851440) (lf 16443662547) (lf 16443662547))) (node (node (lf 11476885643) (lf 136349106503696) (lf 11476885643) (lf 11476885643)) (node (lf 26941189349415) (lf 138550679928886) (lf 26941189349415) (lf 26941189349415)) (node (lf 51132995625029) (lf 7231889365801174908940) (lf 51132995625029) (lf 51132995625029)) (node (lf 974959) (lf 7674755369545411149892) (lf 974959) (lf 974959))) (node (node (lf 5570207763) (lf 1008919572671741976) (lf 5570207763) (lf 5570207763)) (node (lf 101717107859607) (lf 9298167936022699835476) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332555816989) (lf 828743702276407316) (lf 53332555816989) (lf 53332555816989)) (lf 3457327)) (node (node (lf 14698373275) (lf 8855220874082240544808) (lf 14698373275) (lf 14698373275)) (node (lf 33538661785629) (lf 129749620613168) (lf 33538661785629) (lf 33538661785629)) (node (lf 7986815079) (lf 9002947947960004640806) (lf 7986815079) (lf 7986815079)) (lf 3277149))) (node (node (node (lf 1220741) (lf 85771570872336) (lf 1220741) (lf 1220741)) (node (lf 100617059377319) (lf 116559910174766) (lf 100617059377319) (lf 100617059377319)) (node (lf 100949364644900102929432590) (lf 828737101985349640) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104664576213) (lf 1098993765584617520) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 702640716170477700) (lf 11274616856) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 35737416622097) (lf 138551351017536) (lf 35737416622097) (lf 35737416622097)) (node (lf 121510330785989) (lf 7231952416195958210572) (lf 121510330785989) (lf 121510330785989)) (node (lf 3187075) (lf 9003074078436385194076) (lf 3187075) (lf 3187075))) (node (node (lf 29139004497941) (lf 756690502258327580) (lf 29139004497941) (lf 29139004497941)) (node (lf 66524279136281) (lf 945830694914506760) (lf 66524279136281) (lf 66524279136281)) (node (lf 139103322218709) (lf 9002902902068126203924) (lf 139103322218709) (lf 139103322218709)) (lf 3375425)) (node (node (lf 103914386186381) (lf 138549740404776) (lf 103914386186381) (lf 103914386186381)) (node (lf 1581121) (lf 990899676537126980) (lf 1581121) (lf 1581121)) (node (lf 1925227) (lf 6936777505910978658346) (lf 1925227) (lf 1925227)) (lf 3342697))) (node (node (node (lf 11208417415) (lf 9664036880) (lf 11208417415) (lf 11208417415)) (node (lf 57728185999369) (lf 9298239972726016966702) (lf 57728185999369) (lf 57728185999369)) (node (lf 1513262256791076880) (lf 7231970428395444469768) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 13872496543863466164280) (lf 1098976173398753330) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 13892706443) (lf 954858784151683096) (lf 13892706443) (lf 13892706443)) (node (lf 91882494649641645356941328) (lf 136353669906516) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 1761367) (lf 8707800028486463782924) (lf 1761367) (lf 1761367)) (lf 3326221)) (node (node (lf 116558702747780) (lf 1008892084880834588) (lf 116558702747780) (lf 116558702747780)) (node (lf 136351858475176) (lf 76972794044428) (lf 136351858475176) (lf 136351858475176)) (node (lf 123709823778976) (lf 765703203097755686) (lf 123709823778976) (lf 123709823778976)) (lf 3260743)) (node (node (lf 8117414157133615939724) (lf 123151745187884) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1663171) (lf 990906273606893648) (lf 1663171) (lf 1663171)) (node (lf 13429734148749317144620) (lf 9002893906963499352106) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3309941))) (node (node (node (lf 11342585993) (lf 1134986279256490000) (lf 11342585993) (lf 11342585993)) (node (lf 128654538793098) (lf 14630469684) (lf 128654538793098) (lf 128654538793098)) (node (lf 102157552558725185994768402) (lf 6789068428839538032652) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 14020088513050675216444) (lf 8707854095871248138296) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 82209907429036952849055752) (lf 954868679756480536) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 33538661834773) (lf 8043735292514105196622) (lf 33538661834773) (lf 33538661834773)) (node (lf 8120967193) (lf 828743699055116308) (lf 8120967193) (lf 8120967193)) (lf 3359007)) (node (node (lf 1677893641) (lf 131951865233436) (lf 1677893641) (lf 1677893641)) (node (lf 35738222026805) (lf 1098969576328912934) (lf 35738222026805) (lf 35738222026805)) (node (lf 1089999768121016514) (lf 7674674288259443916838) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3342673)) (node (node (lf 87971266216078) (lf 1135012667535654956) (lf 87971266216078) (lf 87971266216078)) (node (lf 14430101703) (lf 630578717843881992) (lf 14430101703) (lf 14430101703)) (node (lf 62129856946281) (lf 909828284765110320) (lf 62129856946281) (lf 62129856946281)) (lf 3441023))))))
set_option maxRecDepth 524288 in
private def p24746 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a923fcc8050d491ed63fe86a48f67200c35247b18ffe1a92383c7f90d4915b63d9856c8e0b1ec42b647038f6a15b20f8c70503e11c0638181f08dff1c1c0f846cb8e0207c2364c6ff03e10146365805080231b2400846c58d8a0042360c6c100211af635e80108df3081c2a685590f4a1fcc37c818703661fc4335867f0f461fec39a830306d10ee602084cd07e50d9e1dc836686d30ee41b4436b87720daa284c54f0a1111062a984408877154c21d443f8aa610fa212c3d7084910a61eb842888470f5c211448187b212027dbc3db1f6d3e761318f9c9f470f6c7d14fa187c23e827afc2111ebd3dde2e48f769ea7188c7a94f3187be3cc2785c3d31e153cde1ef8f369e430f547904efb807e3bea1f9c3db07e510ce1ef843288630f7c218449387c2124a205c3dd081510d61ef8434886f0f7c21b449187c2124276ac3df1da93ed61ee8fb49f8f165c7aa44d1808213420aec12b02b93f1601783ea9f8705347e0cf6907d53efe2bc86448e671f943994fbd8c723eee1f58fb98eaa1f7a7d3c11d1f4d1bbe37787de9f6f16441f94fb580c616ac20540e181c2037401043eb87a60faa7d9cd0b1c2a069c6584fb1858e0b244474faf893612d42588d329f5b03641564f9d806a3e742b7822a9d4712a475146fd8e961bf27d5c4fd09f213bc49747e38fca1f8a7d4cc63180a069c60b4f678b323d9a75dcd511d56129c75d4fa787a600bc0a58f6907d538fe7148d11094e38fa7d2c41b083e110c2054fa380860fca7d0c12b09213e7e0198157003a02027cec05704950ba611182e89f370b0c51c448f87c204ac2474f99957a26041c18aac9f2f0f842474f958f7a1b463d086d09f27365c0168c969deb183c38dcef50e353e4606682a29f1f064c0ef4f8d8b9e028c1404f8b8c5e19fa7c4c21707a132762cb822c8dab1b547c14c9999323e1c64e8287199d3e1e76282831945326664c8ca9051632d276fc28f1dbd3e162c385b887cf0f4c1f34f8384420224138470f851a1c3a61ac18302fe31fa53bc58707d5299e130832704991b5677886d494c3298461f80f1194d298607980f5180123c667f817f187d23be61a817f19e9239647888e511de29841a78a6691df0ce419f8a7691cb23c447788e50676239a7c0c03f02a9324e12e825119253dfe6178c4f04a631d27becd6904b238927bdc62106f53de601683ec9eef088404882709eeb191c30f84d487db162c1f6470f8b16171c1e98221011200b4138870f07d91d563d087549ee7165c32246ef8f421bba7b8c03b044d3dbe01d822c9edb163c34986449ed70f4c0d48f0b1e463da63ab86f18e7a1bc27b3c043045524162d589049ecb17e41de82c3019a0a823e6c7f10fe61f321e4c3b704260e6c1e44f638bf23d862ed860c9ebf153422d85589ebb0f4c2c583e89eb7162433a85e2819308740644f59812209ba394c7eb0e51045e50485db15f1044608b81f702213d5e0bf8d029eab00fc1154f53826a124a18bc3bb062d3d46367874e9e9f13b427a890a9e530edc7944f4d80520fa27a5c3dd00ba03942054f49807608aa7a3c5f10042063c0ff489588b6115444a4f458e7e3d0e3fd871a836315342ac81b11e831e9479fc7f30df13cf677a876c9e77147c5034f398436032606c8114818b031400a80c89e6f026421a4f3587ba086c08a805d01b6102a799c0e508993cc604c84369e5f122c2894f2d8a9a084c79485591e571d1c3d5c7ad0f553ca610983ca9e4f00fc26e4f258c4604d417a41e381b2086c08641e183c207cc0f14f23860612f408e814c867b0d2c19e8a909e4316a402783fc8d9f1fb43674f1f8072055278ec03903a2055278dc6bf0e993c6634b85ec9e2f17142ef4f158cea1782789c3e90bc63c463a887c58fc21f12786c6750c751c3e786870e8d8f1b1c3ee863a9e1f05c419347638ec63c363f5874c9e17163401784bd07d93c260b884e89e0f03f43f887f30dc51bb63e486ec9e0b1d8c3f586d482bf07dc156415982be005c0ac4eff812e02fa2f2c3df1dfd17862f285630bc13c0e77e81549e0317142f14eff8b9e028c21a4ddf9b8a19646ef4efd824e04940ff4efb84c2089a77cc59304593bce2dc87099de61c223b0c7a10ec13bde352860f0ff23bd63fd87ca8eb31fac3b146bf8d7e1d62003c0070002168c11c4ef38fd61eda268c3db09a13bc63f5870e8f73171c2e28dd88f0f1b1c3c34009801200042d083fa8d871b0c3dc4eef8b7215a431a475b8d861d6a776c657196d3bae2cc822c89a3165426883f29dd31fac38447118fc21c42773c5a30b713b963d486e78fa61b9a2f8c16b02de00822f6c5f10ae217b2771c16d02d20082770c0d7004212342894a97819a0afc07e490580c6092a3f7c7350ff61fba325c3b7079101ee09482f480ef01dc03d80208c8f192c2b9864691e33b844828349066a23c2482cee1152e0ccc4824ee186860cbc1a088f89dbf0a4c1428dd6926713ec27c84ed12652a9e1c38aa69dbb181c3028e829db7188417a4ed983ea07e40ef4ed7922a2bdc27a8ae89dab06440ca84369da707dc0fd81de9da312dc24f8e7c85df15e4177824c9d9f064c1bb4ecd825200842be82f69cbb3b346fa86071cb93b3630286011be53b2e02d805f03fd3b2616082d710e53b1e1e984b307cd3b1614a829105163262761c213078d) (q (ReplayFast.packedGroup 6 0x195c25a8638a18f19b42f350c591220ad451c50c38b06180c2ef50c18b263dba85fc7c7016d42f601f8c9ca177022405b50b9803e056a85bc75507d142d6329835c87fb168402683fca16716847c250b1899242be095815aa15b186c31c50ab8c3e3e82854c035214f165c11550638bf2418a852c397078d428e398873ea14319ac340509f83ee1132827c603209e106a84ec5cd0bcd426e23b841ea133012c01480711ea20f9a84bc19f0a25425606a80d700413f567ea83caa127061c3358368a12314741fb4f5f87223d7a847c51d15e142362f884eaa11731740bf8d20a1130cfc0b190878ca20c6208bc11715e942168428e830cb63b02842c6570cba3a1a841c4f709fa2c5a7d7c5b31f5d1a0e2ed8682a10319a47f1413389fe3b5a097c133025e07fa83fc48509c941f610c85410abd40960c981fe8643038c81242ef85de0c8283dc5db0cd21474340507981ca113a83bcfb90c6940de0e38efc8e3340dc1f447158b9a09fa14cc5f9070209b414c87150e323d0c3a282a103ca192a83ac3ab203141ce109864aa0e3227c57b845b15f541be1078f651e861cfc1e5501b8e0e406a836d0091dcb3b9407d501f8422407a835c48509d1419e833819905e141a6025823aa0cf3c942895065827e08040d95063858618327f6cfed0365418657b852913011ea63b787a8a0bf04a4178505d82e213aa82dc5251009266e16a82cf1335293606780cd1499416607082aca0af039415650559e663e3481e5053833a1452828c01d02a93cb610185db015e3cb2827c06501f9413628a81fb0899412e1a990409fdb1bec39d4f5f830e19ac7f681b4900b176c167845b1ebe3d343d4869b100941262c383e88023012c2d18010a08f00e477f47f78fee19fa37cc5290df14116361856ca08708fc1545041847e0ab40fe8328a07f1214784503d81ca0aaa81dc0b320731b7c3ab50378b7240d6361874ea06700f47db40538066014c010503180a60202817c1fb022940b61cc90209f9b084c7e6502b8252056a064c07f019140a62cb82289fb709fc13d85cf1fb5409e01a8ef8a04b100c227502387fe1052810c64b036a1bec3a3501f8bee033c7964077831e064403b4f47817a3d1a1b5c18706d540760c7819100410dae1c8836a86430c8417a501b8f96183280cc19306f1404e2fc80cd0ee61db437587230f963d9480980fa8f8f1b7c3e350178bf60a8280ac2171f1d404e146860ca02300fc116500f805a02da806c0cd0bf23cb2805c39d0c95402629483f686d719ac1b550078c961a04802c7dd0e81400e05b85b90d861b5a7a6cf4d1ebd40067a186e09fff3b8c1944ffd81a610fa7fdc5291fa3081c22d82cf015e3d7c7e887a903d61b9c07d4ff988b60b5c7e6443d8bee10f27fbc01705e93fd62b982f49fe7192c7ea80fa9fe317e41608fd71fdf3ef43064fed8d021fde37e87f69fd701fc0884fe981b60452191c2ed06453f9e200857e9fcb015c1244fe39e9a0fda7f0c59304513f7e0ca85149fbb0624291850b8cd2142a7e8c2071fa13ec63358f630bf209b43e58f430e6a3ec41504fdb833e14527ecc14103653f5e102864a9fab1ba43a3429b8c960a6c38c87449fa700d41154fd19ebe3d040da4fcf81b20aaa7e6c64b1e573cac1fb443d819e10f27e5c7d10c1d3f2604c80c69f7b1d243eb4fb183d60daa7d7c5f70c1d3e961fb87ab0fa93e462fd82a29c7f3ebc71f4f87988612c46284f2381fa3c8c3074f6b8f0e1d4a7acc6690a113d3634087dd0f491c0e7af8ee501f901563aa870280a7014c02a81fe8023004438147b383e21eca796c0fb0c1a3c8e37587d69e2716347de4eef87fe13aa770c0cf01f93b1e5ff8c4f051a30ca761ccb31c8e0a346dc4a979dfe02fc06e82a694ef00d41134a6788ea1852402c7d10c19200e09a862305ed2006627858b18851ffe06a8ee087bf0f7c7d247fd94ce09223fdc3d31e251fce2c28eee8363081c0d847f1851e3e1a3f6c3b71e591fae1628fb08fcb00a453b47e1877a3e421f6c3d307d91f4e1e98f4c8f5b00bc7b547a18b923d623cbc02f1e450f2e1db83ca85430ef41504271844209c2139c22104e509be110826e88570f5c2154559841e2a5a1fbc54d0ab10f561ea83f687fb0f541fe431987760c6211dc21f047508de10f82368473087c11c423d843e08f2151c3bd0545109e1eb842685d7088c175474b876e3b0a1e3c3b7078d0f161db83c487870edc1e143e987a60fa223ec02f1d8d0f961e983e487f30f541fc43fb87aa0fea1ecc3d908f9120e1ec848288ff0f6423f450b8a9e142a21ec55308791bfe3a586fe8e931d2c3a447238e961c8a375c74b0dd507c63d681f08df71eb437d47718f5a1dc239ec7ad0f2d1ba63d686e88def1eb437b47278e7a1c9a36fc73d0dbd1b4e39e86d280231e84008477d8f421df236ec7a10db91f463e987d08edf1f4c3b7471f8fa61c7a38cc7d30e3101463f280508e5f1f9439747dd8fe61fc23cac7f30f291cde3f987368e5b1fcc39647178fe61c5a383c7fb0e0d1b263fd86c88f271fec3c9476d8ff61db239ac7fb0e691cc63fd87308f931f243ee479f8f921e7a3c7c7c90f1d1e763f0879c8ef31f843bc47678fc21d9a392c7e10e491b663f086d88f171fb43c547778fda1dda382c7eb0e091af63f586bc8f031fac3c046a59002) (ReplayFast.packedGroup 6 0xb8c72d52218a8211da90fc46b0229487616b885ea437486c16182c110b9486e4e482d710b148660eb80c49eff09747bf4837869e233205cc2d5106d02d605c8003016948560149214a42f0b2c16389aca42b01bc909cf510fa548462ed8abe944f289c46b84ff144536b66d6825118ed483e06c82a6a41b1d548ef520b857e2742904c0d9240f085408a5205812e030a901ca0f13da0e144fa520183e607ec08651ff871627b20cdc3792032066c06351fd8052012c8ca91b300dd47ee10a81d8a3f3168c8fbc5b70f6e1ef47748755000e0fa28fac61b05d7047417551f3a29a0fa24d8c9b1074a25028f8c03f044d47be10a810ca3db04741744ccb99960a4c7484dd19ba20a441418de29ba33a441438dd08fff07ec3ff47198b0e1c62806c2c32019404e16790129fe7083c7f947fb8b161fea31cc5850c7146862c491a0a3d700b41f44f0d86163c32895c583225545262c19148a103147484050f18bf243c2177c05f05dd407e22c901e85330b0414c4fb1871e3ec237cc38b0df147a625891d8a3cf162c1f249339f5624ca887c4a3221d3f162c38fc4a3cb00b41f54f018b163c02896c583225941be16b906e9ff70e947fd4ff984223fe27b1c2b71ec5477614691dca39705b48e54fd787323f5a893c259224d424e1c89092a01708148055009840e40227bcc3d31ef11f961e987e48f4308843d050ab899242aa8f1c4690641366e6f0829f1b3547861d783b503260dea8efc5870fa5477604485c704dd476e25983eaa3b316341f551d78a1a10da0abc03f02ad474e29d91d2862f194418b51d5812e024c15547a987ee1ea421f51d3890a4742060c01f002e042c0e680c0a3a3065428951cf8432157a8e6c1f903ea076a02ec05d03fd472e12283288883034c2fd8440a1c7085406b81fe9a9b12dc25e8d4c9653168c11c498981b607fa4b5c65321c525663ce8784917722ec0a1898891ff25644b58a71027e23fa4b5c1450282239a4acc8b512b2050c4b54933926624e449984f1165147262e780a30a7a10da8e3d0c10c2940b6103902c9faf0b347eb51c5819e11642fb843ea387025c14051c1840e06d2174c61b05d1443e08f910ea08f074482351bf85aa03f28dec6210c8946ee2cb826104553bae00a822c8087010c77550ed861243b28dcc263215146de7b3841aa36b1d443e285dca3673ba436651b18af615cc2f751af812e09fa283c49f0a0d46b62cc8f6ea357440c7c051a98cae18d276bc2210b063b5a7fac1291fea40428d3c24f1ecd46962ea85b4a34740d47c251a18ce618d28cfc3630e1d2c8e3188b22a33b15c4808470b853e1c2a8cdc01f02a946662668fa38b323e8a8cbc3eb207202da8c5d18b0e9d46562d1804b04b208e28c9d03907d146464c0851f15ed463e00a8280a31b01ac0584fb780823eda8c5c6c30b6945de2ca9176a31318848c3c12905ed46161338fd2a307165c8be5181802e32728bfc1a102a945f601a822ca2f742ec81c83eca10713fc84151798ae20a02363c6c70ea545de021822c8e4b1c943ab51758cda19128b9c62105ed45c622a8912a2cb0b5c8b2516f874223a2802d0050cf945b62cb8f6ea2d70db41d646ef8dde18ea80bc0d3202d45a67b48146a2cf1e2c3a751658bee083c22c8fcb9f960f2a362c6d90d893f2e7e58744a2c7401433f51618af617ba8afc12b092545760948f80a237186c08e83eb0e9a1d5c3a987290de2446a7a9c3e11ea5456e2c98fd2a2b3093c7f051578b2640428aac19f06f1454e2b083eaa00f19a480351518b8a44062c59100a29f0f948a6d0350b6d452e32e82570b71452612e90e4915322a445550c98b0a43228a3c3630501013e0278238a18f17f486346db8dda1b6a8a2c8ad07b1450e35a85eca283195c28045078a0e2b6289fc5cd0bdd44f62e685eaa27713fc56d513984fe15dc12451378b9e10da89ac08b016544ce04386bca26315140ca854aa25f15142a581950a2d44b62e2912b8c02177a213c08b0b8a109a1fdc5a1009a0fea7c1c5c7051a3e0a894c31b0495449e2d19068a24b16842dc512386360bd2392c6f102951c2e11c82db0e4a1c2a890c01f018d447e7b583eaa23b14347d0511b8f920bac3cb83910c751b26364873ea043081481051198246187424046498d22163c3245117801e0baa88ac5cb0bdd1fa63a487e8a2273e143de91118eaa0f92887c507090144362d18054a2173ba411c5109802e007c06151078b8e177a882c01b0185440e00b801f018144061f58f110bbd3c3625486191e1918e632c8638a1ff3e542db50fd856a0b2c51b50fb8b4216da389c7130dba42ea87cc02907d63d4403750f784be00a43ab874f0da61b0c038833f1f0943d639986caa1e7263c15f89928bcf15dc2f3415783aa055a878c2c320c61c6c3f04fa7897a3e9a877c04d00e143b632c8a84a1d715ec32250e9802600740ad50e7811202ca872c6030b6d411682285b89daf171c38241339dae2b94099890ca1c73b5c48684ff15c94386079889ca1bf09847aa4ed789be3b5c27984f7122143662c2830321b122b63c3875e915313dc27f88a8915722ac41984f5115942d685a85b8a1bb208c19d8826a1b705fc03850d98c36432286bc5ab00c6093286ac5cb1e61434e00d80c0a1a3110c2f250cf8b420f52866c50d1e61432e04580b6a193))) (q (ReplayFast.packedGroup 6 0x12427cdcf9b20c222441a48826a0c30d041a188329f372a1443c834f10413b2622d8aba910b221486e834f067e2202442c89110660ce444248a78c5e18c44534e779cee3b2456382bf14b93b267648f9a9cef22bc764889098df04ac26944d59006462426a4b2ba0c22bf2593cb2b164e39dc49b4b2789fe13dc5934c6d98da181c3018c6e98db31b43028c74a547007c17b522b83ea48aa483ce6b1a2e0c0c72648b591ce22d41d189068e5b1cb43a0508da516423294cc1f5253115f6094857c9ee72aec55c8455156115f62be909492cf162c90a457d8afa0bd21c1c96712c20e0c5364967872a0dfc4b346218c423dca04ac095012607fa944c0952511027e04f81fe924713cc491502f83e640ba4c3c3e107b6134a46cc987056a0b2c46c52a18fde428294fc4ff13890ace1598873059628e2159c2b50566224290fc0db00fe487a53fc51d14fd294627f8a50a53b13fc520527189fa2aca8e8c523156d47062ed8a869dbf00ec77f4e7789e624c26e5ce7705220a0c6e54e779b860a1c73448499dbe32623d3c20707ee1e9c3d287331e7e0c640f491c0908714ec8e84835906a0b2442440b98172210a458ce7724e1215e45882c9059e215a94dc33313c5212e425885e93af0a7c4e549499e9208ac01a8110928f25244a3838313ad25261ca837f12914a660fe8114908f211c40e486390c627f2243c48709d14a5e0fc8512a52b0ffc272529389fa2772948c4ff14113fb68498391030e3fb24ecc9cd058227da4e3c9d90582271a947c3a31295474624591d0819311cc064528d847e0d5c596528b87c20f74272415f847e057a944c1c1018d4a1e205806106554a16205841aa50713ec4664a219e824a0c46a84fb14414a0e27e84f911a13d064678f4114254a064ca8a0b05aa217a51ac4871e11266e4cd8a2490c7219c15f89d2908b211443149c5938a0ad451a4a2994520ad443c527f86822a1293ec09b04fd49ee57e8631150d18ce3198a84a4f313fc4de49a186920d3c4d0527780fe107a93aca0921e713fc46649c9910e0acc43649c5911a2676159886e930f207c159882690d70ad4514485d85960ad451948598a7a3f7a425c9f5057e272a423c8c3057e232a422c9f9057e273a362c6c5016d0ae62388614836f04fc0db42b1930e211415c82c5056221aa15cc85d05722162422c987108a211c159884a930f261c16382d1057627224c3d0f305960ad44ce494382e20caa0dbc3a3036d210e42189429163271416388b092a3261c4a88960930f04fc0a08a8a92a3050c4c34869856e0b3c434484392a20b1c4214e7793360b2473b527389fe2c6a4c2c4ff130949c64e182c7115d21264248834a4df0adc16788728ec31d8402748bb827e22ea936c1f30a2549ae48182cb106149a610a8988a41714fc26e4f2b82c60c5a360c6cf0d8127ee795874a93a31ccc18c4993911e486c432920b13f524fe49f89ad132627ec15c89d0a4cf232c46182c111a5499693282b7059a2362932c9030566238291fd22921f546ce77e81729e8313ec27f8a169b37366c3028dab053e379a4eac34106722752740c6790cea3a023d0c29f0f412cb60b883288b530b34443404f8b52013a1b7c13106dd268e8d99194932308141ce83c68f2b1e543a0493f935a264c4cc487da47e145241ac835134506de29490091e8206da424c9e1058e21f241ac991059e212205cc835059202e241ac835059e24fa4c7c853131e266443282bb13a10a9e7da8f4b054d2cae596893b09ea2caa931c877059e2a8a930c2cd059e222292fc2cd059e224292ec1d70769496e6c090850cae0a4c661525994ba0ad44574877a4b221dc4108335104521de19f834910ed49664428a85066620ca73bc855059e270a6c0ccc705263a1a551caa3150a299419f88ec95472a8c1a4833511ed2a8e55183331275223e44782cd059e0adc4354a379dba39e43018e76863f0c7c51b4c219b02316c1298c209b0309741288d80a4af2aec1598a4294bf297c15a88b0a4ab02640615253a0ba04ca6a9c02d0e31214e42982cf056e0b2442347eb9aa61fac16682cf109549461338a76a49f2b742ed8ae0935b26b416682b705922672494c92912762c8427d8b2ca49b067c1bd4a3793760b1455d49ad946e26b4159899ea497018c12452499ea201d218fc2c9059a269a02fc05f063d26fe2ed89bea48f012c90a5245818648d606e92348e13168c8ca87090b6d428e10590a29253491449b84f91251491627f84fd16352c8e3178b22a487355c1498c86a48307ec156523f833e06541d94853a47e214c1588870a47f0ad4163899ea42f20c415a88e0945b21f415a8a2c86df0dbc17b50fd859621f2447d0fd111e0acc4384a37858a0ac451b4d53a42e1fac4294d4589fe2a126a1cd451a8534de69b8d4d1aa9351630386051aa5350e6a286031a8548f620884ea8f6719440b187b2a1a7004c869498f931e0af416a88588ec31c343b08f20863f0c7c125498f908a0b0c4c7523b812a06fc06352398582272a851d08921460f1a91bc1d502b148d604b82a6a467075c26e499b9336219a4c9c99305820b4c4c7499393260af44e44a1b89ee286a918c5a30b6d48be1a189f490b7216c16b89d8a45b150c062522b83fa0432914cf9500dd489e01a807f044d48962d18718a4470b5c4334e5b88ee) (q (ReplayFast.packedGroup 6 0x12d424d8b6b223a2ef25e8cbf117a1433e5f88bc117e2000c5df85530aa2153432b84ad0a021e343bc845d218f181c5c7504983420312819c75307c92fc60018bf10b023e862a8854d0962195c1f291670a0110962a9854f08492e7e07a8b9e97ef1d4c3c78bc497e3000c2c08bf10962154c2a683e50e9e1ddc22e860517352fd6261911c968f153c2a68b4697d712945f54bf18b262fca5f5c3eb1ed62f6e2a785510c320f625bfc6190a9e15445bf4bd181e62e3a4acc54f0aa218642508bd112b20f625e8c54f0a9a19cc250852c975b02640104b7f89360f625bdc09700412d8e3028b8e95df153c2a884a50c322bbc1f64b478ce614b2577cf6b07b126de35f83f88eff15442a6817f093a140c0ae87810f111026456815c80072fd40018409168d120e3c7875e8007154c2a68b6309062eb40018b7b02fa1dfc3698ba101ea096c03949b381260264226448395de2d1c5fa84830eea2dfc35f878517a24bac2a9855113660ffc4db44238aa6153c2e28422978b05fc2814b7f849e2f141308b7e978b1dfc369800316f62bbc5a38ba5804e012c86d4b63a5ce117a577cbf50813120c3ba86bf08122f143c2840f17a11e162a98551219d120e2418bf48813000c5bd85530a9a11f43a7877708ba10245fa44978f1e140a212c08b084905762a78551023e11fa002c7590f35000e5fa8003178a00145ed815d0eea120e2a9854d08ba10263038ba082bb154c2a785510eb21e0421184250ad61714007808b17ee120c5b18beb098e40ca002c003178a46640018bc500820f6c2a7845317e210245fb800507e615cc5fa860102ba2b647d0849717d505765f885530a9a057456d8acf15ea125c8f1842f17d604ac010415da39e157c0ae926c800b10245fb878500091e762a9854f0aa215345768acd15c6157c1ff81f509cd00160018bc5098e001484b854f0a9a2bb435a8aee800b10240018bc5098e2fdc3ce878300091e762a9854d0eee11743c2c60117e9187602683f888132fc40018bc500820f6c2a785510b22172c1f98495098e2fac00483d90c2e15fc2049097000910262a7855108622b8c20484e4800b12540028bea8013154c2a7854d0f061e143bb879d08ba431c29640058a9e154423f83d92232046430b82f71749000e2a9854f0aa2153401f904916c62fd42c392e9168e2e84303845d0eea1ddc35f87590f021d3c1f48003000a00242128bd117b60f7402c8099004204ac0948beb174a187424152eb84ba2e82824c02d0aa615345d080f308be1ddc3a7904917e94ba697385530a9a117c3bb874f23be2fd2973c0f5174143de32e85bc8853171421450698b46012c3a690f71dd241a27fcc529073a3fe27e9cfd30ade3f924fdc21313f54b9611782aca5b30b2c96c5137814644da84fd09f0abd4b8e0fb844ea5c33b2c12646338c5a18ca96fcae114f618bc56f52dd81ba0aaa96dc203074a02bc0da52d9841e4b5e1cd864a9f2305440a980e081a7034c7c8467d8d3619f296ac5f708b218327eac20f1fa94b4e1ff92d19dde4b3e0fe844ea59b44d478284269fab3f5407e52cb85ae0f2a930c3ff08392b0e217845080eb0ffc83c407380ea00040394aa78b1a1e5c30d86ee94d739142558e28944b099c7b340578042038402b82ac91133f5407d485b90b62782430c86115860b5c1658a1490c3218444448af915e0b2c51248a3914629ac4ee837f13dd29ae1c9838114d5228e4fb8aa714e1218645182cd10c12b0e4fb9261158527f64fe925f158d43f687e8a75059e21e287ec2cd21f94af695e8e231c8a12f468545e78ade179a7f7c5430d311c863b88720829f3fbc1e24149829e00140a4523f809a180c2c1825d247d06b60d481ad1a01476e01391daa563161c8f5524b8b1647aa786c5891e190bbe09682ee9f630adc7d84f2b83a64ac219fc33f1e553ff62fd8ffca3d300a48f445ab8b56492a954c3ab1d9d413e300904e963b464457d49a193424aa458e8abca5530d341a888fca3234aa457a4af1a3222bc2964c65b0cba392258ec34b12292c6658c8b1ca5674acc25884b31a2134767b982c51a394b1e4a389f49f77195c7dd52c589f623f2961c52d25831e743a84fbb8b1a00bc25e8fbb0c794afe2c9822a9a3b34744dd52bda57a344425b8d02a57b12ec25c8e28a57711d408852b9840a39f295bc0d902194ad647e84f515693e967d2860ca3fb12fc7d14e7d9fde0f2a739cc3f1c0e09646b249a5917e269c19c89a49cdb47746de4d1d937211544d94d199fde192a638cadd15b6115456449bd853e30524d0c8bf134226f2635cd191a46129468e4c679c9612f46874c1584b247f2254c4a9097a129c73e44a99ce612a47364c1398ce304c60a84a51831319e63384bd094e31c2633cc6b0952319a959ce29096a340a958c03909860572957cd051a16340c2838d08a243005c89052498fa600a492452ad805e12f478950f382fa49926b5c04d009635aa830c62320c1420e6d9828d1c313b161448ec51b753ef68798a0c9f570e345524d499a92129469a4b19963213d449549239f7a192a1b4d0831f56248c49343178cd20624291850883d30c5c0f48368911713cc44552ab89fe2ae27ecc52b1fb14a86950836aa55313fc48952a78a6e3f7a952c0cf019a29228e8d1d1157d462627f8908a1bb0ffc82e5061826a) (ReplayFast.packedGroup 6 0x154c0f681e708c5129e0ce800308a60f1c35586b90142189c34e855303da079c2af84638a6600220cec4530142154c1e38bd112e9014e1e386ab0d72028400186270d3a154c0f3855115822c3448d839d08c61ad41a78053161100265588ad5121200245644199833a0662216c03117590f1e3c880a181420f6c21686b90d561ad42a880a1094e2b9c55a8aeb078e14cc1ef8ad6878f000c313869d03ce154422991cf121a25e41a7839d00a7014c80283c6894f0284358855115d1112610d83d0885b02843c640538006189c35081e70c021814029441d843a157a20bc48515b50f862bf842d0a290f7e27e890c87b715342a88ae481c7067c1bb40bf97d2129c5e14009873a0022029c3cb0fd2197a004c52b0fee3f62001c453017e002402983df07b6154c564800907b61aac35880030aa6038a1efc53320d607d42af43db80a6028622992d280a700242a880530d622ba2029c00300a618b400485510d562baa029c5530aa22b2c00480bf0eea114c0298533130e157c82681f303ee10b47978fe7089d014e2a88ad68013002400180a10ef2014a132c85902b1014e0508791017e1dd42a8854d08a6014c13283dd07fe100c2008b1709b21124226842d085e15fc3128129004200cc1ef426588a6028420a405381421e4405f85510a9a114c1f08265082e4b4458b848d0896113c217850f0a1a07dc02984dc84cb1e442a8854d07fe2b92050c791017e15442a6845307b622b413280a107fe100c58b848d07e2008421780df089902861ed85510a9a4b4458b848d07e2112c227842f014109962298791001202fc456800304ca0f6c2a8854d083a2d0c5f3877f07fe100c5bb8b17099a01042888513085e0662132c5530aa215342079079179a2f9c5ed87830eb61e2c1ea8f210a02166c5be865b1fca09945d548ad80061dd400488ac95c712d45bb49b380820fca456c4ad096a2fb41dc8b768333066401047c3896212b424d8bbf0a1a2ef23cec01523351e462a9854d159d11260fd84490a2d02fe3c685530a9e2b3405f92948ef7154c3bd40bf817e1e362a7855115c502fe2a9845300061ddc05f83ff0ef7153c56640bf817e1dec2af84bf08291dee0fa84ea817f1ac435584eb259e154c2a780bf15fd1de62588bc08eef15342a78aec8ecb067c28b40bf8aa6153c05f448b81b6113a22fc8ad07f111762c68bea81c72b543168ad2817f2c443168b128013000c0048b630c0216142a9854d0cae11743bd87770efa1e3c3e187bd0b6a16f42b3824f0bba19d47b390c7096a12b424a8bbf16d648dc5d7403d807602fa01bc4ad177d00263b2879100123e8c0018495006e12fc86387890f022f6c8608b5a806f000c24a803d081e00dc1ed85530a9e114c32b90c70f121e2c35f91430fb61e142638b5516da43645d1813501c62d1423140e38896113c04c80a181c6008201ec49507b61dd400184530cae431c3c4878117b600f426b8b5b2286010422f8bf10916100c200857f1e5e144409380a10041122e79b8510807b000c24a90c70f121afc3c2865707b61dd422984c7007a122c5aa403d87b600f420e845f091a1214231840313660082231c5530aa2153458586b1160d117e2a9854f21aa2c3c358909f162100263b2879100063e8c24a90c70f3a114c004841d1f461254001878d0ef2118c22f84c717062e5a22fc7890f022f6c3c687790aa6153422f8b3e8f3b3e8c24a8003097e431c3c4878d0f021de45ed8463172900263ba8003006e0fcc207849500121e745cf84bf2046450e35f87810f0a2f6c5e44b9f89062f2a3cec5530a9e1534229851909ae2e7c566879d15d92e7e2a985510a9a12145728acb0f3b4b8c2af40098eea00dc1f98495081e000c22983b9098e2e7c3ce8bf100122f6c5e484838f0a120c8634bf18b9614425cfd14317c92e0e1ed87750006154c2a884530a32122c2568ad724c22b22245c5530a9e154426b8b8315962b8c200848b209a172c2bf4b838aa6153c1ff8b45890a2b3222fc0f108bd1e465c18bef0eca000c2a8854d0cae12b428087890d7e1e145e78791081e2d123c8c0030aa215345c18bef095a195c28087650f121e045ed8be90f223e8c2638b790da605fc8d38b9f00e52e0e3b28775000615442a683b916f2195c25a85010f121e045f88fa28ecb2e0c3b244a5894a450e5ed87830f16431a8a0c02d084a1d8c1f44fa1a0222dba5c1c00316c716147d047658eea000c2298bc30eca2d4c5c784630ef61e7c5b1828f050a2ebc5c1913f0cda153c2a691570d2e2dac5df84bb0a59118e2a9854d0c0e03cc23147658eea44743b28b7f8bd61aa42f740918aa6153c04885c908551d962a9854f0a9a16fc2e585cd17722e0c048842b0eca1d6c3bb8785176e450406280e916fd4506587885922812c3e2a9854f0aa2153459283ff161d45062a9854d0bda17f422e511d8d56450a88cc5770bd5433e1848638800b108c0028b46a18f15442a69140a04715442a6878922812fc624a84bf17b62fa25e8c537239d1dd62cc877496ff431c23147758b261dd25b1c5530aa228148118a008eeb433c5f880030aa615345e18bd116fe1dd45b1845c96ff15c43ac878108462ee48668b7f17792f465f88b5317e22f0c001854d0aa62f4422f87750eb2108c5dc877b0f1e433c2b98bc10aa2153432b8501092a)))) (q (q (ReplayFast.packedGroup 6 0x1ef414f87551b9a47ac16f8cc688cb214c20885c308ca197432b8d7f1186367a232c5c310a6110430182db0b0e104430a8a5b0b4616dc23286dd89fa244a137c28704dd170e42984410c06296c16d85870b7a119424a84110966170c8b686030b0e16f43de87550dba47ac64846dd8b4600d438c802d02b6320a2e1c2db10a611043018a5b0b0e16f423284b1095612cc24a87b71dd23bc42088eb31b3e351c2d181571d260a441378de505be354c67044658f7a1d5442982db08c3161c1f2444187ba016401a802110a60b6c2c38a5b082211046ce85a308c2170c2dc87b70f7a3ba43aa8465012e378c14f800722da0fac2588eb88b87197432b8a3711863ae2230c853082211046ce85a307ba016401a802105b6161c30a8a5b0b6e1ef43aa8465012e48d42308de30cba0a7c73c8267133d11962c391eb19bd118652d8411088236741ee8059006a008430a8097246a378c14f899f14ba45b413386628883214c16d858714b6181c22084650b7a1ef43aa91eb08c23252232c65d0cae360c4618dae88c30f9423e8499095633bc6d08f2b1b4d1106429860707ba016401a802105b6161c52d85a30b6e1ef43aa91eb0882025c1f291f907d2125414f802f02b633e2220c5870b4616dc3de8755006a0f9423e849502b6321216dc8530822185452d840f05b63a8430384411bba0b7c66c80f3137601fc44e4441881e0b6c6ca829f10a6104475086070c2a296c1ee8035088233640799059133e01fc438444187ba016401a8021081e104430a9235133e099c4708e710302197469c8a5914b90b6e42984110c2a296c207805907ba180c16d8293050e110464f803522da494401086631bbe48d44e1807f24b1110620782df006a494465f865d15f60c5664e866285bf01641ee803116f509be14f85c71652002c13742db90a6296c3018583127e168c2db87bb0f8a1edc77884110c2a103c02c83f507ba00d4010808320b20b6c21680970f720c5489682df10e50c5674f87a11bb50b6e30185830b4616dc3dd87c50f6e3bc416d8cd5161a376c0518f171d3d0b6e04186030b06168c2db87bb0f8a44b416d80a30136334c43790e085b7180c2c185a30b6e1eec3e2912d0f7e1c9c3de877d0dba1edc77482db22550b7e14f826e85b7000c2e185c10b8e327c5c080f30bc21184059846505b60b7c05a844100020e743b9876f04761d2435283150e9524fe2c18411081e01641ee8d91006a008449f85bd0f761f148968d8f014635742e3912a927f197432b8d7d1b2e230e13390a890e700c402c83dd085a008404b8dd890a70f7401a90590822292c1ee8059006a008430a88530136025c437887310da0b3c4e5487385860adc42f486f80fe044c10d893e90a710445258d9b244e185446182cf10a6223c13386b9103e28dc437818109fe350c52c8872918718544c7921b04ce1ae44618a37139e060427f8d4313a6296685e866294970f7402c8035004210449138ec51496104452c83dd00b200d4010861519ba0ad40798ce3050e328404d82ad1485337620886151139296675a829319b9292e30a8097246a0264049888f0d72378444e82b514b2115c2268a4a9bc33ad41438de09d8b104430a8a0a9c9b0a4478a4a5b849e29da52bca5714b613d44714c6b83fa0ab2445c88b11192fc68ea80c297d700bc1f44be98b6e168c32b8d8497a300b45d6c5870b4647ca168c99513ea0b4442f4365a3aa031a138c365222e09c2028c0510d792eae71c84b11c3d2e8e103851f07ed1e4e3c981eb0a112e7e33d87cd0c1505267e081488fe30df464c87f11d892e5e8d191de8e271c4c7c14b9587fe11ac2454b839c9632dc1468dbc96fb168c8a54505a28a0ff224bc4c116f907a601281e8886744dc81e8432888b125c3af409d813a111421944e18a0a44da22fc04d09c2117c23f43fb88720fea5bec61f16c714342484b45847e0ab258bc5270fd92c4e0b190f5067d2c4677a8f64961f3dd43224b0d853e4772585c4b723c90ba628690aa846b1ca410f861b023a1c1435e823505d12c261718e4c960f12540ac92bc95ff0b5c22c8d188b1f163c2f541e582e23c3c195823f06c103fe10a81dc81f303e40f280fe95d30eec0b186fe95cf2444560d1711211261e0c485232041246e8e38110915b3dc40f14837809620962c390f890470e8440240538716014a405c27b013f026c04f44a9895231aa3fbd2df0c6649ea3f4c3a123fd1e3640580208ef31dd493f89148eeb0d0c1a788e88e63338c32c8ce68db746cc0ff46a1a07202c21c2c6a1141e0e144f646a187360e04557467da51613a40ff812b212918e62c585870b1a3b021efd1cf0a821ac41ef44efa49e280a1efc63907be2ba4278891487bf13bc1ef463992162b5c27b8ade8c5b27d441b8a0c8c4b41742d58b2c8c0300ac0d380b68b373bf4019815a8a1f082c107882e835b171c2f141ab835a31f40d58ca8894f25dc570852915b5118e1f28fb90c710f1e3e390ba8443088404486bc83db1b6c0a541e981de48fa0ced03b0fa5053e16685db0cfa053a050c823104a0b8c4104053866a0b8c335862f00a61cac18740538e621cd40f44009832a086429b81dc8007000c050877a80070f1c35c80a10006189c34e855303da079c355819d094e07cc231851300a612140044463878e028400186270d3a) (q (ReplayFast.packedGroup 6 0x352e0148de09a9316147734d33865605a42494797860647b2250c4bd0f2e3da48ec449f9a92127c6a584b71a65127e24f84a11a7535266a48d509dcb085c0c983a703b106e60dc8f029dc7018c01d8097240a031c085810308d6354c7da4ecf991e098c6014ec58cb63c4a75cc39d13f539de2c68e769d6f1b4c3d04eb5a35e15c47b74eb38c061c2a750d18105e920be8ed8f510f4120b6417882d09e620ca74fc01320a13a4e00982489d1f197438c4e79851a45ea3b5c6f10ed539de1818fa69c4319b431a4de580d602d26f1c56b0ff50526017814887cf00bc0a68f6907cd3786078819c99c318ec2b58f5a954f0c0c55347259e1600bc3924a1b99c2477a21ec5f708aa10f479e8a1a8d930edc06792d9041e1b226efc2c11a31376e10589109bb31de455e88fd069229ba6ebc8a10a3a2262579d08f15f9148655b851d157d146e28d8aed15f2148456d4ad99e9e243427d8ad68a372b64292851b15e52b66570851d15b1369e6d38af915da148c4be4da79b4e260c28e897a9b53245c28e890e9b4f147c2948af29b2b36545434da3842636426d0c57b0ae617aa368c70d0da21e826cfc5910bd53676009910489af04e426b4d9b941a2af41668afa84e3186c2c486750b8e18ec3ec8ef10e5209c26cbc59920211d9632b83e50ea61d3c3e486c30fe5067e0cf915506ee028c79287649b2b29fc54042c38e8a1f442fc845b1ff2418c161860e961302bc83648e39dd21b0c893831321691e56334852311c519c60c48b088cab084407d45d98a461e52161c5d90bb60b0c2fc8211019a15341de87470e7e1eac3748f4307ee03f407d8f65054619c401282590112168c383865520052c6679f92da926713dc877436986d224cc58c405d80c201726c8c2cd1a31363e05782cb1fe5361669c81da8147028c2e7827e932312148358539252d1e560c48f590f2a2642381c45b04221c0a240c11f090135fe020812b098e056a2dec60701ea01cc36987bf0b7716f42b085ba8f43009c86d401980321e826bec01920b110b600c842c87c300641f041998032066202bc01900ad357600c8f909aa700647a34d398032407203bc01900ed34d600c90949a63006477147ff80321ffa2f8c0190be1008600c80208aff00642bf4cf9a4de4962219d2dd08650146028874c99df00b41f349c38bf2270a4c3c39d130d338612a906896171634585450f8426143a66ec20f259533561318fd296e3000c5b84b9380062e4a5ddc00317752cf60018b3c97c3000c5f04bdf80062f7a5d4c00317512e260018b8896b3000c5ac4be380062f8a5e9c00317a52f760018bdc81c3006407047b387761eca0dbc201036d334e19c90a2854f40f41534cc78b16177214fc29f1bad32467a187e0990701ac07b471b8bf23d9438d8a1a9613148c832437f86fe0cbc5844bb380062eca5f4cee507ed2e062d9860e96f70dec1d64aff819e3f5253ac21308aa3e92532c20b06963f2a1a6c34d0b663f2a4e9c20f13a529762fb84550c19215610c854103b521461d39154909f215442784f310a11c2e143870a94b716dc1f28a598ace46d252bc21f0b4646943824a2f805e28ba525c45b10bd28be8b483ea91c7458c1e241ab83563eca360c21108b640322acc55920021f82333c2bf01a5199601488e28adb199c332856c80e31b040384a1b88b60b3c30649fd8a86136a1a8c34506a22a124f4c0d91689274e2fb8afe939f12c471049c38582183a4cfd04f0c1d266e3b28548836708140c481b2927f080c7f649318cc62a12494c58b0fa5248678d83ea91db162c14685df1e221f4a471d21300e12386108845b1f49230e1d38ece9163082403591be8aeb07dc2ba48af819e11642fb82d50b663c8a2bac281055500662ba8019045922ae072845090e70b1c162888690e314ac4be486f9376269c166899490cf0e4495048538a52081c7f14059a2b601623dec8b113351ee64ca82cb134d1e862bf85cd05551df64488855058a219a3aac95111720514476474b8d0a1a2c26e46dd8b9a3f3a302cfbd1411170e2b890ea881f103c3028339066629d21eec0991fbd05ae0b584e8862b280c9418a0880b3489c02c42db843a044a02cd251006a104402c826305b6170c36e8a3707ba0c5447243dd803e0f747ff46dd80b2104430a874b0b86098c16d80350eaa223c276822d055a15bc0fe8f4b09d2122436e88608eab016420886150e96170c13182db0eaa13b450d88d28eab05ac274848909da234c27e88608e9749443a4c03506291816476832f1205170e9288035062a104401a925100b2098c2e186b90c2a2c722e1c315146e1ae430a822d0b2e170c542860520962454931833313d118163028b2d14ae0b0c4554605950a21dc16188e3066628ba02cc03500b1170e51b865d210a196c3028eb689db27f4457925f244511962328d25096234c2232c4b3096a3a3a040c9b924f222fa02cc059010111068b69232881f299447b834115290b7e69d84ad1a690b6e22082db08ca214c30184110c2a296c16f89bb0b0e180c52d85bd0f7a1d541f284b10956126424a847d1eba103c03f85c323f20a743a4874b09f613b4418893108ae0ffc490474b8d622bd23a4c9290d7239da2e1d1831f2633c46d18f2b1b510b7e22082db10a6180c01a865d0cae29dc1338c9d0b0e296c6c28be923f2) (ReplayFast.packedGroup 6 0x30dc1428c02814305fc6968cf7137a349202bc373020e0b341c14019803202842078057049221241138229002a00fc2b882811dca1fac35783611bb2044a124cfe10033028402b82611f120bb420782610032044c0508f8900ae08fc2f440198032164c05082611f12098c20780570782455c1168285051e005438a838d0492236200cc0a1081e090c2bb86a9081e0284121859305b6458400c45778b260b6c6d0801885b707ec0fb915703b10ac635b82b081430284207805705b61adc2bb80b89073164c84e45779fc215dc35688568e6315bc1254577945e08a441a85970d661ef43178cd105263a7216dc0a100ae1fac20785770d5220f44d482db199a300c12e87b885b70a4c16d8c651d320974426457781423f8216dc2cb058e02bc4a040a1881e015c130826300860284089873110721adc35683d103ea1acc67c82db0aee0a4c6328e9901de196443b883b1d3915de2078261022608bc2bb42db85b6179c551883b8c420c9a41cc73100ae0bb2398c40f04c202840898057047e1cc435b86b324c51cc620780a1047e098408980570bd117be14980ef18c917a619986af11c9179e14782910e62339c1838a84814309842c9822d0026005c05086b70d5a0f4484e85e90bce07cc0fa81f70af60de415582f70ff9028602b80a105d90f0602b840f22ae164c11680150e2a09841c683c1045e3b3c640817d11b10f06141828f078220ec63d40a18b2608b400b915704c6015c11f885d107221ac14280a10bde1a9c44282cb015e25a2050c57b0b9a0bd41248c3706ea36fc07780a090d708fc8ab8593081e015c1178ecf190205f4435886f0bdd21ae8ab8c810b2608b400b857b0b9a0bd41ba8cb905f6028416588e69073455c021826304c2093c207883890bb08fc2c9915704c609842078283051e21741e0886b10df1a9c472486b8bde173463d8bfd02fa22d242ec593081e0e34427c5cd16fd20e665e8c571cc6345c07788928e630a4414787308aef093c6668ccf1d9e33242c1860312521d3c36190f68227044c148828f19890e361c68283051e326a207cf7100ae0984860840f1ede15c48d78dcb0aee3e244c986af056623647cd834f13c221aa2bbc0570189103e01d805717e10cce2078547059a0b3c440833310f1151e2a382cd24d5151e41382cf12050bb642e89c885b70b3c15b8839074a21d2089ccbd052639a202bc057022611d417682db0aee086c35689a9021a17b406a80d7227221221c6ccbd050a370a176cf7105b7044c23a805712a9092661b817d19ed044e02b81131ece25242d5856f1fca1062089c04324ed01e628b854680af015c03c811308ea09244d4824d03c60bb41498ccd05b6300a176cc651d320b6e12e886e8493015c03c811308ea0934074824f00fe098411f81e3008609246328e991cd23a342c38183249109261498ccd197a180c207411381b2015c08882db022600d41318059257e41e45338d1d199501e603c8109109d01e67b8803b00fe48241b24057851e0a441418057128a25bc1c68ca305da112410d824900f24804765424984c2092489c856f1dd50bb6148828f19c611d47a389ad180e098466283c1135e42f467386590cc60bb24d7c291051e33148798c84871b25bc4a2805708ea0a3c14185930bda17ac35685cd1e8e26b4900826106f2326c1e08107202247ea083c107056e0e324b7cf7100ae251423a895584c211247a74107820e25ba1c6ca31071a25524d5c1ff1a624b824a2c9451353098c53b494580ae11d4126828f0522213c67181e3180e097443780d90522015c427810d042a0a3c23a824d180e078c130804305220a3c1268cc50782338c12e80e919b2251424a87e50eae060c3698072928b056447f8c84909f010c7e786dd9dc6106a126c5930db9015e02b8cd5109e18541488283205e107c7b38261089209346e88de71b96181c1e0810712de08547d1921f20fa3dca126c111007640bc94c8057012e093487180c6832f31b40be8d42820f0e341bc8aa880af213c30a828f0522036402b8cdf05b6044c088826300b241e468e405781b200ec44582631f3a041c4a4857123aa015c7e78d312386065c0ff488b8086107a427c593129201fc86081108efb07ec0fb81dc858b417416282cb058e26ac4d784f313510b163be884f058a222a0e0c1cd038207fa41ec945058a0b1c41e45618052012c2b04a2f873e20d24d8c4b302fe476c5178757001a3ada2d4c5a91139224e0bf847d1ea201ca41ec83d074a224a4a2c9b107320e6c4a2456180de4854366856122150fee1fd85e4982b28e41678c148f731ee44264f598b423cda789d1e90cae3c4c3a746dd8dba17aa7a7d257059a0adc5194f47911e01fc4d64f378b0e47ca51cc04b0b460974014858714712b1e2c3914d23d528e638485b7056a48a2514c6ad0bd9044e10d81128aef0ac423a89ac849b46bc04b8577049a09ea4f0c34106924312420c09501850bb651c82b7158d0936010824d032e0bb41bb483b860a28a2415c1290041208633986791c352066415883b1042051440c483b8282050c41d482b905621ec09f88408dab1b5487349c7938e2782791c0a500413c863c785009e2b007c6be41ed805607b489a4f138d8616ea3ffc53b0ffd3bd61a982689dcf08548124de186da200a311c4ab0a0504d609a86232245))) (q (q (ReplayFast.packedGroup 6 0x1abc11685930c2a1ad413182ad03fa48f409943238af60a0216dc45715610a1e01e86b7007a1aa401e86af00320ebc1b6803d0d6a0df41438269045e08fc14f8a6705b60b2c16ec8fd25562af216dc89f1052221c6698882853f164c89f428784c221ac1ae42858836107c2348fb4809f0834413403d809e0a4c0218fcf007a1ae481e909a849b37341438e86807b013c149803d1f9e1c54126904305560a7c16d854706660a1216dc043003200fc85e8d5d03aa03844308333025620b47688818853f0a7c8b68662853f43f427682ab0782037414f8877217a0a142a3429f8076030a149c263055100f60278715049e0a4c82586ef04d21acc7e7822f053a006415581fb01ba00f435683b306f6010c8ae829e8527013c38a8019075a09348218fcf055643f40fd80dd06f600f4149866310ed0a4e7bd8ea0849b1bbc027c019081e013c1d3824d006a098c36e424d881e013c3598019074e1ab416d85e7042e412c38a81e3049a1ae41348241054a0a4a16dc5970b86463c11642939092010c16d8018849b103c00c804f074e179c0f180430d661ab410b871504c2415c92086dd002a00fc14081db0b8609341949221083d093641c824d05262214760424d99b633941268c08809f103c8258715053a0064021888f05ba09a401a884f045a1b7406c85810b2e0ea43598edf04d2093c9318d8106460d941498d831ce23a0c2d1802d07d61d343a78ee90d86013c2db8e75082228da1b2cc8d197e330c66285a30c0647da16ec263045e103c447804320961c5414e83651dbe0f3c85e86b3049e0a7e35c83bf24c60a7c41d849505ba0a4c7388c5d1d061f943ab86d302fe220216ec01906fa32fc6618c01198a161c3f286030eae1d3c39386c305ba4524530859f107a24dc45c88f70f4e14a452d43cf881e098c1b2888f079e198c76f888f081e412c38a8848879f103c15283cf003121269318848853f498c14f883a879f00fc1e78f0286cb078c01d8364911f103c1e68018910b36bc758824d18f12206077807290ff30d40c08bf890f300ec902487789da496c1e0c33506860f0236ec22d0ae23c54140440f8dba103a435cc6b06551b7600c80d9109e1b7443583ab23de179e2f38f6e90d71b7406c884f0e2a0064435803f007621bc134823f0d4e2394344884890df036413082ac90d71c5411685971f5a098411f83650cc6239492d8d9a90bb17c41b446dd81b21b74427c26305591b7606c8019076a010c8f792090dba3eb2254c49f182605f4254484d825e3e5a424d25b122a20f4149908a907b30d4600483b98fe0a4c69048399b5e0a4c64b471580321a342f642858e2a23bc0bf8285180120b665f82851b8920666e3828519811d5625984b5095e3aaa38acc7f050a33d2377c26105511b6e2c9913c8c672c9c16788a910590b6e16d81bb0db517be88480c302e6025216dc41f05b6106a2f4c2770afd179e2b891c28b532a1447584ff1511158625e84bb1d510f0644082cf15290e3678c84dc86e31ae423b432986460ca445282cf16410ca619482cf16462a2a194c8a710f50c8e319832311660b3c59743238c6218cc54782cf10fd0b6e1ff8476859b0dc40ff429f90320b3c124c9510eaa242a089c25d1e6d041e04d80e68143041c32e865b1d35015e377814c803300647b38f71045229dc2c9838c8033092414f805701423e2400c8269006a01fc7a3822d11b2165c2c986af02260ae42f382cc84930a7c02b80a11f1200641348249006a01fc4248113045a15c419185e8853f015c0508f8900323dbc860916d0ae209a403f82db111e23648d786a905721abc6e58f9b059a406414f42db80320284134807f00764912166c2cd0cc60aca166c2cd020f39ac32b8e668143015c00c8267008602841c68593045a00541248715020d092616d82ac8143010c133801900763dbc8608571014209248d7429f85960ad4518838f14750a3e133841e850748048fd42499f5a481202bc05700320a0c14f824904d21adc1e8803503ea1acc11683290b26498c089424980860064133838d0782041e1478249020e20f41428dd5049a373a1e0c6ad0d6e20e21c6c0190b52213c1c6883d05263a641268e8c853f01fc0f184490d6e086c356920106a604342f680d5109209ec13f8377052315c42bd8ff704590a0e14880c48143006414183c10ac202841268dd5050e3a62148c24f003203a403f80431ede43047d68571235e0a0c1e08561053e0282141c283052235846f38c3b049a37722b0cc65050e30da14fc04b0ac2259c14f40a19b9e0a1c74640578032015c050803504ce08b42b88593018a212408985e905da0c8e1568d7d03fa026c19182808143015c12782ed1076010c00c829d109a16a41c6884f014217bc41e484f98ca0a4c60140a1814215840128cc8909b00ec54b483b90760bb241ecccd049a3322147c283051e32246508bfd049a327a41dc0190552164c42747eb8c2617aa050c04b0ac201bc4d18e8a80af015c53380a11e9d16a6148828f180e338c64a8cd9049b305415b8a38814300647d64057803201fc0748593218208b40889201002e11d46d085eb049a17341bc82f700ae041c12485cd22ae010c0509264881f16a416582cf15750f066ad82871b190e3664782931b190e0e04b837704f50b361a7929e8493356c1428c8e820f) (ReplayFast.packedGroup 6 0xa4e77e815a850f0a1c24f84bb0525267635886ab0c8d263e358836092e713d4527496f93be351446249678af610c24aad1d70af62d8a4a8cd0d1c920c0c6f9412d826204b40ff494999fe382c1818de8928f21dc6d84945895612cc685492b8b96367a45acd37125622d248dc5710869115e22b891a91834af42868e3e912b2304017802d18f91b562e386d488af225444e845715a125063208662926f00649404345868a242a22dc8291226116c488492b9a6e353425c8ebc9187038c35688c30a91249681e8f8d1155246e44d8acf08b22bd2481ca0b1496282247bc6b911df00643024337866e2692476cadb112e116c56e48e794d612c42568e2291b34b2470386571c152306655802b1a0522e64bf897508aa25f245aceaf09763a9a459cadf136a16cc56e48a989ee2b5a278c56f22310a7e14f8ad915ca13c448842d180320b42453c58723160faa37cca0f1412276c4a686f913d91b262a986c8914b0e646c74271860209c22dec25d0b790b0e16b82c288830744220488fa382276a442c0192059220e00c8ec28fe30e044a344ed89da1fc2250c02f094121fe25e8aa690ef00b473c487580323d82439c01921850a5e00c829685b3006416c44378a1a12fc2b88437003e15cc248486d86da15cc2b892a305010f2600c83c890d7160c52b44638b1a118a0cec02903390b3e1678f2c90d3171c476486187762c4a0a7c39b029d215e2fb8a748ab311a496942bf857e1562389c28d0e25213e12f90f68e13096438447558eaa115c8c48ad28eab20a427f889e832f12ac0cb42df8eaa0b7a0cbc4b1032d0cf626c84dd0a76124a19bc33d066d21266988326894700fc766429389460a4c752483d86922b1241dc343068224aa254c4a912290cde47e833711e51c2e02585a30e1520e66108e728cbf18bc32f44e98be213a241ac20d11f90a1e75d82871d46127a418c555094e14942938982905b216450f47f18fe24a3c4ff4827817602f4010481f876a3b9c1d7481b82de00f240cc3b51bf11fc61cb839512a51ef64668a0509ea282223aca6708ea3f82350c02d0d4233ba1c0c381073225923dcc0bb017a34c401081ff02620caa3d3c925124e1474496476585ea4782398c17102651c9677e812f09b11c5611482270ade3a4a377c40700411b761b7832a8c670ed470c45ef9c2e310412c8d668afb1fc400c908319310e161c28aa5071e2afa2b0c54309b911d623a807f1235151e8eb8e3e89db0e4c1cf83a112e512a648b88fb00a623ca1e7cdb519560a3471343a9a1fe01ca1b8c5870b06389a18fc0191d8d0bbe0a882cd9a6a47ba165c01917050b2600c8db11c120a3465342b7950a23a427f8a8085672b6c3f68ab2856306040c18c0c84f721fc41e424d897a1c92123c17f121509160e883ce832f1d546a84095a532025205cc2cd101500f605d8d52803300f4164819700321abc05c8019007a3d1c1ac874880330b2401e8019032f0ac44c7401980321aa400c80b9007a1ab47a3401980321adc35a82b2803302e403e82cb059200f47a38197048e33e415b82450c5e0d2400c91831b01006600c827b22da093213dceff012e0e9c13d42ed8b0e12c43b242cba04e02e2159c2c9007a0aca164d22701710ade92880b8812b025406342b385660ada163c04308350ad602e840a817302e435b803d056a0bb2159c2b309fe236215bc9c50596267215ac0b914ce02e486092ba84fb09ec13e80150ae208b205cc03d01720ad416782b710d90ad644e82b51485065e52f82cf056e21d205cc03d01721acc1638197007a04442399191056e4a7446d42c7948a0adc57d4247a42e0b3c15b881e848b21a4516419781720b1c0cb86b900761acc06280c3042e02540b88632832f0b1c05c803d0032086c359803b22da46b47b88f6f218248ec1a98ef5048e15c435c86ad048a46bc16483a70176075c0e88d3104861ff440181971226136c25492731641065e01e82b7032e236a164d23b018e0ecc04a82ef06f50b1e8d6803b058e02e406280c3042e006c2f7841f08360ffc1b842c78172086c00c803b007a48ec7b88f6f0ade4b841e68268858b08540ed4197832e28da125c03f0af9090e085810303fd02e67a7803d858a1adc16286ad058a1acc2f682c5049602e401e80191f9e0aac42b82430f7a07f441a83490c5e0f34193862104990b1605c8fcf0ac1092e05c803d0452089c2b7801304960aa2121c243058e0b2441840b9807a29dc05c429f95b22b6a05cc2c50d6e0b1435982c509da078c14f803d00321ef41d4831f10ae02e436e82c70592151c41846dd8172215c1218547a3e220d4114862f027e165c921431f874e0c7a1d4c3a9063f089c114801522f10b1601e831f0d5e151c36e80590d6a0b1414f8a67063d1b767ce803524820ab47d681f72061151e2a38561807a21cc3dc454789da0c7c354801901b247bc1da44ed807a3dc2207c2270452004c398429f80321a3414f431f807a0c7a1e7d1211e3d090e40d82cf118100f601e86b704850f0679284e4848700f400c82430d520eba153c5611d7d0a4e25c849e850f127c25e8eba84870a1c1498287055208fc15581fb06f63c9402182870552090c15581fd09d20a9c20d43658a52256a194c32912160cce89d8ade86530ca427e84f912210ca648a84fb15ed0a1e143803d006a)) (q (ReplayFast.packedGroup 6 0xec634183b0949300e40ad4a379e124a1a4fccc6304a2362a4c6cdd711351c9669587251d2d25b653789fb150122f65408a7b0a4a2a1a438c2a5020d1c2e128870a8cb30064438426f84a609ba12bc2570cb110b6869842c84e30a2c1384279874e405206ec0dd04f108d618182348f7308543dc470b8c061c2a0dcc1f30371044e0148112873f0e7c1d088bd131925767118d0b094237c2483c5f7149123fe00c8a368b93340c67e8ce919e6341468683d30b1a17248ef42f593ba25741d28a8c82a3054c0a8802082630bd409882f2918b2a1494988c490f721ec1cf839513f121ee4a7839312d90e061c092c6900b27d490e8a0a8b37166c71441cf839e03923a5cec9110d080e8ab8fe10bda1ab4101429b80323d02101c5d3182a010c14d82030536164c11680170bda44f460a8da1100a1aac3a5480591ca0d7417a890706ea3e6445187f10c6223fa3a5c593227a010c06285ed0e9609841548993100a0dd425d92b311452016518868b1c7e06ac4bb474b8e962cb41b4474b847e264c182429b8bda010c3a5420390b64acc42d895d13ba21ec538880504060e6414d485b8032216a618c3610025305686091571829308611f8b2c982b17b434581e0893f38fc451849e8cb319646a44c0f819a2182182c305181d304e6fc8e0b060237a247fc8ff1a450c166098d11060a386a609c30706123402607cdf91c160c2c67f412d825a0bc24e4c9c915753026399833e832347444b440a5832202924cdc99b0761301e12c8ce886df0dbc0ed4c0382fe2ffa5feceed1965273e70b86571c35262e5428a7d09ee23a24c2c587222522ee09f8985117522f645e898a8b37126c4e741d98b360762216d10308591aee1e686ba95a32b4455c4bf989a62dfc2494b9798e609446d24b839eae310a5bfcc6f09b922f627f88bc9527094c12e8c3092cb2a4c4b24b639a260c046a847258606395219ec72506792cbe40184da96473d2c1564b219882385c6b3825913d92c4e26e84d302563e02584c49502b21192455d03d226e22aa2bcc5791ea634ca166d201059a47ea093cf1f024b46ac0928127048526f667b8d251a5a30444de8cea95a329041608af4958b00fc81549ed9c2e310470689ed1acd2aa68ae8f81024a0caa553cc0d188630f42508c50954b0cac1ae4aa383f607dc0ec4aa1883e111c20d4a3d8bee28f2166c15102a60b3254bc5ab08350aae70a8d8918c23a246e989bd1d29038607082aa952b29d40ad8d3102520caa4b2c98307162592549c3a307122aba547d1d90b1a41da545c1c9037a07fa544c94314623c2253ac015217129b6201844708863c8a535d01920bd299e698832a94c300748944a5f8bee2c0a52dd15520c20dd2518ca3120c1296686e847694634554401495b950e256c1c88a688b93088c2e4910c92c32584547839114d907160e28840940b28142ef43359c1228c46fd409b866a026c1a1832f15410cd604d8a93066a2b121c0c3811f5625a252bc019194d293e44d80af12f921c61088b08906320c44388af8867703bc966409b950a29c419d8a6280bb01740ff809b004102e693e80b8909700644254a4b9d023a1c33b8e7e9487038c2a24a3b9c3638643398e14947300646878cf3051a31f251bcca71b620a246fc4a31987e329c4348db0945f00b48804a2d8b8e4402502cf1107d128060fb8d5d03b527860f090bd0d3126862b9822c870b0e14901493987d2296479b48f984d2004a478c9091ffa236a457c9111b521fb2456c2b707260b72453cab909fe23f2419c3a107262afa321c63f0c8615fa341d24d0a91004e00986b11ece1a0c009841f114e11cc2338832914f11c420f483390be2334506899514160d14500468380261ac43414817922620a422c8908902b0ac4478480592ee02bc44b46839ece004c35c8019083e11c44d08e0723e223c448a89130b6622fa157c12d05e909e613c82ae8c7b3f344fa4637a32a1896906870c8aaf162c92340e581ca0aba036c02900d9102e2ed893c86a3484455d434580d6082445743318ea6195c790427b8c7a159431b4177a5aa3cf48e240a180324b5a028c20b0795004e2ab8605002600642ab80a11229008e31587048027004c2ab80230d6e2682011c0190142006400984750bfa155c54286831ece089c7b8822923e2106c20f80230b0209ec1fa845308d22bdc44f8ad3102e205410684fb00d602ac0678c5b01fa316460786e5114e0fac0bb813d0b460142009c5570c0a155c00c8013150a028681488d88027004c2ab8b1c80271a0c2ab80a113420d441a38331127223e47b382270452004c2b7841b083e102c41983450d5a24f2205c8ad08d618942054345874240a4402905b0a3227841a240a18d06155c5028f671ee240a411491f1122a164c2d990851cde330c7428d1f1cee0a541468e51014221b46e44a05803247c447849ed8b462e5a03ac46b00e91a0e0408557a052198a0a7c0191e521d043ee839b029e155c34146118032176c30849e19ece3c9c11349bf81b249f2098c13106f126ee09682f685bf26fc4dd4197832e0b7a4e4c88708b22ac24e2c033039206f481849af828a050c45b49ad89da29bc4ad839d150d073e89b8f328387073c0e181fe8397072c0df81fe934b236454249a38ade3efa25dcd011c360c0c6f5449f9a02383470d84a11bd5) (ReplayFast.packedGroup 6 0x38e01d822d0ae615c407180ff1daa063c0ca819309220ab413e816d050e228c28340e381d2031c4d68097055611942534079833e0254130807908e600ec9448243045a15cc7d1810b0206152c2a281a1017617c4698884d055e038c156827d093e05b623a80e90032276444989c72406050c4de407988e6067c13080951f5a00ec1168571235e4a2412185730216040c353835d151234c40b687b9109a026403c4095812a067c8d6828e812b02540cf91ad09ba067c04a831d1ede15cc2b891ad0076098436e86b30d720ca236ec10b02060ed440f83af034202ec2f88d31109a0d741578287212e3cc426c92af12ba2a9c35887a689b311d44e64095863a067c7b785730076075c92e83b304360d4c04a8103055e031c04b924d08e6152218ec19f235a0a3c0cf8f6f0ae209847d691af0ae600ec35383cd06ba0c740fc86dc863b090c18e8d3101762dea1c6c6771042392a123ce430cea39120cfc043048e1374123838d059a1254130824f01d213640cf899b115a0d4c35c86ad1e4a230c4b2895a915b067c074824f048e1254130838d13360b344d6920b0d4e22b4302419f848e0e34166811108a6098400c8fad16120d4c35c86ad033e1be2584c2610d05224e00c847524cd1a0e23a8fad0a1f00644fa923914150e3612384750a1e010c1c6450f80862c241238683049e0cb41e6811124020b1442a85430a320df4229847501d2143c7138d0f1126313a287c11713f6143a584c2470d06480442a801916121acc3024b09848e1a0c00c811124020b1428c885506fa114c1968ad193ea27ec504468380861a0a510c025005630324fbc5890b063922341c3cd022211cc61b86828d7711ac9424683848e137423a86ba8523168c11d4247a40211d414891fb058a3c641488215256e04447d186831dca1acc13e824708e62882123c01914720c7c95982468d0704442399201052204447d182c5042a4adc28c8453065a301c90082c50a3247ec1be811108a611d400c8a030d062b42148c475052228a44fb4291985e48ac90089f704361acc1a981e30d72043462b927d0522202a4fbcc2f1f460984127847501d22c2435389f693b300644ec4b09985e3e8c130824f08ea03a462f89f7935a2c244cd89cd803227dc50a8fad0582273262fc6ab0651315e2be8a20985f30bc3598c378d4e0ed2617c111185711cc1944c07a5660aca551ca81117a29ce7e68a6e948709847b84953a552290a405c377101504b6096807b0af609fc1bc46bb8d1e1aea295cd0d180e3032214c08b085109c66dc8e491be638947238d0d097a09c2283ce131c2a38342838e0e8a4f14ac293852512a527664ec8a1493db1a6414389dc93430bc4179801713410e0e8d783830af60aba295ca230a56253a153c2a71a9d27ae63a8253185d257e6158c4e904b18e44128eaf0b123ab2412c58313d51c2e4af870b13da43e4412858b1d3127b66118c63186e31942d18eb28e171c2c74649eb8b0a3ac24cdcc411ace012c4afce0d1882209470b49019c8e31d41288daa915f31444128e48911b16242f18f111e151c2e7458c5f1b0e1c2c6e74365950e0d9454048858a3e22123f8c57317f1067e356819f0a910e263f889eb0712252a396ca7313be0e644af46c78b1a1b1a287c35113e902e62b9857101721d92203c58523510f7657b8faf159d04c6157927d02610ec62aa8af0809f143c027820911190ad67148db51bda09c471342859ac635d46bb82711ab1041e70a8e451c8637c41388db680bb1aa415a89ef020e017435b83b50d5e0d7420388af0c2a11c4170837d02720cb442582dd056e143c186872d078501764f78615020e0ad435b847108d20ec45bf84d30d5e0d741ee83b502a606ec0e3805d0822494a02ec41b050a138c02e91e087bb1adc08382b508e211a41d88b131fbe17948f043b1898607541d885e513350ad615a89ef0c290ad635b8407056a134c1ee8f250d5e04d41278471020e099c58988af1096181415b89ed05b90f7635786b706ba101c15a8469020e134c1338b1304c200fc4a1832b050a3b641ee8d30856b041c48086b7080e1abc1ae84c31e1211a4133841b202245742b781bd03920ad2480c6b7080e041c26184690d5e0d74133901104c2106c2b78a36915f35745a248419896390c7118cb110d236da203c6af06c1041e4f786150d52136426e86b71202041c357835d06c2315c0b8803b1081041e26e8471120215244f786af09b21adc234835d06c2315c0b8905d247a101c08381e5047e2d141548de11545041e2a48453065a31840e181071096181416e831f147205fc4574c6186c2093c4258605056e0b7413089ed8726273c4f64c5788d2099c14249018d5e13642388485026515e612c8e48809f143c0278900850b106c7a982850af24a1a615cc33188231441388c3c972f2e5c12e8253185513a600f848909d10f0682e83c090c7006443149ef9fc2099c3424841818a0734420468598ae1a1462b86a713de315c346820298bb35ac87c4c5ba2ae137262ccc7d196e0c0c6524c5793de17b2027c211009d29268848a489877342c6f883031c8927be309841e8f4f05fc3d341c5818a00e40e249dd93ce285c50c89dd00a627ba1c3c387155d30d63178a0e92bb25747224c1584b235ba596cbff04b2322a546ce1f0966341a341c9fb2589))))) (q (q (q (ReplayFast.packedGroup 6 0xe34123410790f2041a0e2cfb1147d041e06280390186026488481c5217a43040e881d30d3240442b980431492134c08386b90d62406495382f722be05c41ae88e50a922abc54f8a8706fe2afa083c1d3008642f452484d30072030c04c81c52182074480885731ee2041c3318fdf04ce457c271841a820f010c85e84d3092a1a648088573026605c424284e300f60dcc083860500320e1c20d82670b6f37ac70d82fd1bf10e1e3f48386820f1a644b78d950032041a2c7c74d11c61d3a2bfc1d30d31044e014811285f3304c17c8307000d15265258e6b1cca19cc734454584b23bcc893453f8d5620b2293c02d232d141e0178fc289d329cc54044899bda340c1818e2888cb083c1e187470dd203ec0678ad5159e147456644559e2e022c85f4373832629ac1b9441980120d821e7c3bb076e278a1dcc5f708aa368a06ec0dd0afd0e7e18d840e8723060c32e85bc8717198c8764389a24a24cc1fe41ad853a028a003c0431cae0e2465d90c11ee2398431c824f1cbe0e2c62a82631bee35ec00c86030b462eb42db87b70f763bc477487c5000e09bc78b829d03590e2e0218e57071232ec8608e610722397a1c4c0431cae00b41c48e531cbe0e7c62a825f0716477c68a875702fa1b4c4408df6873f397c0218e57005a29dc8138263049e37dc7308d7b0c062eb21c5c0431cae455c1c58e608713010c1c492511fc201fc34243898712398472f925118aa0e46014838b822637da1c4c0431cad0e0e0d089b08227180c2c180190226159c50241ad9cb2028c6e040b781121c4436c87c51f0602dc1c881ac87032a4c6d64377803226521bac08b1e021f1c807436f8836110c20f434f8e423ff219ec90b067a20ec41e433d950a0d3c538404f81f61954027432389d21bba18ec74b1571007600b801d2212361217ac2f522120bda17ac36f03c10bbe23a8fcf0a1d0b7e96083ea8583382465389471bf50ad640d8ed8855f09b4534407f80fe0022155c5730ade298489142a79e4a425c833405d88ea017214dce0519fe329c6fd8de90f5a382a02bc61b023a015a143c2d306960f2a142c46725a509fe53b801284e3172c2c7424b9fd629dc088412783a6049a087d227021d06e608181b90485011635986470089092617882f3003e0c8a122c4c3215d077e0169193201d06f616089231385063e0c78ddb1571063e109883482e72ae44888341150105b69138fe8826f04bc24b4131860647d2020c041189904b616f899481c7319c71340b99efe2402030c9f904ba094c611404182fe3432010c1d1024d00260048021083d00266cb8008804300240968021017201040de82152456438c01f822d0cfa038a020c12d00420854020806081730104010812d008a00246bf86a70d6202e426683b9225e29d4235891a81730854030d20103bd010602286a7008204b400481bb042a008495b804506ae1acc01f822d245615bc05c90e3025605ac35d4041825a002410a8021256e011435980410d4e01841f9902b02b615c48f0927d206d018602082ee804304b410a80090072040c0dc80bb1dfa090c01080611b2e106a096c00902b23a7c6cb803f1f0208b427480e38ade1aea022c045022200248ab8c2b08a6011400480e308e604b410d83530d5a078c086920124560b34125880b06ee15f437c412d81c60114004835d04c20b3455440ff8a7e1a62071c0450012480491580e3001200fc116857104c21e7407f8fad04fd03fe0048d97008a093c07f866d0d56181400c888305960bb41e740ffa2ba365c1d9924d08e6152458940e3a1c647bc06a8150808b01140048d97051d011609880090072093c23a80e90206042c09381b903fe3bf405d8d310be2056c413835d01c612540228ecb0d721ab415685ed070604b46cb822d0336160438580ff0032257c62e82b48263091400440e380c205ca04bcacf202e290204ac4ff022d01e657e85db15f500260cf90c1012a067c01d8261049e002403c821b0d660d4c35c86ad1f5a010c116856f0ae215cc8d7813106ea025c8179299022a34d409b84891e6a106204bc49501d2038c07f8019012d03fe513896f071623244f884ff13e5038e0818453092a03a44cd801901fe1be204bc2b504e20a1441b895e80f3222c0048095033e00ec130824f0206042c04b8043045a15c403c8573092a03a490780e3133626b407fc0bb018f031c26e40e388ea143a063c1c10be20cf204bc4530012125404a819f00760984127832d01d21a6429f8fad0a32150c0219289018e025c1bc80e30702266a071c47501d2006444989c7071200644de813f129627ec4a74009812a067c130824f00121acc1a980e300860a3a071c21b1f5a1ab435c803b01d23e8c11685710ae646bc098837502da038c07f8d391daa063c0ca804509220a1c4f6801913360ad49578107115e0c2c45e40e386ea1ab435c80e901c64af44cd89dd073e0bd2071c0190536231429380e30e4905b6898854b048602ec42e40e388ea22d414382a714b628c4301824916c6258203ccfad235d00260048095033e00ec130824f1f5a010c1168571235e40bc1bc807911461a0c959407988ca05b2004c095033e00ec130824f02063e8c03c8699045a15cc07182ab01fe00240c7819309220a1c451816c85571a6423a80c7135a48d40b6850f160d05b607484d91335) (q (ReplayFast.packedGroup 6 0x40a20cfc1a9033d0bbe17784b30a550bbe1278fc7096207b212ac25f04aa35ca16bcc151c75098e127826304df40a46284263849e31347b38c43045614ac25e8263002e00ec5969159189e3de413787510ad6185c30d86190f8a30f462482f706c61c3c6198de10bde0aae14a8f5a84df3134115852b04c600ec596824f183a3d9c62184bd0b0e0f4c2d1821f1ef21d343a987510e523b5c38287c90f8a30cc2e28c451f1a08a41b18131187a21b42f7830b0df1098e12782268457093c8f841ed98a215e46bb40f59ac630f412c8df281e70984155822a80b3435c7848fb4800300040218d24800303d4608800104c603cc1f18059082903ce0798c8101ea304400082631ee103ce69680f31a5e340430180f51822000413180350822349c2d0858b24961d3c36185b5214e044e32b812e80b3016468040019a0203cc6978d2d0c0633ac129858b000233dc91887b71de23ba413740019a0233ac69685a301e634bc30182530b1648c45638bad0f6e1eec64080011dd21f145948873053a16fc8d740f581e634bc68081131a5903ce68082ef03da34a4680801910be03cc07a8c81182200c4884920505ae0ea607086b7109507b6680801905de217c0f68c1101de430464042d78032282c2f682d70d5a27d2177c4750c7228a417741ed882634940f68d011a2e00648608c81005a148c60880ef0751148e208915b1a5a349c12785a11d1d142600c885f0c720bba0f6c9ef08ea18e42f686ad05de34020dac5230cd2062410287470e821bec39e87dd036606d428585090d023e2c08f85db03d916de32a8f6b221d15162d1854485f30be42db46bb9c6a380471c90ed1a0d04060808103111518ee03f82688023022c2e280108b9332d40788e368a0f012c3d086571f2a08d21b5c0ef01ea337a1afc3030c363c2c956874d0ca61ca435d835e849b12f42c6911a846b09646a441a3897a00bc1e9861b023a17247bc824d0a0e19bc3a687530402068c39487c90f2e04c4856816306d6194439c873b0e6e1ccc0f887b5063202142e08234839b00bc25e863a818f159c2da40c1839a026428690cd018202742bd80c6830f19d47dd4047830e42847af88670fea088402381f080af009c02b406fa3be1d5c369874d1dd2168c12c804b232a449c4c29099181e01ba385c25917591be614a86dc8ddf05fc62046dd8cea162467046d98cae35ca36bc5c90ad62232363c5ef133518ee36391d88c1f392430d8df28a8f151c95e45c98b1218ec7dc8f788b3334041458cf2854b012c12c92148547305c629813118ed09ee4e8871c838b101420d41c395562b8456e81c51405046e2fc82a280bf166468185810962017c88887de80bf164c68786570b32340c258805f038600ec08d886d0c1e3dc4679866d0ce6093c68581d707663f241b18d0523ce1d343a78ef10d863ddc2ed85ba8237017c2cc8d03096216042c98d0f0cae189c680867504f618d418285690c32046a0e1c5931a1e195c2cc8d030962160463e88950386340433a82951bc618d20e1c5991a06164c68784b118fa3de43ab86df112a017c170886d0c1e33cc51c86730e1e21dc49f90e680bf166468184b10b02164c68786570c4e0f4c2b78cfd0c3642b420391a106020bf44a4866d1a1634042e48c7d1ef21d343a78ef10d8621ac674826100be098438a829d23ba33cc15281c3079a0ed22e4ccfd0c36189c01d8f7103ae4944521807f1dbe3f242e48c0c8c1f21b467985991a0612c42c085931a1e195c31a86191a12200c1b1870f18fa3dc412782ec823734247928135062633a42a2925118190126044858b1a960f4c2e381a5034600941fe87d3033a1d340758ef123ba17e430787d503e2046c024822087e710dc25f83f3002a005c4aa46bb86261e5a342c5430a7a418232ac4b91f890a1e105828681bf037c561405b80b621c231cc4750db5181e8de8aa48b7b050c45d45498b0624e21fec58b140900f610a803c87c30eec32886a485b30a346ac425b80120d6a11bc5912229067e01583e90eae1bc40cf81de83d300ac30081a7033f003c0a3412f85b2067c6ab8d111aaa07a42de40c1a19a14342bd809d09220304097419fa18207a412d82371fc2067c342425b9aaa08dc60c8d111a46096c00c81e91a76430464380ef0b0e18e21d4c18310390e4679783e083d307a416cc237183107a66888d55003209740f48c872182355c2c18603072203a407a82d91a8d0e466aa81e9190e43046ab8603003215244328d5503d2321c8608d570c06160c12e80650a920e446a3840d08e634fc2d090fb07521edc0c186bf1a460ff400484f513810e466aa81e9190e01948608d570c06097400c85490722348c004899883d3355412e8019014e009407781e91a82022c05986d70d9e181c206806f009a34fa303c01900ca15246a381110c0e21920f4cd5503d2355c2a4892a83d307a469f860301de029c0328549081a044444e4639a42a002c0ce45bd822634ea16cc879081a33ec69f90fb0f761f14883423794ee344400c826319e208dc67d82a913ad08de6aa826319e2168c1338d23049e344400c8549204e355c2c186032462234c3db87bf0f763ba439387c51e2e3504051829d046e0ce416c45499a220e3635a80190d5e18121c3c03124a90dfe4a68f3b14110dce35b835c864b3ed419242479476) (ReplayFast.packedGroup 6 0x57c0648a0303b205343a387ab022a09548048ae08193076402280731406057c08a821d047a0954064423d94aa291c1cd85db0771087691380db08d601d49038956829b0a1c1e4892c819308740a680c900eb01d456c40c9847a0e6c52f80c8847b0ee4564421d88ea493a064c47501920e6c496834b249e39f2109c4f515ad0766353804500e6489c1df8c30822b489c239821d02230444080c1010229057e23a8adc829b084c10589268193006450a82d3132d01ce0228a3f04a201cc00c88cf029a032450984ff0d4e285a0a6c073003228647e78639077e136411f81d9119e11d450a80d9244e032450984ff142e19848b68edd23de05344a6407390de489c0af8c3f049e03a470390bd1f4637ec3f287570da62054039415fa44e45b495b815f047909461288a3e84ab11d4638423d847a23d419788ea84a7242c1a08a7a84a3489c06480090483198c19441d993ce0ce44674077842a01dc08481d8847b0d0419c8a62845703bc4bb4045808a242c05c8a5315661ae452840b98d662aca022cab30436036405c86b3008902e6149803300720432022cab3121602e435680d90436489c086822b008a3dc2115c21b01b204347e784490d7216a42de83a70bcd02e635680b8844f00642ed8fa4841b062444241e9a0d6121494b419d989e05f468740e7a1d2039c149414185fe0c04097412991fa01ac4d3407b841a08044be403d825200f403d88f706b901ee1c6803d028201ec1ac886f033904a603d8141047e0ab40fe832b05c200f41a98683033a006446689f50416276c1ab8a0d065a1aa45078397214a18bc3a1872f061d00f60a0807b208207a43578019119a27940f4803d0252282c4a680e90d6627d428483390d6228243538edd040b053450741e9828201ec10281e90251081600c8a0d119a1ad494841ed840a23f201ec12903da1acc113821500f603640a080190d06090491392b7007a1ef2113c1290282032403d41ed80f604a40a081e9819223ba094c129033906de25488e8833b00644024141828209fa0a4c97909ee22da0a0c1410ca60d840a0801924ea29dc03d814908e63ce20a6c5291d71050600c8a0d028205241bb819d14ee1ac40a6419d94ee01ec06c8f7123dd053623a807b0032283c50588cd129a282416989f51e72078c22989db014e06da0a4c2d10d6e24da0a0c6a70032283209dc4ff12f901ee03d81298d6623da07ac1a102b203bc05cc7f7017103be0d080ef121626bc47440ef827e050453d40b98c8e04ba05ad271157901ee2878475109501b61b8921480bf017c6864069904a381c6b28e0b1bf6329c6f48e091b62087c2d183d3005a0fa430d85c700a9018617c8a8480bf017c0974049849e29dc1278049003203d4034802d025203bc03d825300c23f8405c86031ef245443a68a2d184e1ca460d91f1205208a47c68c0b070221b41b18131183d0186024807b04a603d42c380ef025201a40168019049e01848ac80b90c063de451791510e9a1d4c3a88a2d0ad6309c3c087c90f8a306c03685e1070219e47e390a7172e302c00b849718521384240407b81de04a403480f50092093c09d807b1fc227aa03dc061185a00b40538019049e3de43a687571dd21bc436f807b07023f1c8538c171f52005c30080b50016003c15d82d5029a28bc17f856718a608f41898eda80f73de43a887c50ea61f243ab86df0e9a3ba40168019049e1b740a48e4d1eb60c0460b82d5057a159c6298f55016615cc005807b062608f209dc04901de30b4094806901ea093c7f080b91ef21d347788729161a30e48f890290452089c2b8886d002a451c15140ef8092093c0779029070103be024825d04a203d4034812901de08ac6768019049e04ec03081491fc236aa0a4c30b0cea1b5a09dc02d1fc236ac7bc874d0eae1ca436f90e7226a357c6cc8f8d06c60db40988d78825303d4024824f0276097412884b3025233b209dc0f5009204ec0a484b3182d05261278128827703d4024824f04a612cc60581299f8e12c41c040f58092093c07a825d04a23d9c6c940f58092093c07a82531ece309207ac24f1ece31a2034c0690092093c07a82531ee22fea07ac069049e3dc460240698092093c7b88c928093093c03480491ee232ca024c069049e01247f08e46809301242f7826300d235cc025824f1ece3df417780290b160a547bc874d0eae1d4c3a88ee90de21b7c3e487c5016e03d4295803f1eaa3f1c2b981ed0cea1be47ad85e10602159c2e08df300f604a4189823d027603c4588413b8dbe45fc05a40f583d2069c6f24049814e01a45cc8b9b04c6093c7b38f7d05de3f847238f790e9a1ca48f8852b01ea36e4441804881eb093c1138015045215c48f8852b205201a4436828101ea183c4a8836305d50126024887680d3093c03491f10a5501b633a8f5b0bc215ac2d9863480d3098c127825900d23dc464540698a4607b4131824f04aa20e47b38f7d05de1f943ab86df0da61d342c38259029217bc7f08d7500d201ac0338e771ac601b408f82d71bc2200c8cf8d5880db00a41e9824f04420f9c1144069849e3f846ba813b045201a473b806d1ac6002c43682d9033901a601483d3049e01a41af82211ac60f9e4368d58827700a4007800d016204ec03641498fca1d5c36f858700520c2c0d383e70292003c8c64523849e))) (q (q (ReplayFast.packedGroup 6 0x3040188157046e08742a7854d16a62f0c5df8673000a1e6c8248530800b055c5a980c1020e087435f8331046e2f0c0188bbf000a2ee4339810b0aa6153411e8bb70886137458086ab1605042e060803102ae08dc10e810b16a62f0c5df8b39025600141c38bb88257042c018819682170874258812b018200c40858b4102aa041c5ba415580620cc410e802f08222f2c1688bec821708dc10e810b005e04945f9821d005e0dda085c0c1025608dc085810716f1042e10e858d021504ae10e858d0062055c11b8b6116ba12dc085cb470f3e40ca060c0c1021604ac198410b82ae489c59840c1818200c41988157046e08742a8815516a62f0c5df8b6b0216040c3398039171e3bf400c815b1e063c740dc8fef056a28720cbc037043905560cb8154824b16340924197843a12c4014821d23d20a8c3a9879f168e2fb20aac029046e08745f784b705462fca095c109007a2cda093c21d0b1a055c11b8b6116ba049616f8b46818304e401883310aa615340cb84dd08e611ac5804031866208742a785510a9a04ac0188125024e2dac25a80c102122ce40bf8155124e24d4242892e82ab154c2a7846f123a14cc48c40c1818203140954127824a3cac0954125825600c40928b6b024e0cc2092c21d00620b4c5de8bdb0f021f6430c823717863c345d7812521922f02092c031025608741848ba7243201fc7b840c1843a08dc0188bc30256075c5d7867503a62dac25a825d018215043558a188183153c2a68a1f0a7a288a018c03102560cc409380c1005200bc59940c1843a12c415191d90ea61e3c1af8b33043a12c401782a3168500c6198812b006203040e9812502a90306060821d09620cc42088b6d09062dda060c21d09620cc40958109006208dc09c802f08ba0a8c5f98be705aa2f5c060842c8257055c10e8b5302562d2401784bd04a90bae25e85510a9a2fdc8f442d588461d8c1f6425585462d7a095c15702562d6c0ab821d094a2d7a095c4c3025608740ab823716c22d4433a854d04f62b843558ada82af095410e823717c6055c5ef867305aa0aae0218bba82af095410e823717c6055c5dd84b105d62f820abc2ef17ba154c2a8854d07e612fc5e985c5084e1da43ac878f0f820aac5d9812b16e212d428085030cb605fc5d48a25167904ae095815685df15442a682ef177625645ef849b17b61e0c3c58381099a2dc43bf8501167a196c5128ba887030bbc7d18bba85df00b457742d795b6153c2a8854d15ca1214576425d80322e3a12ac25d046e087412a8bc3081a2f3c5f987850b0a195c35f87b7234e449212ac25d043a154c2a8825505de2f042098bcd168601341fc875f0eba1e1c3c78767084e2f5c1af82d7092a126c25689b317ce10dc5f642d797b60b5c5f3435f8aa215345bb8ae317890bbe2068bc084ab097410e82ef081a104459c835f096a126c2568b6b177a2efc1c080251772154c12a8b8e8703110c3e1896717e90d7e177840d043a097432b85510a9a14043c4878117b60b5c5de42ef843a097432b85510a9a0bbc5db835f0a021e243c08bdb05ae2f221afc21d093612b45e491fd17950bbe32b85890aa215343c285a10ebe1afc3c787b70a0216e424a84b5095a093c1778413244e2dac5df89c51f3d0bbe12791b684bb0874258825d05af15442a6828108ce1ddc20b8ae48503154c2a7855115962b342428ac884f712c410e425d843a00b422e837717cd08de10e90c1046e0d7c1c0827b05020bbc12e428187020a044f78b4f0aa215342c986db0bd62d2c258865b0b9614045ab87890eb20242140c5530a9a11cc23582ef142109ee10e823706be43041c0827b0b960a04144c5530a9a11a42388ace84f7087411b835f0b1a4504860838104f60b5c12e427b843a08dc1af858d228217b433682d517aa1a5c5d88593227a2e1c144827b129a069c7d0438196b200b45f0837789620a8a11bc37721822d642c8821d046e2f4c0458381071a195c5f0438d8aa6153c2a8854d0a021e243c587590fb602442158b890ac615ac710913e8703125425a8fb716e108de49586a9046d0dde860821d081a0e041bb861312550e0620685910aa6153c2a8854d07022d545e6808b0cae0e3428087890f161d643ed809108562e142b5913f0cda101a1c6c495096a3edc5b643818826154c2a883810f0a0fe40268b42870316443af875d0d7e1e3c3b387b701220e045c585cd0fd50e062d085850b2215442a686570a0216d424a84b50bfa3edc89e8b6486ef15442a68bd7178e195c3c2875f0f1e140424a84b51f6e2dba1afcbbb043a154c5e0865706be11cc23389ef0cc62b4a1afc54d06be27bc3318af686bf154c2a6847508d617b43538b14867700f45c74331807a2e4a177c01916990bae2a8854d0cae14048b3846085b3184c34585ec854715442a682a285af00645c842d58a9e153458584b725850b4e24d8bbc85a3476415ecf1b0f090a8e19891d88503164c2f5427b8a9e153429f42638342457212ec5530a9a11c42348a1084ab006419d42518b060124872423d8aa6154430e421d807a2e820eec5531562153455c8551050a2ad20ecc27b0fc1057e3578328829b223c5414115a04a26ea064c24f14ee0cb4009407583260e9c0ee4073841e2222022c073136a045456d9227008a11ac03a88df25323bbc4b94045808a) (ReplayFast.packedGroup 6 0x128c31d856f0ff900c601882c5244e4802018c00508a61ab435585190a86489c1418695007a489c959890b05620aca006c1d10afd001610a824b244e0402001c00322da0012001c003017e03040188037005a154c2a78551093200cc23f83d9001a159449083f8806700dc05f80c100061264018802d0aa615443c187870eb61d4c8a983d4800702fc0608005066200e406f80030aba0274019803716e612cc0858be6817f0014198803901be000c2ae809d0066154c2218411017e2dcc59f817f121102fe19880030072110c06f80370aa6126405f85331591030600283310072037c001855d013a00cc0188037005a2db45e484b301822f3204ec50d013a04da06fc0df0072000c19885530aa2119c5648281024a2b2a06fc033023200da01cc033006e037c01c8119896612ac5ba4039806200e421287590e9a33bc01b403981be00cc01b80310a9e15345ea8b6f007206a4297879f0ea611f206fc003017e14d42998519006600dc01880df084a00f43ac874d256204642598b66823300c401b803d00060cc401680050c4e1a8c34e855305aa2b245708b9f08da2b7206fc003017e14cc19885530072119c56440bf80060cc42a9854f08ce2b3201cc033006e12cc5b740038aa61534567854d00720cc4018800308d6293a01cc54d1411000e3c88033066200dc1f180030d46153c0f381ef0aa2153401c81e1239a0df45768ae5007a065493481db1136085c0ee864b0e8e1d1437487d108d20ffc57a899f0c1900e63c88331000a00e434880de8073153c2a68aed0f220cc42348519034200dc01880050c4e1a8c34e85510a9a14f405f8ae5007a2bd457c83ff00722f645cf8587228100e60188037005a154c2a8858b1eba176c8a0874d03be00e45e340bf8a7a14ec3c8833108d214642a684430a1a045c019803707c6001431380030d461a742a68b79179e02fc0858b1b163e18243e6867a81bf11a42f64033800a049c30f8123091e046406f803302aa14540fd85530a9a2b3c1ff845082ab037c2a68553159e0014093861f0246123c1988157000a049c30f8123091e037c2a9854d159e05542a580331516138c228415783fa111c27541558232048c0198264824f046406f803307b6145c0fc854d0aa62b3c1ff84e6824704640198005099e132428841198a9e153457680df8662119c00280df099e154c2a8877b03d22b2a06fc0330662154c2a78467159a4a9c0ac4033806604644ce80048067154c2a68acf0662110c1ed803707c6001409190ab01be4234019836e82470cc422184e507b504661988119000a132409181258aa6153c272844303d22b32091c12506610466198811908ce15442a68ae506620464221800505d2139208cc3310ab61e4201cc00b136d00de0188039024e2dac1558155006e048c0ab846902b60684015854f0a9a2bb457a853d0a762be42f68adb178612742ed8bbd023214345dc415b807205540ab83ff0556048c0188127006e2dac2a68bbf239a139c25782d682af048c1558157051211da0abc12700721534091855316d6489c48f817f1671048e0188127055600e40aa80370aa6153c1428123159900de5b585530a9e00dc1428975159a06a45df8533159205140ab40378aa6153456780050c4e000c34e81e703de153423583ff176e226c01e897d0352069c5df8baf0d2a152c57c84950cfe00dc7834155855604961ed85530aa2119c56541238a6e065410c81da8073049c01c82aa8233109478290ca80730014209840d00723e8c24a84cb098a04645998b3b167e10240924119823200dc3bf8bc8823300142ca854f0aa215345b68b7716ea2dcc11e85050ebe185c3c7879f0a0214c432991748073001401c84cb1f4500e620980311f46103400285530a9e15442a68495098a05545998b7316da00e422f8b69023245cc1e09097164a119c58240398aa6153c091845f007105560d48b410efe2f92093c00502aa00c4093840d0675055e2a98a78824f001409384d1176d049e002812702ab13445dd4127824e2f043c2875d0ece00142128bb902aa055c5e1828904e1055e5e087850d7e1edc2d08bc1000a46e41288b8e82ab106c093c4d1000904963c2823d168500c60188b49217a0012048c03f216100c65af8091092a05543a9878f024e2d740188b5316b215442a6810b0c4604945aa415580622d4c0178091092a0552093c03116a600bc0488495024e00120aacb5f0257161c1f5412789822d7c5ad80c18b0e447c0ae403181221254018409181222d745ac85510a9a12bc0608b53005e2d7c2c383eb02161d4c5aa878f0a0604960bf8411166103060488b5d095e00c2048c0911f462d4a048c4b300622d4c0488b3101822d545af810b857a3f12060c41116b102460188b53000a15442a6877f02fe2d6c281861f0f1e1d4c8ed858b0c922d82018cb5908261034598803716a900160028fa302ae00c40028331043a12542068b5509062d7a01cc40d16d900de2a8854d02fe111411e4031a35a001610e8031000a00dc13d80058216030401880050052049c0958125012200e492a4125806200140858029024e03040958039046e2fbc16a925517a9024610e858d07d61d4c3cf874d0eb208dc2a7854d024a14b45ec867701222ed48238b8c825700c4002810b005208741758237043a2dd40928b78800b)) (q (ReplayFast.packedGroup 6 0xa42c590b70e1904c63129126808f186c01683d306061eb408e81cd1e16128473b874d034a05d43948047026100461eb801080ff3dc48b6807e820700f470b40f381e638e48bb841f03ce341c70f802f151a03cc71c8e350b0e165c8c28e0103a646e46b640f38c4e079c68380f31ece075462381dd04c238d40818d6c83bb079c68386271c02196c184893083ab079c51281d481e7079c68384b51c3e00bc20f80351c6a195c09581370e9e37bc36181dd01e635b40248d4883cf365c0f3841e802300942c1801083cf42f49288e351c72010c70086271c3e161c0ee8d071756489c0838cad005a0fac3a786c304ae26a46b641dd9c02189c1c541d58cc61aea0e9cb7d206a04aa0e4c9ad1031071e72386571c95070614e8eb4837f064c1c241b9807a23f448b8795121d068e47e89170bb2243a0cbc53303d105a6495844a820b17b43538105223a114c23585ed0d5a001430285d300a2063c58e82dd07323fc451e8d9082bb07ec500415b8032211a0abc3c7220d01d610b807482ab00f467f414984621f8434f83188277093c2078048826f186c18192ac824f3c3c19241258d5e1adc6ec4123865e231a08cd0dd12d5042e33685fd0bda23342ed8051007a0e94319407b941a291457e86671e8a4b62028c051029222dc028813b00a222dc3558983129a042c27e897680a3049c4b488b70246046401e812512c60ce402887470f56155403d898109ea13ec4bc89770d4e04dc1fb845325a622e209bc51903d2369a093c6b31301049608c8555116e01ec091897f130213d427d897912ee4174784903f21ba1a9c1fa847912f625d445c89831b4e19a42fb90910f521e4c3d141238d5e260208cc9810d6225f2085c10b0d6a25fa085c28512ea1ae44b488b70bee176c01e820b0736274c68c883f08a6107428c8533200e25ea084c3ad1bf1041631c8fce820709642834101928a12bc68140e786d6172201bcf6f0af900361a089da800b001400686910d2642f401b400380060f82037c00300dd011e001804681bf000c0d140c18006406a05fc00310c102760018ef68137000c574409980061eca03bc0030f6101a600186ca8073000c3804033800607c2018c0030dfd007e00186a4803b000c3fc401780061c1a006c00d000a45b434489e0801b1a1c002c01d000a1ab4018801f001a005c0ea854300662b1417c401f8066007a00bc00d0a8614f400e8033000a1ab4354899300721a5c6d0830514f601a424880171df101a60218e3e807300cc331801d00720eac00286ad0d52264c13e800d0a863e8c0eb80330d5a0684959833d058100e63548005006600743568993060a007e35389a4801b003400e8033000a1ab433681a1003e00e434c86a700860eac35489a113264af403484dd013501a66fd8e0b19fe21fc6f440398d1a003401bc5931ede0782018c6a91325007e006801f21821a340f0401f801a007401980050d5a19b40d086990d4e010c1d586a904fa264c95e801f1ede00ec2b980311bf638147058cff1c0e21fc6f488031c06495430c85b71bfd00c601d80311e1e0c9c424833d02d2026426d8859092500c640189fd0679007e95e81a1239a0b0419e8b2f064d003600e80330062001435681a10d52264c8ab86990d4e00341d580432022089413e8573230e00dc8e5801f14ea12546ec82c0806f40442b781c70376264c97088e500d1007e4158848803b007c354801c803f00cc8208030803b1a9c01c83ab006600dc356866d11ca00740e8804320be00f47028e0b1bf6329c6f4802d096e186c46c8a8e803b1ab44728039075600cc01b80050d56007404e8571003e415481e89252386103403b401f88ee115c35d8e7b1c9e346c181885a803b0bc4179801f003a15ec2ba409d806e00cc0218f6f00ef00f414d4039806e001434c86a7040500de354803700723ccc3478543000a1aac33681a108ae3e8c03b809d09e215da04ec03d1c5a384470f8e37195a0a541ba407780762fc201cc53d239210ca01bc5430a7a001435586a90d4e11dc45583ff0d560da2019c6a90d56001402180770062098423b905708a600e4019832d0d5a264c04e80370d3214646034037806600c413380390086209403b86ab000a098423b90570d5a264c04e803708a60cb41be83ab04fa02fc28c804300660cb435686ab09d20acc5688e3f059628e434284bd091102fe4c992bd147e2aac5598add112e280c136906e806f010c018824f000a1ab433681a1007621e492a8f6f221241d442c857309220bdc71f849f154e075c01b89b1255d027602180330ac101de147803080af168c2c74039800a010c4f740379a0638a46f6848900ad00ce01882670d4e00cc01b8fef00621ab401c835d047e00fc54a4039806600dc7f780050d32365c0e4803f14ea0a4c55080e6806f0eac35686ab20223bec2b9918706ba1cc419540339b2e00144f7403184fe1ab43538360800b00c48b68037006600140188103017602f408482150d5a1a641d581bf039600e42f38f6f1ee23f3c2b789ab04d100e60848d3104b500de860803080671aac00280310a8602f405d8103038217c435383688063010c35580310066150c0ea803723de455c18a857d233a26fa01bc031006607542a1800514ee041403b4033a44e47bc76983ab01aa035c06c922b006200fc8f88c9d2022) (ReplayFast.packedGroup 6 0x2da04bc03d012d03960fe82b481bb0a3436a40dba0f224140e740c9815e22742ed88a0814b28ac15789da814301e450640758cb240240f58b190f4901ce10e891301ba245c03a810b01ba245c10e8913046e03240398911014209ac03a88fd007a41cc3a08717052e2332050c07300ea063c47e8911043a244c06e8917007a028411e80e5042a036c28c8da90a4a03240ca890b20e6076c3a281530fa21ffc52e80a51212043c68c40db81ca085411e80a100e601d40c788fd12220874489803d10ae242406d80a51f4a043e2fc81ae81cb01cc10e8829047a01d447e89111226037448b803d019241cc4e982c3035e2422064c0dd122e01d40f888fc814b114c08740a1843a244c06e8917046e01cc03a818f11fa0874489803d0142242457385f7041a3462050c0a700e601d40c788fd1222037448b821d122640f446d86c11052085405e80bb01b623341cd8299014223ec3a090250fba34c483d890f22aa49340eb82a680eb01cc48880dd122e0874489803d119a176c06488290296236c0d18075014e407c81e890880eb068c46680731222037448b821d122603244148ffb00a2085c2ed807511f60e3c3358f4d1b52416c48588430a32065411288e90296236c22d85ed03b605740a981ff014a05446988ecb11e6039472d40a580e6244446680c91052087448980dd122e01d447d838f20b6242c2ed866b1e9a14647fd80510296236c0ae81a31b520294210842f087a24220d1c8cd00e6244406e8917043a244c06488291ff601442ed807511f60e3c3358f4d0a3236a47c68fde80eb052c46d88cd00e6244406e8917043a244c06488291ff601440da827503461464292807504f2242c6ce815083472334039891101ba245c10e89130192068c41441b5919a01cc48880dd122e087448980c910523fec02888511b52068e41188e882972334039891101ba245c10e8913019220a47fd805108b6176c01e85f90e363ec4470826b11f621446d440c981ba245c10e8913119a176c2f68073122200f410d80c90d66052c0b6805111d20e8470c83a711f606dc7d8904b11b5032606e8917043a244c46685db0bda00f445f81a300a203240da80d914ee382403f91ee836b06d40d1805101ba245c10e8913119a00f446d8f631f621f2c47d8f4303260e9c0dc8909202e09ac1bc41b988d6068c02881b5119a037448b821d1226236c7d888fb074e176c2f6916f1d2106d610d814a8347086c06e8917043a244c46680731222052c0b6c3a5040e14a42ed82270d36214a0a5c07312220874229816d158101ce35c86b11bb201ca03ec1d500a101ce358811100a20374039849501e901ce48a811100a2037448b821d122600f4485824b0d7223f480587470e7a06d40398909050a052c2af81f303ee0c84226844f084210047ee890f0a2610bc1c8848d07de1e340d185b3083e01f445f41a3807a037448b88fd20162454486864f0e861f8c32f898a82970444028890b04961ae40da807312120a144868829007a037448b88fd20161d1c39e86fb073a07b428c8533121e068c0dc89870312142c80381b308f618bc05684270ed6052a0dac11100a2037448b890b0d7223f41ce803d2016087448980e9083a06d4299890e80e710e40f688fd01ba245c10e8913100e202401e8829102e01ca125c11100a2037448b821d1226114c2398467105224242fb80cf059e2332039c0cf0bee0edc8058aff22ca4ae41a680730e8e1cfc2d885ad0baa02b43b8843f21de1b3436787050ada193400b423d81ba245c10e8913046f176c466411182221ae447e4111843a244c06e8917119a176c1cd81111052274c4848467050a0f7a088c219244e11cc088420d81ba245c0f8c39711d106be81e88da81bb1aac35380dd119a087448986ad11fa24440c781f11052116c002805107323f5c45280af1fa21d1c0f5820d0a3204cc19486fb121e06bc24284d683e324443538915119a087448986ad11fa00140288fd70e8e1eac27c890b02662e545738ba31322243a06ec6ab0d4e1ab44748dd90a4622fc11b835d12221ab447e803d122a13cc4868171043a244c466839320e61d1c3b8905d1dde0fd457381f111e227a406e423792221ab448a803d1bb223f431388e909e62434466839320e61d1c3b887430e5e010c2cb917d22da0c3c1708f0f11e60b8c47d8329083618fc20f83f507fe101422981a50bd223c2077c05102b203ba0eac15903a9087635b821c8463010c26e4225a30e0bd210ec21d0d5e376210ec119122223f401e8f290e8e1eac23a8829041e1abc09983290d5208741fb85590ea9087628c8da9207e121484b81b68233447415c40dd905208fc06e80cf20ae242206ec23f105217f448a803d1faa019446685db122e1aac0998329023211dc20f905d146a0fbc1f8840501ba0c8a101c831094d03be077815483f300f455141ab807a001434981ab00a107860d581e100a107c648988cd121223f41dc891083df3e8c1f88ef883cf250409941dd875e00141d641d38b0e074a082c4750209056e431815b1326006427f86b5108907560778000839b00f461f41a5834a295c16480191c0a164c8088155035207342f6800500a1073630982c8834b0b2400c868b0bda46c470388ff0bfa00640d28e0b0b2600640218229204e37ec1278f13187d06963578f6c82eb)))) (q (q (ReplayFast.packedGroup 6 0x3545408393004201fc28c8a8100e60144077813f036614e4576402188e6020404a80d515ee2a0401e80370012063c1e5873f1e861d0c3998605020a01f4913841900e6003434c807f00a204fc27b815515ca00840d2826b22d63c3c54d9089045e11ac7d6809681ab00f404a8473006e0204229807d00e6003402187ed09fe04cc194851909a6121400283b0817b4acc0224095801a1a9c04a407d801a0354320800908e601cc022807d09f605ca03ec00d01aa00140288641008a00dc01e800908e6114c58b80bd0d1201f206ac0d5007a11cc01b80950012063c1e587450fa21cfc39a87470ee2114c302846b001a0414021922702660adc194839301ae2b3c0a585f71372106c0e283f50c863ff421d8a41084227a42e8800506ba09dc08440d780e61fb427f851915a617dc20d81c507ea190c7fe843b087e291421081eb0ba209ac13b84d5155a07941b382e3153903562398475163902f60db872c812b1de401bc03701031a9c006407f800a003201bc00908e60b72006c03d001211cc01b807f001a02040b9800908ea0254239845300e6063c537883306a213ec84092b5156602ee8e98ab6812b002455f4081806e01cc1a08a87006e00242398173001a01cc1cd8037068201fc2298fcd09ea0024239845314fe07e48e98a7c801b01cc01b800d001227d203fc00900fe27d403f8473006e02044ef834111a101fe0048473006e05cc03f808188e600dc2298009135a3f34039834106c901fe004803708e605cc004847515760144004845302da2afa01bc037001211cc03f837d09da0e140408095017a02ec12188330339025610a8473244e48ac8f78283059a3e3c87180d512a600fc415407f80120414021922701d201fc7048dfb187e07246fc80290b16068410a815f075e07cc0868ca706c61d5c06c80dd0dbe36c405880a3011637fa03fc009012a03941d7819300fe035a0cec5f10f79035e2398009031e489c2298475245647bc93480d9037e067456883150a32035a0cec0d900e6067428c80d709f601120dfcab915ea045c0f6419d88e600240c7845308ea27ec1a88abb03de3e92072c073020a11cc91384751c32045c27d81cf008a0384166409580e600dc0048043244e03a41da805100fa04fc24a80011df61b1a040c1bf135900de4ed800908e6114c0398a8101020d946ca88bd0a3213d401b8a7c810325b4537839b150d01364ff834111ad00de004906b090a039484b83ae8013013410d86ad07a2489c10081e3021a07dc359810508e6020400485c30c0a165c93e8036809b0f3410d9227040248ac900898903ee041402180e9040a09a401e8073012a3824026819d1f6a00fc33e40958d661ab42398094809b389c6278e471c560134036420583ee1acc2398080840301fc1008073007a008491388148403086c03f83d083ff0bfc12641f7849e3dc4024824f0086489c0f18a9683e7492c3e98c0083e308144fa41ef8bf228ca0e8c63d1411057e0399227187e37e40e8815e83db066c4838d18812b11d403980950141076e039813f00a1073e00086ef00e5060e0c1893c813b169c337809c81bf0c0c06f41c392920c2417e8cfc82d332ac66b860319b1057e0bf815481eb082407a414f84222fa207ac0cd190502e622b83ff02d1011605c804502be2b7205cc0450d6a2b72029c4f700e5011602980450bfa23b401e86b10d5613bc2f686470fee392a029c045244e114c44540459406073c56e804500a2014c56d816d15c201cc353833280a71ac435580f5008b073c56e8a03007a014c559804502221aac1058ae109de0e6c0f88d18808b014c55981cf15ba02e45018045049e2044409803d15b63ca43a287d10652194c0028ae1029e21d430885850be617d4822862b14f5014e35983290d662b7c0e78a03008a1aac57084ef0bda076c55581c32096014a0edcae1074e29ec32387f707423a720e7c03d01e611c40af40b984a62acc05c86b315bd02e6039834914f501ae22c8ee080a729ec0298a98808b073c358807314ee01140e789b5007a01ac559834b187e02e41ad81db08ea04140f641db95b601cc1a5803d112e076c57f8ad921ba2b220edc6af11d902e6002803d03b501ae35981ce808b073c05c89b5009226d4039806b112e11d456e82870e7e3d0c022829d039e1ac456d8065007a08bc2d580d3159211ac94c84eb042503d607a8050837307bc0dc41cf8652073c0f988b315ba26d401e86b9156601cc53281f18bee07c456441cf83e622cc56e8adf136a07dc35c86ab1566073c03987450fa213dc56b8add007a0a1456485f709de182a0fbc45311da31c4245807307fe22a20f9c6b5065107c623380f283db13bc62741db845605646064101928a040471141d58b2e3d220e7c28700e5072e01e8c0d187a0c0c13740758a5201d206bc21503f6035406b815103b506e64f78105820a489c445419b8bf2377a0a0c93b08162352070c07f020d030e1858cfc814b050425d409388ea03140dc803b08ea1abc0218107000a08b48b685730d6a1adc88492050186038404980a50eca072c0b8844106d102960cd838505ee36cc25d80a4837311d401d920522120ea20dbc395072625320dac699048e283a0d7c3a30ce1068e014870a81cb07d40724195840207b20a5c03d07b9043e2c3914e821712c476240b78516) (q (ReplayFast.packedGroup 6 0x381c47c822f0d5e1adc001877500f62b4a01cc04301b100c61b6824904fa21b4114904b03b900761da80e9075d000e00e8abd0006014c55a400380e6000c022801d01b5000e00180651e1211e401880510296065c3558ab703222afc0c483170f321bf407c403180ca1ac40398abd00622af4032807302961ad455d8039134e0d1407a403980ca000c0b884870a82086401c823f1842250c08a8d5d02ba075c3be40398006019482e83f520fa114c35a8abb029601cc1048a33050a2ac47fe901313e9000e032880d101e052c01e8a9100d628cc066800303421aac0888abf0412058c14286b51562078c55d85fb003a2af4472865103b208cc05a8197014e2adc37087cb0cd203ec07e88750132021c01280bb0d8900c627e80448007019403480650bfa000c14281e2800705e40288003003b1ac4032400380ca2af40388a910ca22afc0358a330bf200e412783bb00ca19a4001801d0dce00c407a406b952201943588abd0d562afc01c86b500ea2aec14e84df050a2ac40f1806b00e32adc0cb810f008901ae2fb8651049e0eec032814b0cd2000c03b801d0ede1ccc01891c500a21d8484481108063052c06783bb101a203c01e8195031201ac07d803101360094054816700e1036e27e8abc80eb0a740398abb0dc21db437287330072093c54884df00ca052c1428ab1238a1d848448074814f01940cb8ab715762a441dd86b10d562af455f86510cd2005c2fb80f480732a44032814b134e05940cb8ab700e604a419b820902c605e40bb80a7007228cc06d86e50dc61ccc79f80f7157e2adc0a580510322062407cd2db13e903de3588855157a07ec972908681b701cc4d3833702962a440b1806502ca065c0948209156e00e4519803d01b6114c77080f5850a2ac206dc065029600f406d8ab100d601a635a8aba80730eec01e80cd01f203f4229907d00a2062401c80690e3e1ccc0a440a7952201cc0b18337134e052c05380f7146603d407cc6e50dc21ccc7a1814881ef029c0bc8abf029601cc104812900ca05940cb8ab7134e00f407b86e50dc61ba43f18f3f0faa05bc53740f7829600f407b80f9019e114c06d8ab082ef058c0bb41798d5601920bbc14b041204e40c28abf14de1bdc3f386f50fa21bcc79f8065032e2adc01e816f835e014435a86b120fa2aec55e845303f10596022806500e613f403ac6b11579019602788a70d5e2af2027cab91576052c0f28211007a01cc16e92b509f6013c022806507ee1c0c3d781eb02c901963538ab90a3207a4290404f80e601940bf89f515724ad403984fb008a1a9c55f8abb0296079401e835100ea05e4375816503d605dc02783f5014e106c27284eb07e212fc26381f502de36120bbc00d029600f40bb8ab107fe4a5420d84c71a7905e655c814b03ca084401e87af0fae424496a8ab715620ffc83f40bb831a02ea03ac9f502962ae40f2805100ea2afc35382dc82cb01cc0b28a3303e62aec0a58ab904220b7495a84fb008a05e40678ab107fe41fc45541798dd6052c04d88b115224a344d3416583e6052c55c8211007a0ef4066807302ca1bac0c580fd02f200c20b2cab902962aec95a81ff0ee605920c5cab9007a052c407880d157607cc16e85f9019a084439186eb1eca1f8402780fd0112012c01286a7157e081c3d187cb2012418c43a871303161b12103cab902962aec95a81ff0eda05968e28ab107fe05920ffc3f502cb01cc55d85f903e6052c55c821105ba4ad427d804520fe1a9c55f8521044e27d2038c16500e1079616d820103c903d615d80f4836300bc0ff417388ca07b203dc07b02e5015e12c805680db0f8c036406f805201ba06fc58901bd055e146815682930aec0a4419f8972067a094c129029506ae2c582a480c3198c46c8060829f4474006410180a228340578172801b010c03e800d217a1a4486081aa801b01f43458c5b0019035e0d881eb029d003601e800d05b2010c02288e7217a0402006c03701e60714079800d082a0ffc14f40a38146035a102cb83009201044c285a3183a05fc674420188d202020fcc3470b662e0434f865e83ef001406241d7807a46b40628441235a03140eb80e102020112089c1131a190026004922c83e7002418e41ef801229620adc00902b5032600480c8820f0024083404f8012013a0f6c0091319079e004890280b7002402d41e580121d2a0f1c0091391073e0048a4e838b002422b41bf801221e20d9c00924a906960049070833b002440e41938012226a0b9c009113d05b6004889082bf002423b414b8012221a0a3c00910bd04ce0048898824b162c0f9410f89fa01ca082c02f028e1bb43a98fc507da391a02ac3d300aa492a006c1050019043601e8c40821340a472540ef88a60202074c19310a9031600480c481cb35d46bb86731ae1037600480c5001245b40838043007a075c95e844100890026021800881b300f46fd4011843e004206bd0531fb5003601b800c81ab1d2409280810822104c08c85fd007a0ca424a8a771bf6381c6fe824f0b42043a05cc86d045902562ed8f12810300dc30a407f84c20e7a03ec0370bd900866538dfb005a008201bd0270c26222a010cdfd1c0e3d646fd400d88a617b488e81b91f4602e40f34009a44e107c0048473244e003401e803700fa02540c78081083218141e587470df6) (ReplayFast.packedGroup 6 0x171c0218e291c92161c0178035196e0b2c01980890ff60d8c0ef866d03420eca01ac12f05f6075c70540339c5200bc65b870f028a1c4a013c12f0062001c17d8e0b004a010c7148e490b0e04bc9288c51004e35dc016c04b105d009e9288c51004a010c7148e490b0e04bc521807f196e0f3401389b0804b010c714812f049e009400b80071ee23f8417d811d196e382c9288c51079a009c0bf92b30209009e00b812f034206a41da868f18750096024824f1c92010c714807f060a382c06e8fe104be32dc00a8c51249600d466a874d01720a747788e6c80431b646bb401b838a03ca00bc4bb014a030c0034015802a313c4d48d75002a313c0218017020e32d4713802d24a2382400d80431c4e005c24c84b11c7a02447254015802e00942688017004a165c0108e47002a437c32e8e08804b071c0104015809235d400b8107196a391c7138371002a491a010c017020e32d4012803f1c8e2e740218e2706e2477c3a687530e9e3bc43e486c30042382412f8a1b0e3242cc2dd8d750ace15a42cf859d1c56018c0138e4b006e37d4562882b006612540418dbb0c6a011c07890f1018219ac1394047958a125413186a0806f009c72580431c8e389c0108e0904be005c0838cb5004a1c642b482fd021500ce0138e4b002e041c65a80250086389c72380211c12097c38c8569007e2b1405c84951c320c1c2314027a17a005a010c0431c4e005c0838cb5004a00fc72380211c963f1c8dd824f244a35d2010c0431c8e389c8ef874f0d86005c11a8efb1ae9005e723805300860dc40108e2707a600cc6878c4f004e2fac3a68ee9002e038c0238df500fe35d4024821f009648948939195002a4264189829d019a32d40bd80371d6a02fc35e808d1b75011e02180211c4e343c62780171c962e7402381b1196a037470c401780860dc40108e271a1e2fac3a686bf00a60f4c0198c4f004e0164127804900ce075403f8cb501ce37d4111811d0d7a08840458dbb1c62434400b405980860dc40108e271a1e2fac3ab86d3189e01645d28d7480b300cc31382610211014e019805304c201647b88cb480b300cc0108c4f0086014c03f8df504c2389c6878b9d0212011e0d8804680a7010c1b880211c4e313c6ba8049248d00de08f811d1c7a3c946fa40338042343c6278e0902fa01ca010c0431a1e389c01092511c110086259802f1c8e074c4d48d748037074c7234017811638c41fd8e2a802b168c07580ed01e20094025821f173a0dc471383d30e321f4c5d686650e9a3ba4893823902c6418c3e787d50e6600cc19f81212265004e00d8ecb14cd000e357800300261adc1b040138026000c53b40138026000e049803d002a010c00180370bfa080400b85e50552098419a80030402005c2f282a9047e1abc35b88e4802f000c35786b7004208fc47286b70d6a00540108261031e00dc0218065076e014c12785fd039a37ec7048ca71bfe0f2c01281251e6e152439f874d0b3e16743ac80170cd210a2010c0030d6e1ad403280150d5202042298269055a0cb40fd80210fda146403b851502ba369a010c003055a07f4065801504d20cb42fe80430d6e1ad401b806500a60dc435786a9053a0204229819315f22bdc5408fd50c5e1c246bb85970c0d005602180030d5e1adc040841104ce410401e88e50041000e021807500d2000c10086a9002a10d435785710b86404402e80bc802b000c1008015045a15c42188015000601d4034822d0b2e017453a88c10089000e2fe807100d200dc03a8053049e01640018c4f196a389c0128bad04c235d202cc6a9023201c403a841b0d5e0804194805d0982016431089a3146e0dcc03a400380d21aa4001837d03c21abc038806900ea1aa4035805d0402106c26489a300b2188451b837280d7011432388e6800717f40388069083601d408c805300060d641a990d700d601dc02e8597217a2c3a035ce231896068c6b840038102114c2fe807100d2080401b805306e201d419681190006063c1e1873f1e8601ac42087ed04d6025a035c18f0102114c00182010bfa01dc357806b1b4e2cac288848512d501ae1e1873f1e861d1c374807303423f7c0f6817300d603f40128157012e13fc579407784063f7c28d407580e20b1c357808108a608040388269045e01a41fa90d7024e01d446c86a90c4101d65698a45069e034a038c26701a9008612785fd004101ae06780cd149a4a9427f88dc80b717ec7fe87210541014e049805304ce080402d806b0bca010c01e8053049e00dc2fe8e47196631347128e2f04c2492c01283d30b16022c2e28d730e9a1d4410f924700961d643e286bd0cca10a421385dd02c2063436486b70005016e021803d00e20684100805304ce00dc2fe8e471966313471280250b1621a422a805a80e303bc0298037007a0144038824f1c8e32cc1338261008602bc6268d730aae3892038c05100e200f401b85fd028e391c6598e2f0b8a02b41fe80431c4901c604084710402014c19685e500d6282435b86a903e101a6357806880d700dc44140698d6e056a029c0d500a5016e6dc85e51c5d014e049820111f200f402180370bfa381c6598e251c8e31344348db900b6014c35786b7168a2392029c093006e00f46268cb3004a391c0218e250b160fa43a887c50bfa08044348db90bca38bc2e285dd0cda))) (q (q (ReplayFast.packedGroup 6 0xc9288663001a2a12001d2510cc6010c00180050d72009495988e7158a48dc0304005a4a20902001d2510cc6285c000c001020e000a000c0030002075c00340018032430400a8005008600040048d031c523834185802680133dc4003826124a23dbc2b8824f0032430400a8005002e00246068d0d19d21664025817503822ca200bc01918a239246bb8e1b009605d4594828b053a46bc6de40099e161d3c361874d07a63dc40038261049e00648608015000206fc013830b0206359c6d985a31a9218a476b40078032430400a80050086001c0aa8e0b1bf603747038df9060a061a003c0090006006400a832d000a4b243318016800b45b4001c0010032001403e80150086009c0068003256600fc857859b000200140158019008601f400a8027001a000c95991f1007e49447c384b1000e3922015c01900fa005433188d90065001e0028019029e00544fb87d30e9e1b0c3a6824f00560b2c65b82951c3602e40038031109e16ec0d18e0b04c20082018c22300520f4c00c814f002a27dc2ed85d7006209846bb85a3026206ac025805501560b9c35e40318002006433188d90306382a015c09505d900160028001003242f48148c7d049e01f400a8a392306010c5108c0d1a06162c1f4874d0eae1d3c35f87590da61b7c3618d0d0836107c1c4802b034200c201ac26100ae33a2018c45300323034510828d00e6434440a8d0504c2022c2138ce90162033c02d8636805700d4028400580e600ec002802b027200640c0817f008600e40dc9251002a2e0c59a831f18a20a3414a80df021a00c461e4039803209fc40a8039049e26a446c8e07244a359201dc005005604e4000807302fe053c0219029049e165c00c8015007649441308b830082200460e8047043e168c91285d700aa194c30b8644807700648c18814800b00640048005194e060400a8001008a32dc32d86630075011600c918300350026000807c800b0064928801a80031aac35382b7000200140ed4001800a013c004801922da31f4353800102aa00140398349020100260008019001e0c140e181f7029e00c451c4001800a19b402980590012031400c81b9002a003c2c4801318fa28e40009251008600c460689511a0633f48ef82230c361d4c3a787510f921b0c3e2805d008a331c31880c680bb006468180150b12175c02a85ad0b5e4acc3f94059803206e400a8053065a19b431380591a1a07dc63e828d24a2010c8148311181a2884681824f04c21cac2a48ce91e8606ac7b2863680b3006400a829522da31f2029c005009f42f40048158808f30745e88bfe8007000c277403b8006050201bc003141500d600180c88067000c03c402780060532012c0031b3500760218cb7096a2ff46598139195622541e9812b0e9a1d4c3a781370f921b0c652801d195e04d465980491a92322a00ec6190cae43648678407194a329c0a7801510d601fc645401b980601ca00bc00303ee01e2009c043001e0c2c1be83051a1a005c03f8ce90b46012444a81130e32340a006c0030012053c006802500320054013802500322364001800d004a00240a78019002a006c1a88393002600740eb89ce803b006400e89ce8027000c0128009029e006400a801b06a20e4c4e78003004a00240a78019002a006c1a8839306860f143a1872f02720c34170800d0ca60ed40ee8541043241f40dd815306ba119c1bd85e5002621f40a8809f02e2010c3f89010804b00f40018009029e005400d89f5004a00cc0508343186a382a019c6b1001900be4ea8122804b000c004814f002a003401280278d620282012c0030012006c507862f001e0cb44fa8a0b028e33743a1872f072e04e4188401b8d720036004814f001a00f400a801b004a009c3024025807a0cb400181e7029e005408b89f50fda14640da800303ce053c00a811706fa0ed45078ad10f7a14748e98a068037003402180090036000c01e80f302be053c00a8117065a494420d840307fe00941a887ed0a3213745bf80e1007e404477d857320ae2fe40cc80a314d900960018117004a009c05084f315d5009e001835506b204ec09640258006176c3598b268037114c00d400d800600f4004814f002a198c46c80a0801300f435386ab000a0314006800900861a3c269401ba4a2107a006c00d000a006c0128cb719622bc432b8cb2804b04040128e450cae3902012c37f00a2073c28f80af0265006e001800d000a130c0128f531e4a0f041ff81ef003500960078c5912a2195c0804009807a053c34c80090a3203fc35380050d5a00944e78003036e013a012c003034a040465b8ca9061606dc43d897101ae05b2006c539004a1aac0068698804b009c2468025000a3e02013c539212e1ab40ee40258a7208c2007c0431c5239242c3812f005e0f4c0128027060a005c70d81b900fe0b8400a8d77043e003c01d925103663144719804b125201b4332874d041204f40a186bd011e01ba007c0151c9204bc714802f0b46161c65b924b052a069c56392250e9a1d440ef85ff1dd202dc005800f0106022c0428b291b7a0a4471982a10b9e151c38e8c090209009e013814f0029009e01a82e1004e0df40218e291c92161c09780dd1b7a171c2e98e29005e32dc165803301121fec0ef866b0352424c3f7867e806b009c6de812f000e0bec70581b9002a) (ReplayFast.packedGroup 4 0x39241e984b10052087c011803b0b4a0272008c653002a27dc0008037003238a46b48169188637b40238d490602186c17287b71642004477491e11c3a06b48ca40198ca6005400080270e9e1d4436187c51f0a159c2d185e31aee0394258801f048a00ac0b58044802f38946268d0d1ae6162c016400d8ca6001e004800500e6010c0018261037200545c182050b164acc0a1916d00690016004824f000e00140218dfb002e003485e803100e5003600088d91c1612c40068a16802f010c6fd814f1c0e0dc433186a7217a07241c18154800f002400b822f000200dc316922f004a198c3538313008201342fc8003008642f420f881508a6006446582bf072e001a012c02f0049008e25891e70076008c3a6403b8ff615ac5474035800630346868c7d1a0600d4925401f8cae0ef417683e5130a19bc3ab87510ace167c2ce85a3003e1b7c3e285df183a322c38f80290075011e62185451ad100ae591802a808b35f40154041847e00aa018c03102a900ee08d80cd01a202ca019c13b006500e618d8038804717540114039809200ce0008994806305fc002402b8002272a013d24b0fa62ffa012d29b11950066000819c802f000c13440098002276a003c5f9041e192c0cd81bd0e7e160c2a28c90800b0734001d18324a2000c01e88d88007)) (q (ReplayFast.packedGroup 3 0x747b385811fc2004c0018001006e00cc01c81cb1cba12240bf819f03a1001e13f8005807a0024002800304c2010c006800701c2014c85e8001141a002c61a8e48801700845fe81b9002a27dc32b8c511c52015c9254007808600141308003037200541278017001200140dc80150b0600341ae83130086000c1308001006e093c008800f22da00d400d80070b5a002c6b48c4300961b44893400b804e1d347748073096600040bf813f183a149c005823a8023195c003400d8012010c001841f08a6106c0028261037200540008037049e194c1ab83cf001a038402990bd202200fc7fa89f70ade00447128c4d1ae6) (ReplayFast.packedGroup 1 0x435c80028003000430286b300070014001898f000d000e004800523e200f4814800f0452017c18180071ee2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24746 : (runProg 6 (evenMask 217) (s24746,get4 s24746 0) p24746).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H4 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 23] [30] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6309 := (m.poolC false [20, 33] [30] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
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
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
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
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h38 h44 h76 h82 h86 h88 h90 h100 h102 h108 h116 h128
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u95 := (R u128 (R u127 Z3252 127) 128)
  have u64 := (R u128 Z3264 128)
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s24746 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3884,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u15 Z759 15),(R (R (R Z5382 u38 38) u86 86) u102 102),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u100 Z1797 100),Z6719,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2871,(R Z7505 u88 88),Z2871,Z2871⟩⟩,⟨⟨(R Z188 u76 76),Z4827,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R (R Z1074 u81 81) u86 86),(R (R (R Z5555 u38 38) u90 90) u102 102),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z2108,Z6890,Z2108,Z2108⟩,⟨(R Z3201 u64 64),Z7684,(R Z3201 u64 64),(R Z3201 u64 64)⟩⟩,⟨⟨Z380,(R Z5008 u76 76),Z380,Z380⟩,⟨Z1295,Z5819,Z1295,Z1295⟩,⟨(R u44 (R Z2263 u36 36) 44),(R Z7084 u88 88),(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,Z3463⟩,⟨⟨(R u44 Z581 44),(R (R Z5163 u38 38) u102 102),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1502,Z6309,Z1502,Z1502⟩,⟨Z2541,(R Z7340 u116 116),Z2541,Z2541⟩,Z3697⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),(R (R Z4737 u76 76) u90 90),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5413 u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1871,Z6767,Z1871,Z1871⟩,⟨(R u113 Z2947 113),(R Z7525 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4875 u38 38) u102 102),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1153,Z5636,Z1153,Z1153⟩,⟨Z2142,(R Z6943 u116 116),Z2142,Z2142⟩,⟨(R u63 Z3242 63),Z7752,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u1 Z423 1),(R Z5033 u76 76),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1381,Z5850,Z1381,Z1381⟩,⟨Z2354,Z7116,Z2354,Z2354⟩,Z3542⟩,⟨⟨Z671,(R Z5224 u90 90),Z671,Z671⟩,⟨Z1518,(R Z6399 u88 88),Z1518,Z1518⟩,⟨(R u49 Z2597 49),Z7386,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4761,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z949,(R (R Z5477 u38 38) u102 102),Z949,Z949⟩,⟨Z2003,(R Z6795 u88 88),Z2003,Z2003⟩,⟨Z3003,(R (R Z7561 u88 88) u116 116),Z3003,Z3003⟩⟩,⟨⟨(R Z295 u102 102),(R Z4934 u76 76),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1191,Z5726,Z1191,Z1191⟩,⟨Z2168,Z6978,Z2168,Z2168⟩,⟨Z3319,(R Z7852 u116 116),Z3319,Z3319⟩⟩,⟨⟨Z472,Z5062,Z472,Z472⟩,⟨Z1406,Z6015,Z1406,Z1406⟩,⟨Z2387,Z7151,Z2387,Z2387⟩,Z3615⟩,⟨⟨Z706,Z5307,Z706,Z706⟩,⟨Z1617,(R Z6559 u116 116),Z1617,Z1617⟩,⟨(R u49 Z2701 49),Z7422,(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4792 u86 86),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u82 Z998 82),(R Z5510 u90 90),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R (R Z2053 u36 36) u38 38),Z6835,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u128 Z3110 128),Z7632,(R u128 Z3110 128),(R u128 Z3110 128)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4963 u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1235,(R (R Z5801 u38 38) u102 102),Z1235,Z1235⟩,⟨(R u44 Z2191 44),Z7021,(R u44 Z2191 44),(R u44 Z2191 44)⟩,Z3392⟩,⟨⟨(R u15 Z513 15),(R Z5112 u90 90),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R (R Z1446 u76 76) u90 90),Z6095,(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u49 Z2509 49),Z7305,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3649⟩,⟨⟨Z722,(R (R Z5337 u86 86) u90 90),Z722,Z722⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6643 u116 116),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2777 u38 38),(R Z7471 u116 116),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4087 u38 38) u76 76) u102 102),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u15 Z763 15),(R (R (R Z5386 u38 38) u86 86) u102 102),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1808,Z6730,Z1808,Z1808⟩,⟨(R Z2880 u64 64),(R Z7510 u88 88),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u1 Z200 1),Z4852,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1084,(R Z5568 u90 90),Z1084,Z1084⟩,⟨Z2113,Z6917,Z2113,Z2113⟩,⟨(R u128 Z3216 128),Z7693,(R u128 Z3216 128),(R u128 Z3216 128)⟩⟩,⟨⟨Z392,(R (R (R Z5021 u38 38) u76 76) u102 102),Z392,Z392⟩,⟨Z1304,Z5825,Z1304,Z1304⟩,⟨Z2318,(R Z7089 u88 88),Z2318,Z2318⟩,Z3498⟩,⟨⟨(R u15 Z622 15),Z5176,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1506,Z6323,Z1506,Z1506⟩,⟨(R u49 Z2546 49),Z7349,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3725⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4742 u38 38) u76 76) u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R u82 (R Z912 u81 81) 82) u86 86) u90 90),(R Z5420 u90 90),(R (R (R u82 (R Z912 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z912 u81 81) 82) u86 86) u90 90)⟩,⟨(R Z1896 u38 38),Z6773,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2969,(R Z7530 u88 88),Z2969,Z2969⟩⟩,⟨⟨Z249,Z4890,Z249,Z249⟩,⟨(R (R (R Z1177 u88 88) u95 95) u119 119),Z5660,(R (R (R Z1177 u88 88) u95 95) u119 119),(R (R (R Z1177 u88 88) u95 95) u119 119)⟩,⟨Z2146,(R Z6948 u88 88),Z2146,Z2146⟩,⟨(R u128 (R u127 Z3292 127) 128),Z7764,(R u128 (R u127 Z3292 127) 128),(R u128 (R u127 Z3292 127) 128)⟩⟩,⟨⟨(R u65 Z440 65),(R Z5039 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1392 u95 95) u123 123),Z5858,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨Z2364,Z7121,Z2364,Z2364⟩,Z3553⟩,⟨⟨Z689,Z5262,Z689,Z689⟩,⟨Z1530,Z6467,Z1530,Z1530⟩,⟨(R u49 Z2610 49),Z7394,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4770 u90 90),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z966 u81 81),Z5484,(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2016,(R Z6800 u88 88),Z2016,Z2016⟩,⟨(R Z3016 u90 90),(R (R Z7565 u88 88) u116 116),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R (R Z4940 u76 76) u86 86),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1195,(R (R Z5789 u38 38) u102 102),Z1195,Z1195⟩,⟨Z2172,Z6982,Z2172,Z2172⟩,Z3325⟩,⟨⟨Z482,(R Z5076 u86 86),Z482,Z482⟩,⟨Z1410,Z6031,Z1410,Z1410⟩,⟨(R Z2398 u102 102),Z7159,(R Z2398 u102 102),(R Z2398 u102 102)⟩,Z3619⟩,⟨⟨Z710,(R Z5316 u86 86),Z710,Z710⟩,⟨(R Z1630 u64 64),Z6579,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u49 Z2719 49),(R Z7431 u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3823⟩⟩,⟨⟨⟨Z149,(R Z4799 u90 90),Z149,Z149⟩,⟨(R (R Z1021 u88 88) u116 116),(R (R (R Z5523 u38 38) u90 90) u102 102),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨(R u100 Z2062 100),(R Z6845 u116 116),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u63 Z3127 63),Z7641,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z353,(R (R (R (R Z4970 u38 38) u76 76) u90 90) u102 102),Z353,Z353⟩,⟨Z1259,(R (R Z5805 u38 38) u102 102),Z1259,Z1259⟩,⟨(R (R (R Z2238 u108 108) u111 111) u123 123),(R Z7054 u88 88),(R (R (R Z2238 u108 108) u111 111) u123 123),(R (R (R Z2238 u108 108) u111 111) u123 123)⟩,Z3397⟩,⟨⟨(R u79 Z550 79),(R (R Z5139 u38 38) u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1470,Z6119,Z1470,Z1470⟩,⟨(R u49 Z2515 49),(R Z7310 u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3666⟩,⟨⟨(R u15 Z731 15),(R Z5350 u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1735 u36 36) u38 38),Z6667,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R Z2801 u86 86),(R Z7489 u88 88),(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4593 u38 38) u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u15 Z767 15),(R Z5393 u86 86),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u100 Z1851 100),Z6737,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R Z2885 u64 64),(R Z7515 u88 88),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u1 Z213 1),Z4857,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1091,(R (R Z5599 u38 38) u102 102),Z1091,Z1091⟩,⟨Z2134,Z6925,Z2134,Z2134⟩,⟨Z3220,Z7716,Z3220,Z3220⟩⟩,⟨⟨(R Z402 u88 88),(R (R (R Z5025 u38 38) u76 76) u102 102),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R Z1314 u18 18),Z5830,(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨(R (R Z2342 u111 111) u125 125),(R Z7094 u88 88),(R (R Z2342 u111 111) u125 125),(R (R Z2342 u111 111) u125 125)⟩,Z3521⟩,⟨⟨(R u79 Z646 79),(R (R Z5194 u86 86) u90 90),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1510,(R Z6371 u88 88),Z1510,Z1510⟩,⟨(R u113 Z2573 113),Z7355,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3732⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4748 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z922,Z5443,Z922,Z922⟩,⟨(R Z1918 u102 102),Z6778,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2981,(R Z7544 u88 88),Z2981,Z2981⟩⟩,⟨⟨(R Z269 u38 38),Z4902,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1183,(R (R Z5717 u38 38) u102 102),Z1183,Z1183⟩,⟨(R u44 Z2150 44),(R Z6955 u88 88),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u128 (R u127 Z3296 127) 128),Z7768,(R u128 (R u127 Z3296 127) 128),(R u128 (R u127 Z3296 127) 128)⟩⟩,⟨⟨(R u65 Z449 65),(R Z5044 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1396,Z5955,Z1396,Z1396⟩,⟨Z2371,Z7127,Z2371,Z2371⟩,Z3572⟩,⟨⟨Z693,Z5267,Z693,Z693⟩,⟨(R Z1549 u90 90),Z6503,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨Z2658,(R Z7399 u88 88),Z2658,Z2658⟩,Z3765⟩⟩,⟨⟨⟨Z113,Z4780,Z113,Z113⟩,⟨Z976,Z5490,Z976,Z976⟩,⟨(R (R Z2029 u111 111) u119 119),(R Z6805 u88 88),(R (R Z2029 u111 111) u119 119),(R (R Z2029 u111 111) u119 119)⟩,⟨(R u63 Z3025 63),(R Z7575 u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z4948 u76 76) u86 86),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1199,(R (R Z5793 u38 38) u102 102),Z1199,Z1199⟩,⟨Z2182,Z6991,Z2182,Z2182⟩,Z3357⟩,⟨⟨Z492,(R Z5085 u86 86),Z492,Z492⟩,⟨Z1414,Z6059,Z1414,Z1414⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7169,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3635⟩,⟨⟨Z714,(R Z5324 u86 86),Z714,Z714⟩,⟨(R (R Z1653 u88 88) u95 95),Z6599,(R (R Z1653 u88 88) u95 95),(R (R Z1653 u88 88) u95 95)⟩,⟨(R (R Z2750 u119 119) u125 125),Z7437,(R (R Z2750 u119 119) u125 125),(R (R Z2750 u119 119) u125 125)⟩,Z3829⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4810,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1048,(R Z5535 u90 90),Z1048,Z1048⟩,⟨(R u100 Z2073 100),Z6873,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z3185,Z7650,Z3185,Z3185⟩⟩,⟨⟨Z366,(R Z4980 u76 76),Z366,Z366⟩,⟨(R (R Z1282 u81 81) u90 90),(R (R Z5809 u38 38) u102 102),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R u44 Z2246 44),Z7067,(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z3420⟩,⟨⟨(R u79 Z557 79),Z5146,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1481,Z6143,Z1481,Z1481⟩,⟨(R u113 Z2526 113),(R Z7316 u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3686⟩,⟨⟨(R u15 Z741 15),(R Z5359 u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u100 Z1753 100),Z6699,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z7497 u88 88),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4733 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u79 Z788 79),(R Z5402 u86 86),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R u100 Z1867 100) u116 116),Z6747,(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨(R u49 Z2920 49),(R Z7520 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4871 u38 38) u102 102),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1100,(R (R Z5618 u38 38) u102 102),Z1100,Z1100⟩,⟨(R u44 Z2138 44),(R Z6932 u88 88),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R Z3228 u125 125),(R Z7730 u116 116),(R Z3228 u125 125),(R Z3228 u125 125)⟩⟩,⟨⟨Z406,(R Z5029 u76 76),Z406,Z406⟩,⟨Z1366,Z5841,Z1366,Z1366⟩,⟨Z2348,Z7108,Z2348,Z2348⟩,Z3531⟩,⟨⟨(R u79 Z657 79),(R Z5205 u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1514,(R (R Z6389 u88 88) u116 116),Z1514,Z1514⟩,⟨(R u113 (R u82 Z2577 82) 113),(R Z7374 u116 116),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4753,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z940,Z5462,Z940,Z940⟩,⟨Z1977,(R Z6790 u116 116),Z1977,Z1977⟩,⟨Z2989,(R Z7551 u88 88),Z2989,Z2989⟩⟩,⟨⟨(R Z273 u38 38),(R Z4918 u76 76),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1187,(R (R Z5721 u38 38) u102 102),Z1187,Z1187⟩,⟨Z2154,Z6960,Z2154,Z2154⟩,⟨(R u128 (R u127 Z3300 127) 128),Z7832,(R u128 (R u127 Z3300 127) 128),(R u128 (R u127 Z3300 127) 128)⟩⟩,⟨⟨Z459,(R Z5052 u76 76),Z459,Z459⟩,⟨Z1400,Z5991,Z1400,Z1400⟩,⟨Z2380,Z7135,Z2380,Z2380⟩,Z3593⟩,⟨⟨Z702,(R (R Z5281 u38 38) u102 102),Z702,Z702⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6539,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2671 u36 36),(R (R Z7408 u88 88) u116 116),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4784 u86 86),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z980,Z5503,Z980,Z980⟩,⟨Z2040,Z6819,Z2040,Z2040⟩,⟨Z3086,Z7611,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z334 79),(R Z4955 u76 76),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1204,(R (R Z5797 u38 38) u102 102),Z1204,Z1204⟩,⟨(R Z2186 u108 108),Z6999,(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3375⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z5104 u90 90),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1438,Z6075,Z1438,Z1438⟩,⟨(R Z2478 u64 64),(R Z7293 u88 88),(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3642⟩,⟨⟨Z718,(R (R Z5329 u86 86) u90 90),Z718,Z718⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6623,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2764,Z7445,Z2764,Z2764⟩,Z3842⟩⟩,⟨⟨⟨(R u100 Z174 100),(R Z4815 u90 90),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1065,(R (R (R Z5551 u38 38) u90 90) u102 102),Z1065,Z1065⟩,⟨Z2083,Z6883,Z2083,Z2083⟩,⟨Z3197,Z7671,Z3197,Z3197⟩⟩,⟨⟨Z376,(R Z4989 u76 76),Z376,Z376⟩,⟨Z1289,(R (R Z5813 u38 38) u102 102),Z1289,Z1289⟩,⟨(R u44 Z2254 44),Z7080,(R u44 Z2254 44),(R u44 Z2254 44)⟩,Z3452⟩,⟨⟨(R u44 Z574 44),(R (R Z5159 u38 38) u102 102),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R (R Z1497 u95 95) u125 125),Z6163,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨(R u113 Z2531 113),(R Z7329 u116 116),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3691⟩,⟨⟨(R u79 Z747 79),(R Z5369 u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1787 u36 36),Z6713,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u63 Z2815 63),(R Z7501 u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3885,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u15 Z760 15),(R (R (R Z5383 u38 38) u86 86) u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u100 Z1798 100),Z6720,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2872,(R Z7506 u88 88),Z2872,Z2872⟩⟩,⟨⟨Z194,(R (R Z4829 u38 38) u102 102),Z194,Z194⟩,⟨Z1078,(R (R (R Z5556 u38 38) u90 90) u102 102),Z1078,Z1078⟩,⟨Z2109,Z6894,Z2109,Z2109⟩,⟨(R Z3203 u64 64),(R Z7685 u116 116),(R Z3203 u64 64),(R Z3203 u64 64)⟩⟩,⟨⟨Z383,(R Z5009 u76 76),Z383,Z383⟩,⟨Z1298,Z5822,Z1298,Z1298⟩,⟨(R u44 (R Z2264 u36 36) 44),(R Z7085 u88 88),(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,Z3464⟩,⟨⟨(R u44 Z585 44),(R (R Z5164 u38 38) u102 102),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1503,Z6311,Z1503,Z1503⟩,⟨(R u49 Z2542 49),Z7341,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3699⟩⟩,⟨⟨⟨Z35,(R Z4738 u76 76),Z35,Z35⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5414 u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1892 u38 38),Z6768,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2958 113),(R Z7527 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4886,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1154,Z5650,Z1154,Z1154⟩,⟨Z2143,Z6944,Z2143,Z2143⟩,⟨(R u63 Z3244 63),Z7755,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u1 Z426 1),(R Z5036 u76 76),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1388 u95 95),Z5851,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2358,Z7117,Z2358,Z2358⟩,Z3543⟩,⟨⟨Z676,(R Z5232 u90 90),Z676,Z676⟩,⟨Z1519,Z6415,Z1519,Z1519⟩,⟨(R u49 Z2598 49),Z7387,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3758⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z4765,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z950,(R (R Z5478 u38 38) u102 102),Z950,Z950⟩,⟨Z2004,(R Z6796 u88 88),Z2004,Z2004⟩,⟨Z3008,(R Z7562 u88 88),Z3008,Z3008⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R (R Z4937 u76 76) u86 86),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1192,Z5735,Z1192,Z1192⟩,⟨Z2169,(R Z6979 u116 116),Z2169,Z2169⟩,Z3320⟩,⟨⟨Z475,Z5070,Z475,Z475⟩,⟨Z1407,(R Z6019 u116 116),Z1407,Z1407⟩,⟨Z2393,(R Z7155 u116 116),Z2393,Z2393⟩,Z3616⟩,⟨⟨Z707,Z5310,Z707,Z707⟩,⟨Z1627,Z6563,Z1627,Z1627⟩,⟨(R u49 Z2705 49),Z7423,(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3811⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4795 u86 86),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u82 Z999 82),(R Z5514 u90 90),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R Z2055 u36 36),(R Z6836 u116 116),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R (R (R Z3121 u108 108) u116 116) u123 123),Z7633,(R (R (R Z3121 u108 108) u116 116) u123 123),(R (R (R Z3121 u108 108) u116 116) u123 123)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4964 u76 76),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1236,(R (R Z5802 u38 38) u102 102),Z1236,Z1236⟩,⟨Z2230,(R Z7034 u116 116),Z2230,Z2230⟩,Z3393⟩,⟨⟨(R u15 Z518 15),(R (R Z5118 u38 38) u102 102),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1447,Z6099,Z1447,Z1447⟩,⟨(R u49 Z2510 49),(R Z7307 u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3661⟩,⟨⟨Z723,(R Z5341 u86 86),Z723,Z723⟩,⟨Z1712,Z6647,Z1712,Z1712⟩,⟨(R Z2778 u38 38),Z7472,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z4088 u38 38) u76 76) u102 102),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u15 Z764 15),(R (R (R Z5387 u38 38) u86 86) u102 102),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1817,Z6732,Z1817,Z1817⟩,⟨(R Z2881 u64 64),(R Z7511 u88 88),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u1 Z201 1),Z4853,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1085,(R Z5569 u90 90),Z1085,Z1085⟩,⟨Z2115,(R Z6918 u88 88),Z2115,Z2115⟩,⟨(R u128 Z3217 128),(R Z7694 u116 116),(R u128 Z3217 128),(R u128 Z3217 128)⟩⟩,⟨⟨Z394,(R (R (R Z5022 u38 38) u76 76) u102 102),Z394,Z394⟩,⟨Z1307,Z5826,Z1307,Z1307⟩,⟨Z2319,(R Z7091 u88 88),Z2319,Z2319⟩,Z3501⟩,⟨⟨(R u15 Z630 15),Z5189,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1507,(R Z6339 u116 116),Z1507,Z1507⟩,⟨(R u49 Z2547 49),(R Z7350 u116 116),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3726⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4744 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R (R Z5422 u38 38) u90 90) u102 102),(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨Z1897,Z6775,Z1897,Z1897⟩,⟨Z2972,(R Z7537 u88 88),Z2972,Z2972⟩⟩,⟨⟨Z250,Z4892,Z250,Z250⟩,⟨(R (R (R Z1179 u88 88) u95 95) u119 119),(R (R Z5673 u38 38) u102 102),(R (R (R Z1179 u88 88) u95 95) u119 119),(R (R (R Z1179 u88 88) u95 95) u119 119)⟩,⟨(R u44 Z2147 44),(R Z6949 u88 88),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u128 (R u127 Z3293 127) 128),Z7765,(R u128 (R u127 Z3293 127) 128),(R u128 (R u127 Z3293 127) 128)⟩⟩,⟨⟨(R u65 Z441 65),(R Z5040 u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1393 u95 95) u123 123),Z5860,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨Z2367,Z7124,Z2367,Z2367⟩,Z3563⟩,⟨⟨Z690,Z5264,Z690,Z690⟩,⟨Z1536,(R Z6483 u116 116),Z1536,Z1536⟩,⟨(R u113 Z2636 113),(R Z7395 u116 116),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4773,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z967 u81 81),Z5485,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R (R Z2024 u111 111) u119 119),(R Z6802 u88 88),(R (R Z2024 u111 111) u119 119),(R (R Z2024 u111 111) u119 119)⟩,⟨(R Z3017 u90 90),(R Z7566 u88 88),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨Z300,(R (R Z4941 u76 76) u86 86),Z300,Z300⟩,⟨Z1196,(R (R Z5790 u38 38) u102 102),Z1196,Z1196⟩,⟨Z2179,Z6985,Z2179,Z2179⟩,Z3343⟩,⟨⟨Z483,(R Z5077 u86 86),Z483,Z483⟩,⟨Z1411,Z6043,Z1411,Z1411⟩,⟨(R Z2400 u102 102),Z7162,(R Z2400 u102 102),(R Z2400 u102 102)⟩,Z3620⟩,⟨⟨Z711,(R (R (R Z5318 u38 38) u86 86) u102 102),Z711,Z711⟩,⟨(R Z1631 u64 64),Z6587,(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R u113 Z2732 113),Z7432,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3826⟩⟩,⟨⟨⟨Z158,Z4802,Z158,Z158⟩,⟨Z1023,(R Z5525 u90 90),Z1023,Z1023⟩,⟨(R u100 Z2063 100),Z6847,(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨(R u63 Z3128 63),Z7642,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z354,(R (R Z4972 u76 76) u90 90),Z354,Z354⟩,⟨Z1260,(R (R Z5806 u38 38) u102 102),Z1260,Z1260⟩,⟨(R (R (R Z2240 u108 108) u111 111) u123 123),Z7057,(R (R (R Z2240 u108 108) u111 111) u123 123),(R (R (R Z2240 u108 108) u111 111) u123 123)⟩,Z3399⟩,⟨⟨(R u79 Z551 79),Z5141,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1471,Z6131,Z1471,Z1471⟩,⟨(R u49 Z2518 49),(R Z7311 u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3670⟩,⟨⟨(R u15 Z732 15),(R Z5352 u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1736 u36 36),Z6671,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z7490 u88 88),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4595 u38 38) u102 102),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u15 Z768 15),(R Z5399 u86 86),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u100 Z1857 100),Z6738,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u128 Z2899 128),(R Z7516 u88 88),(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u65 Z221 65),Z4858,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1092,Z5601,Z1092,Z1092⟩,⟨Z2135,(R Z6929 u116 116),Z2135,Z2135⟩,⟨Z3221,Z7717,Z3221,Z3221⟩⟩,⟨⟨(R Z403 u88 88),(R (R (R Z5026 u38 38) u76 76) u102 102),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1341,Z5831,Z1341,Z1341⟩,⟨(R (R Z2344 u111 111) u125 125),Z7103,(R (R Z2344 u111 111) u125 125),(R (R Z2344 u111 111) u125 125)⟩,Z3524⟩,⟨⟨(R u79 Z647 79),(R Z5197 u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1511,(R Z6375 u88 88),Z1511,Z1511⟩,⟨(R u113 (R u82 Z2574 82) 113),(R Z7359 u116 116),(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4749 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z934,(R (R Z5455 u38 38) u102 102),Z934,Z934⟩,⟨(R Z1919 u102 102),(R Z6779 u88 88),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2984,(R Z7545 u88 88),Z2984,Z2984⟩⟩,⟨⟨(R Z270 u38 38),Z4903,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1184,(R (R Z5718 u38 38) u102 102),Z1184,Z1184⟩,⟨(R u44 Z2151 44),(R (R Z6956 u88 88) u116 116),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u128 (R u127 Z3297 127) 128),Z7829,(R u128 (R u127 Z3297 127) 128),(R u128 (R u127 Z3297 127) 128)⟩⟩,⟨⟨(R u65 Z450 65),(R Z5045 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1397,Z5959,Z1397,Z1397⟩,⟨Z2375,Z7131,Z2375,Z2375⟩,Z3575⟩,⟨⟨Z694,(R (R Z5277 u38 38) u102 102),Z694,Z694⟩,⟨(R (R Z1551 u86 86) u90 90),Z6507,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨Z2665,(R Z7400 u88 88),Z2665,Z2665⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4781,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z977,Z5492,Z977,Z977⟩,⟨Z2030,(R Z6815 u116 116),Z2030,Z2030⟩,⟨Z3071,Z7577,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4949 u76 76) u86 86),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1200,(R (R Z5794 u38 38) u102 102),Z1200,Z1200⟩,⟨(R Z2183 u108 108),Z6993,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3359⟩,⟨⟨Z503,(R Z5087 u86 86),Z503,Z503⟩,⟨Z1425,Z6063,Z1425,Z1425⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7170 u116 116),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3637⟩,⟨⟨Z715,(R Z5325 u86 86),Z715,Z715⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6603,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2753,Z7440,Z2753,Z2753⟩,Z3830⟩⟩,⟨⟨⟨(R Z166 u36 36),Z4811,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1049,(R Z5538 u90 90),Z1049,Z1049⟩,⟨(R u100 Z2074 100),(R Z6878 u116 116),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z3194,Z7651,Z3194,Z3194⟩⟩,⟨⟨Z369,(R (R (R Z4982 u38 38) u76 76) u102 102),Z369,Z369⟩,⟨(R (R Z1283 u81 81) u90 90),(R (R Z5810 u38 38) u102 102),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R u44 Z2248 44),(R Z7068 u88 88),(R u44 Z2248 44),(R u44 Z2248 44)⟩,Z3433⟩,⟨⟨(R Z562 u76 76),Z5147,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1494 u95 95),Z6147,(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u113 Z2527 113),(R (R Z7317 u88 88) u116 116),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3688⟩,⟨⟨(R u79 Z742 79),(R Z5361 u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1763 u102 102),(R Z6703 u116 116),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u63 Z2808 63),(R (R Z7498 u88 88) u116 116),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4734 u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u79 Z792 79),(R Z5405 u86 86),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R (R (R u100 Z1868 100) u108 108) u116 116),Z6764,(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116)⟩,⟨(R u49 Z2921 49),(R Z7521 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4872 u38 38) u102 102),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1102 u18 18),(R (R Z5621 u38 38) u102 102),(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨(R u44 Z2139 44),Z6934,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u63 Z3238 63),(R Z7731 u116 116),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u1 Z408 1),(R Z5030 u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1369,Z5847,Z1369,Z1369⟩,⟨Z2349,Z7111,Z2349,Z2349⟩,Z3536⟩,⟨⟨(R u79 Z658 79),(R Z5206 u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1515,(R (R Z6391 u88 88) u116 116),Z1515,Z1515⟩,⟨Z2594,(R Z7380 u116 116),Z2594,Z2594⟩,Z3742⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R Z4754 u90 90),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z941,Z5463,Z941,Z941⟩,⟨Z1998,Z6791,Z1998,Z1998⟩,⟨Z2990,(R (R Z7554 u88 88) u116 116),Z2990,Z2990⟩⟩,⟨⟨Z275,(R Z4919 u76 76),Z275,Z275⟩,⟨Z1188,(R (R Z5722 u38 38) u102 102),Z1188,Z1188⟩,⟨Z2155,Z6970,Z2155,Z2155⟩,⟨(R u128 Z3316 128),Z7839,(R u128 Z3316 128),(R u128 Z3316 128)⟩⟩,⟨⟨Z460,(R Z5054 u76 76),Z460,Z460⟩,⟨Z1401,Z5995,Z1401,Z1401⟩,⟨Z2381,Z7136,Z2381,Z2381⟩,Z3595⟩,⟨⟨Z703,(R (R Z5282 u38 38) u102 102),Z703,Z703⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6543,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2672 u36 36),(R Z7409 u88 88),(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4785 u86 86) u90 90),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z987,Z5504,Z987,Z987⟩,⟨Z2050,(R Z6826 u116 116),Z2050,Z2050⟩,⟨(R u44 Z3087 44),Z7616,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u79 Z335 79),(R (R (R Z4957 u38 38) u76 76) u102 102),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1205,(R (R Z5798 u38 38) u102 102),Z1205,Z1205⟩,⟨Z2187,Z7000,Z2187,Z2187⟩,Z3376⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R (R Z5106 u38 38) u90 90) u102 102),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R (R Z1441 u76 76) u90 90),Z6079,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u128 Z2494 128),Z7296,(R u128 Z2494 128),(R u128 Z2494 128)⟩,Z3644⟩,⟨⟨Z719,(R (R (R (R Z5331 u38 38) u86 86) u90 90) u102 102),Z719,Z719⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6627,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2768,Z7446,Z2768,Z2768⟩,Z3843⟩⟩,⟨⟨⟨Z179,(R Z4819 u90 90),Z179,Z179⟩,⟨(R (R Z1070 u81 81) u86 86),(R (R (R Z5552 u38 38) u90 90) u102 102),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z2096,Z6886,Z2096,Z2096⟩,⟨(R Z3198 u64 64),Z7672,(R Z3198 u64 64),(R Z3198 u64 64)⟩⟩,⟨⟨Z377,(R (R (R Z4993 u38 38) u76 76) u102 102),Z377,Z377⟩,⟨Z1291,(R (R Z5814 u38 38) u102 102),Z1291,Z1291⟩,⟨(R u44 Z2255 44),Z7081,(R u44 Z2255 44),(R u44 Z2255 44)⟩,Z3456⟩,⟨⟨Z576,(R (R Z5160 u38 38) u102 102),Z576,Z576⟩,⟨(R (R Z1499 u95 95) u125 125),Z6167,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨(R u113 Z2534 113),Z7331,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3692⟩,⟨⟨(R u79 Z748 79),(R Z5370 u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1788 u36 36),Z6715,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u63 Z2826 63),(R Z7502 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3886,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u15 Z761 15),(R (R (R Z5384 u38 38) u86 86) u102 102),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u100 Z1799 100),(R Z6728 u116 116),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2875,(R Z7508 u88 88),Z2875,Z2875⟩⟩,⟨⟨(R u1 Z195 1),Z4836,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1079,(R (R (R Z5557 u38 38) u90 90) u102 102),Z1079,Z1079⟩,⟨Z2110,Z6899,Z2110,Z2110⟩,⟨(R u128 Z3214 128),(R Z7686 u116 116),(R u128 Z3214 128),(R u128 Z3214 128)⟩⟩,⟨⟨Z386,(R Z5010 u76 76),Z386,Z386⟩,⟨Z1300,Z5823,Z1300,Z1300⟩,⟨Z2295,(R Z7087 u88 88),Z2295,Z2295⟩,Z3465⟩,⟨⟨Z586,Z5174,Z586,Z586⟩,⟨Z1504,Z6315,Z1504,Z1504⟩,⟨(R u49 Z2543 49),Z7342,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3701⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4739 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u82 Z906 82),(R Z5415 u86 86),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R Z1893 u38 38),Z6769,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R Z2961 u123 123) u125 125),(R (R Z7528 u88 88) u116 116),(R (R Z2961 u123 123) u125 125),(R (R Z2961 u123 123) u125 125)⟩⟩,⟨⟨Z244,Z4887,Z244,Z244⟩,⟨Z1167,(R (R Z5654 u38 38) u102 102),Z1167,Z1167⟩,⟨Z2144,(R Z6946 u88 88),Z2144,Z2144⟩,⟨(R (R u63 Z3247 63) u64 64),Z7758,(R (R u63 Z3247 63) u64 64),(R (R u63 Z3247 63) u64 64)⟩⟩,⟨⟨(R u65 Z434 65),(R Z5037 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1389 u95 95) u123 123),Z5853,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨Z2360,Z7118,Z2360,Z2360⟩,Z3547⟩,⟨⟨Z682,(R (R Z5238 u38 38) u102 102),Z682,Z682⟩,⟨Z1520,Z6447,Z1520,Z1520⟩,⟨(R u49 Z2607 49),(R Z7392 u116 116),(R u49 Z2607 49),(R u49 Z2607 49)⟩,Z3759⟩⟩,⟨⟨⟨Z88,(R Z4768 u86 86),Z88,Z88⟩,⟨Z951,(R (R Z5479 u38 38) u102 102),Z951,Z951⟩,⟨Z2007,(R Z6798 u88 88),Z2007,Z2007⟩,⟨(R Z3013 u90 90),(R Z7563 u88 88),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R (R (R Z4938 u76 76) u86 86) u90 90),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1193,Z5736,Z1193,Z1193⟩,⟨Z2170,Z6980,Z2170,Z2170⟩,Z3321⟩,⟨⟨Z478,Z5072,Z478,Z478⟩,⟨Z1408,Z6023,Z1408,Z1408⟩,⟨(R Z2395 u102 102),Z7156,(R Z2395 u102 102),(R Z2395 u102 102)⟩,Z3617⟩,⟨⟨Z708,Z5311,Z708,Z708⟩,⟨(R Z1628 u64 64),Z6567,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2706 49),Z7424,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3813⟩⟩,⟨⟨⟨Z141,(R Z4796 u86 86),Z141,Z141⟩,⟨Z1004,(R Z5518 u90 90),Z1004,Z1004⟩,⟨(R (R Z2056 u36 36) u38 38),Z6837,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u63 Z3125 63),Z7639,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4966 u76 76) u90 90),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1238,(R (R Z5803 u38 38) u102 102),Z1238,Z1238⟩,⟨(R (R (R Z2236 u108 108) u111 111) u123 123),(R Z7035 u116 116),(R (R (R Z2236 u108 108) u111 111) u123 123),(R (R (R Z2236 u108 108) u111 111) u123 123)⟩,Z3394⟩,⟨⟨(R u15 Z524 15),(R (R Z5129 u38 38) u102 102),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1452,Z6111,Z1452,Z1452⟩,⟨(R u49 Z2511 49),(R Z7308 u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3663⟩,⟨⟨(R u15 Z728 15),(R (R (R Z5343 u38 38) u86 86) u102 102),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R Z1733 u36 36) u38 38),Z6659,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R Z2779 u38 38),Z7473,(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4517 u38 38) u102 102),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u15 Z765 15),(R (R (R Z5388 u38 38) u86 86) u102 102),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u100 Z1845 100),(R Z6734 u88 88),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R Z2883 u64 64),(R Z7512 u88 88),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u1 Z211 1),Z4855,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1086,(R Z5571 u90 90),Z1086,Z1086⟩,⟨Z2116,Z6920,Z2116,Z2116⟩,⟨(R u128 Z3218 128),Z7695,(R u128 Z3218 128),(R u128 Z3218 128)⟩⟩,⟨⟨(R Z400 u88 88),(R (R (R Z5023 u38 38) u76 76) u102 102),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R Z1309 u18 18),Z5827,(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨Z2326,(R (R Z7092 u88 88) u116 116),Z2326,Z2326⟩,Z3505⟩,⟨⟨(R u15 Z631 15),Z5192,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1508,Z6343,Z1508,Z1508⟩,⟨(R u49 Z2549 49),Z7351,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3727⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4745 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90),(R Z5428 u90 90),(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90)⟩,⟨Z1911,(R Z6776 u116 116),Z1911,Z1911⟩,⟨Z2977,(R Z7539 u88 88),Z2977,Z2977⟩⟩,⟨⟨Z258,Z4899,Z258,Z258⟩,⟨(R (R (R Z1180 u88 88) u95 95) u119 119),(R (R Z5678 u38 38) u102 102),(R (R (R Z1180 u88 88) u95 95) u119 119),(R (R (R Z1180 u88 88) u95 95) u119 119)⟩,⟨(R u44 Z2148 44),(R Z6952 u88 88),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u128 (R u127 Z3294 127) 128),(R Z7766 u116 116),(R u128 (R u127 Z3294 127) 128),(R u128 (R u127 Z3294 127) 128)⟩⟩,⟨⟨(R u65 Z446 65),(R Z5041 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1394,Z5869,Z1394,Z1394⟩,⟨(R Z2369 u38 38),(R Z7125 u116 116),(R Z2369 u38 38),(R Z2369 u38 38)⟩,Z3564⟩,⟨⟨Z691,Z5265,Z691,Z691⟩,⟨(R (R Z1547 u86 86) u90 90),Z6491,(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨Z2652,(R Z7396 u116 116),Z2652,Z2652⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4775 u38 38) u102 102),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z969 u81 81),Z5486,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R (R Z2027 u111 111) u119 119),(R (R Z6803 u88 88) u116 116),(R (R Z2027 u111 111) u119 119),(R (R Z2027 u111 111) u119 119)⟩,⟨(R u63 Z3019 63),Z7567,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u15 Z308 15),(R (R (R (R Z4943 u38 38) u76 76) u86 86) u102 102),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1197,(R (R Z5791 u38 38) u102 102),Z1197,Z1197⟩,⟨Z2180,(R Z6989 u116 116),Z2180,Z2180⟩,Z3351⟩,⟨⟨Z484,(R (R (R Z5079 u38 38) u86 86) u102 102),Z484,Z484⟩,⟨Z1412,(R Z6047 u88 88),Z1412,Z1412⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7167 u116 116),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3632⟩,⟨⟨Z712,(R Z5320 u86 86),Z712,Z712⟩,⟨(R u128 Z1645 128),(R Z6591 u116 116),(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R u113 Z2733 113),Z7433,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3827⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4804 u38 38) u102 102),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1025,(R Z5529 u90 90),Z1025,Z1025⟩,⟨Z2064,(R Z6866 u116 116),Z2064,Z2064⟩,⟨Z3177,Z7646,Z3177,Z3177⟩⟩,⟨⟨Z364,(R (R Z4976 u76 76) u90 90),Z364,Z364⟩,⟨Z1273,(R (R Z5807 u38 38) u102 102),Z1273,Z1273⟩,⟨(R u44 Z2243 44),(R Z7065 u116 116),(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3417⟩,⟨⟨(R u79 Z555 79),Z5144,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1478,Z6135,Z1478,Z1478⟩,⟨(R u49 Z2524 49),(R Z7313 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3680⟩,⟨⟨(R u15 Z734 15),(R (R (R Z5354 u38 38) u86 86) u102 102),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1737 u38 38),(R Z6691 u116 116),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R (R Z2803 u86 86) u102 102),(R Z7491 u88 88),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4613 u38 38) u102 102),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u79 Z786 79),(R Z5400 u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R (R u100 Z1865 100) u108 108) u116 116),Z6742,(R (R (R u100 Z1865 100) u108 108) u116 116),(R (R (R u100 Z1865 100) u108 108) u116 116)⟩,⟨(R (R (R Z2908 u88 88) u116 116) u119 119),(R Z7518 u88 88),(R (R (R Z2908 u88 88) u116 116) u119 119),(R (R (R Z2908 u88 88) u116 116) u119 119)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4868 u38 38) u102 102),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1096,Z5605,Z1096,Z1096⟩,⟨Z2136,Z6930,Z2136,Z2136⟩,⟨Z3222,(R Z7727 u116 116),Z3222,Z3222⟩⟩,⟨⟨(R Z404 u88 88),(R (R (R Z5027 u38 38) u76 76) u102 102),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1350,Z5833,Z1350,Z1350⟩,⟨(R (R Z2345 u111 111) u125 125),Z7106,(R (R Z2345 u111 111) u125 125),(R (R Z2345 u111 111) u125 125)⟩,Z3527⟩,⟨⟨(R u79 Z648 79),(R (R (R Z5199 u38 38) u86 86) u102 102),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1512,(R Z6379 u88 88),Z1512,Z1512⟩,⟨(R u113 Z2575 113),Z7360,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3735⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z4751,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z937,Z5460,Z937,Z937⟩,⟨(R Z1920 u102 102),Z6781,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2986,(R (R Z7549 u88 88) u116 116),Z2986,Z2986⟩⟩,⟨⟨(R Z271 u38 38),(R Z4910 u76 76),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1185,(R (R Z5719 u38 38) u102 102),Z1185,Z1185⟩,⟨(R u44 Z2152 44),(R Z6957 u88 88),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u128 (R u127 Z3298 127) 128),(R Z7830 u116 116),(R u128 (R u127 Z3298 127) 128),(R u128 (R u127 Z3298 127) 128)⟩⟩,⟨⟨(R u65 Z452 65),(R Z5047 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1398,(R Z5973 u88 88),Z1398,Z1398⟩,⟨Z2377,Z7133,Z2377,Z2377⟩,Z3589⟩,⟨⟨Z695,(R (R Z5278 u38 38) u102 102),Z695,Z695⟩,⟨(R (R Z1552 u86 86) u90 90),Z6527,(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R Z2668 u36 36),(R Z7401 u88 88),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4782,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z978,Z5493,Z978,Z978⟩,⟨Z2038,Z6817,Z2038,Z2038⟩,⟨(R u44 Z3079 44),Z7584,(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4950 u76 76) u86 86),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1201,(R (R Z5795 u38 38) u102 102),Z1201,Z1201⟩,⟨(R Z2184 u108 108),Z6994,(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3372⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z5091,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1427,Z6067,Z1427,Z1427⟩,⟨Z2454,(R Z7171 u116 116),Z2454,Z2454⟩,Z3639⟩,⟨⟨Z716,(R (R Z5327 u86 86) u90 90),Z716,Z716⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6615,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2755,(R Z7441 u116 116),Z2755,Z2755⟩,Z3831⟩⟩,⟨⟨⟨(R Z167 u36 36),Z4812,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1063,(R Z5539 u90 90),Z1063,Z1063⟩,⟨(R u100 Z2075 100),(R Z6881 u116 116),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨Z3195,Z7658,Z3195,Z3195⟩⟩,⟨⟨Z372,(R Z4984 u76 76),Z372,Z372⟩,⟨(R (R Z1285 u81 81) u90 90),(R (R Z5811 u38 38) u102 102),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R u44 Z2249 44),Z7070,(R u44 Z2249 44),(R u44 Z2249 44)⟩,Z3436⟩,⟨⟨Z567,(R (R Z5157 u38 38) u102 102),Z567,Z567⟩,⟨(R (R Z1495 u95 95) u125 125),Z6155,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨(R u113 Z2528 113),(R Z7318 u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3689⟩,⟨⟨(R u79 Z743 79),(R (R (R Z5364 u38 38) u86 86) u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1765,(R Z6707 u116 116),Z1765,Z1765⟩,⟨(R u63 Z2811 63),(R Z7499 u88 88),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4735 u76 76) u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u79 Z793 79),(R Z5407 u86 86),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R (R (R u100 Z1869 100) u108 108) u116 116),(R Z6765 u88 88),(R (R (R u100 Z1869 100) u108 108) u116 116),(R (R (R u100 Z1869 100) u108 108) u116 116)⟩,⟨(R u49 Z2932 49),(R Z7523 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4873 u38 38) u102 102),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1129,(R (R Z5623 u38 38) u102 102),Z1129,Z1129⟩,⟨(R u44 Z2140 44),Z6935,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u63 Z3239 63),Z7732,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u1 Z414 1),(R Z5031 u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1370,Z5848,Z1370,Z1370⟩,⟨Z2351,Z7112,Z2351,Z2351⟩,Z3539⟩,⟨⟨(R u79 Z659 79),Z5211,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1516,(R Z6393 u88 88),Z1516,Z1516⟩,⟨(R u49 Z2595 49),Z7381,(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3745⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4757,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z943,(R (R Z5473 u38 38) u102 102),Z943,Z943⟩,⟨Z2001,(R Z6793 u88 88),Z2001,Z2001⟩,⟨Z2991,(R Z7555 u88 88),Z2991,Z2991⟩⟩,⟨⟨Z284,(R Z4920 u76 76),Z284,Z284⟩,⟨Z1189,(R (R Z5723 u38 38) u102 102),Z1189,Z1189⟩,⟨Z2156,Z6971,Z2156,Z2156⟩,⟨Z3317,(R Z7850 u116 116),Z3317,Z3317⟩⟩,⟨⟨Z462,(R Z5056 u76 76),Z462,Z462⟩,⟨Z1402,Z6003,Z1402,Z1402⟩,⟨Z2384,Z7143,Z2384,Z2384⟩,Z3613⟩,⟨⟨Z704,(R (R Z5283 u38 38) u102 102),Z704,Z704⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6547,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2673 u36 36),(R Z7410 u88 88),(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4788 u86 86),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z989,Z5506,Z989,Z989⟩,⟨(R (R Z2051 u36 36) u38 38),Z6827,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u44 Z3091 44),(R Z7630 u116 116),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4958 u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1207,(R (R Z5799 u38 38) u102 102),Z1207,Z1207⟩,⟨(R Z2188 u108 108),(R Z7019 u116 116),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3378⟩,⟨⟨(R Z510 u90 90),(R Z5108 u90 90),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R (R Z1443 u76 76) u90 90),Z6087,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2495,Z7297,Z2495,Z2495⟩,Z3645⟩,⟨⟨Z720,(R (R Z5333 u86 86) u90 90),Z720,Z720⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6631,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2774 u38 38),Z7451,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3847⟩⟩,⟨⟨⟨(R u100 Z183 100),(R Z4823 u90 90),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R (R Z1071 u81 81) u86 86),(R (R (R Z5553 u38 38) u90 90) u102 102),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z2104,(R Z6887 u88 88),Z2104,Z2104⟩,⟨(R Z3199 u64 64),Z7677,(R Z3199 u64 64),(R Z3199 u64 64)⟩⟩,⟨⟨Z378,(R (R (R Z5003 u38 38) u76 76) u102 102),Z378,Z378⟩,⟨Z1292,(R (R Z5816 u38 38) u102 102),Z1292,Z1292⟩,⟨(R u44 Z2258 44),(R Z7082 u88 88),(R u44 Z2258 44),(R u44 Z2258 44)⟩,Z3458⟩,⟨⟨Z579,(R (R Z5161 u38 38) u102 102),Z579,Z579⟩,⟨Z1500,(R Z6283 u116 116),Z1500,Z1500⟩,⟨(R u113 Z2537 113),Z7333,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3694⟩,⟨⟨(R u79 Z751 79),(R Z5371 u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1789 u36 36),Z6716,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2859,(R Z7503 u88 88),Z2859,Z2859⟩,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4085 u38 38) u76 76) u102 102),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u15 Z762 15),(R (R (R Z5385 u38 38) u86 86) u102 102),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u100 Z1800 100),Z6729,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2878,(R (R Z7509 u88 88) u116 116),Z2878,Z2878⟩⟩,⟨⟨(R u1 Z199 1),(R (R Z4850 u38 38) u102 102),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1080,(R (R (R Z5558 u38 38) u90 90) u102 102),Z1080,Z1080⟩,⟨Z2112,Z6900,Z2112,Z2112⟩,⟨(R u128 Z3215 128),Z7687,(R u128 Z3215 128),(R u128 Z3215 128)⟩⟩,⟨⟨Z390,(R Z5011 u76 76),Z390,Z390⟩,⟨Z1301,Z5824,Z1301,Z1301⟩,⟨Z2300,(R Z7088 u88 88),Z2300,Z2300⟩,Z3467⟩,⟨⟨(R u15 Z621 15),Z5175,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1505,Z6319,Z1505,Z1505⟩,⟨(R u49 Z2544 49),Z7343,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3703⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4740 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R (R u82 (R Z911 u81 81) 82) u86 86) u90 90),(R Z5417 u86 86),(R (R (R u82 (R Z911 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z911 u81 81) 82) u86 86) u90 90)⟩,⟨(R Z1894 u38 38),Z6771,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2965,(R Z7529 u88 88),Z2965,Z2965⟩⟩,⟨⟨Z247,Z4888,Z247,Z247⟩,⟨(R (R Z1176 u88 88) u95 95),Z5656,(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2145,(R Z6947 u88 88),Z2145,Z2145⟩,⟨(R u128 (R u127 Z3291 127) 128),(R Z7763 u116 116),(R u128 (R u127 Z3291 127) 128),(R u128 (R u127 Z3291 127) 128)⟩⟩,⟨⟨(R u65 Z437 65),(R Z5038 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1390 u95 95) u123 123),Z5857,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨Z2361,Z7119,Z2361,Z2361⟩,Z3551⟩,⟨⟨Z688,(R (R Z5259 u38 38) u102 102),Z688,Z688⟩,⟨Z1529,Z6455,Z1529,Z1529⟩,⟨(R u49 Z2609 49),Z7393,(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4769,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z952,Z5481,Z952,Z952⟩,⟨Z2010,(R Z6799 u88 88),Z2010,Z2010⟩,⟨(R Z3014 u90 90),(R (R Z7564 u88 88) u116 116),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R (R Z4939 u76 76) u86 86),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1194,Z5750,Z1194,Z1194⟩,⟨Z2171,Z6981,Z2171,Z2171⟩,Z3324⟩,⟨⟨Z481,(R (R Z5074 u86 86) u90 90),Z481,Z481⟩,⟨Z1409,Z6027,Z1409,Z1409⟩,⟨(R Z2396 u102 102),Z7157,(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3618⟩,⟨⟨Z709,(R (R Z5313 u86 86) u90 90),Z709,Z709⟩,⟨(R Z1629 u64 64),Z6571,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u49 Z2707 49),Z7430,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3817⟩⟩,⟨⟨⟨Z147,(R Z4797 u86 86),Z147,Z147⟩,⟨(R u82 Z1010 82),(R Z5519 u90 90),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨(R u100 Z2061 100),Z6842,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u63 Z3126 63),(R Z7640 u116 116),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z349,(R (R Z4968 u76 76) u90 90),Z349,Z349⟩,⟨Z1251,(R (R Z5804 u38 38) u102 102),Z1251,Z1251⟩,⟨(R (R Z2237 u108 108) u111 111),Z7036,(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,Z3395⟩,⟨⟨(R u15 Z529 15),Z5135,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1468,(R Z6115 u88 88),Z1468,Z1468⟩,⟨(R u49 Z2514 49),(R Z7309 u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3665⟩,⟨⟨(R u15 Z730 15),(R Z5345 u86 86),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z6663 u116 116),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R Z2800 u102 102),(R Z7486 u116 116),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4519 u38 38) u102 102),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u15 Z766 15),(R (R (R Z5389 u38 38) u86 86) u102 102),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u100 Z1848 100),Z6736,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R Z2884 u64 64),(R Z7514 u88 88),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u1 Z212 1),Z4856,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1090,(R Z5585 u90 90),Z1090,Z1090⟩,⟨Z2133,Z6921,Z2133,Z2133⟩,⟨(R u128 Z3219 128),Z7696,(R u128 Z3219 128),(R u128 Z3219 128)⟩⟩,⟨⟨Z401,(R (R (R Z5024 u38 38) u76 76) u102 102),Z401,Z401⟩,⟨(R Z1310 u18 18),Z5828,(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2339,(R Z7093 u88 88),Z2339,Z2339⟩,Z3517⟩,⟨⟨(R u79 Z645 79),(R Z5193 u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1509,(R Z6363 u88 88),Z1509,Z1509⟩,⟨(R u113 Z2572 113),Z7354,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3729⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4747 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z917,Z5441,Z917,Z917⟩,⟨Z1912,Z6777,Z1912,Z1912⟩,⟨Z2978,(R (R Z7543 u88 88) u116 116),Z2978,Z2978⟩⟩,⟨⟨Z261,Z4901,Z261,Z261⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z5679 u38 38) u102 102),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨(R u44 Z2149 44),(R Z6953 u88 88),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u128 (R u127 Z3295 127) 128),(R Z7767 u116 116),(R u128 (R u127 Z3295 127) 128),(R u128 (R u127 Z3295 127) 128)⟩⟩,⟨⟨(R u65 Z447 65),(R Z5043 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1395,Z5872,Z1395,Z1395⟩,⟨(R Z2370 u38 38),Z7126,(R Z2370 u38 38),(R Z2370 u38 38)⟩,Z3566⟩,⟨⟨Z692,Z5266,Z692,Z692⟩,⟨(R (R Z1548 u86 86) u90 90),Z6495,(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨Z2654,Z7397,Z2654,Z2654⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4778,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z970,Z5488,Z970,Z970⟩,⟨(R (R Z2028 u111 111) u119 119),(R Z6804 u88 88),(R (R Z2028 u111 111) u119 119),(R (R Z2028 u111 111) u119 119)⟩,⟨(R u63 Z3024 63),Z7571,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4945 u76 76) u86 86),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1198,(R (R Z5792 u38 38) u102 102),Z1198,Z1198⟩,⟨Z2181,Z6990,Z2181,Z2181⟩,Z3352⟩,⟨⟨Z485,(R Z5084 u86 86),Z485,Z485⟩,⟨Z1413,Z6055,Z1413,Z1413⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7168,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3633⟩,⟨⟨Z713,(R Z5323 u86 86),Z713,Z713⟩,⟨(R u128 Z1648 128),Z6595,(R u128 Z1648 128),(R u128 Z1648 128)⟩,⟨(R u113 Z2745 113),Z7434,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3828⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4809,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1046,(R (R (R Z5533 u38 38) u90 90) u102 102),Z1046,Z1046⟩,⟨Z2065,Z6867,Z2065,Z2065⟩,⟨Z3182,(R Z7649 u116 116),Z3182,Z3182⟩⟩,⟨⟨Z365,(R (R Z4977 u76 76) u90 90),Z365,Z365⟩,⟨Z1274,(R (R Z5808 u38 38) u102 102),Z1274,Z1274⟩,⟨(R u44 Z2245 44),Z7066,(R u44 Z2245 44),(R u44 Z2245 44)⟩,Z3418⟩,⟨⟨(R u79 Z556 79),Z5145,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1479,Z6139,Z1479,Z1479⟩,⟨(R u113 Z2525 113),(R Z7314 u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3684⟩,⟨⟨(R u15 Z739 15),(R Z5356 u86 86),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u100 Z1752 100),Z6695,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z7494 u88 88),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4615 u38 38) u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u79 Z787 79),(R Z5401 u86 86),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R u100 Z1866 100) u108 108),(R Z6745 u116 116),(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,⟨Z2912,(R (R Z7519 u88 88) u116 116),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4869 u38 38) u102 102),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1098 u18 18),Z5606,(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨(R u44 Z2137 44),Z6931,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨Z3223,Z7729,Z3223,Z3223⟩⟩,⟨⟨(R Z405 u88 88),(R (R (R Z5028 u38 38) u76 76) u102 102),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1364,Z5839,Z1364,Z1364⟩,⟨(R (R Z2347 u111 111) u125 125),Z7107,(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,Z3528⟩,⟨⟨(R u79 Z656 79),(R Z5201 u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1513,(R Z6387 u88 88),Z1513,Z1513⟩,⟨(R u113 (R u82 Z2576 82) 113),Z7361,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4752 u86 86),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z939,Z5461,Z939,Z939⟩,⟨(R Z1922 u102 102),Z6782,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2988,(R Z7550 u88 88),Z2988,Z2988⟩⟩,⟨⟨(R Z272 u38 38),(R (R (R Z4912 u38 38) u76 76) u102 102),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1186,(R (R Z5720 u38 38) u102 102),Z1186,Z1186⟩,⟨Z2153,(R Z6958 u88 88),Z2153,Z2153⟩,⟨(R u128 (R u127 Z3299 127) 128),(R Z7831 u116 116),(R u128 (R u127 Z3299 127) 128),(R u128 (R u127 Z3299 127) 128)⟩⟩,⟨⟨Z455,(R Z5051 u76 76),Z455,Z455⟩,⟨Z1399,(R Z5975 u88 88),Z1399,Z1399⟩,⟨Z2378,(R Z7134 u116 116),Z2378,Z2378⟩,Z3591⟩,⟨⟨Z697,(R (R Z5279 u38 38) u102 102),Z697,Z697⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6535,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2670 u36 36),(R Z7407 u88 88),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4783,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z979,Z5497,Z979,Z979⟩,⟨Z2039,Z6818,Z2039,Z2039⟩,⟨(R u44 Z3085 44),Z7596,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4951 u76 76) u86 86),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1202,(R (R Z5796 u38 38) u102 102),Z1202,Z1202⟩,⟨(R Z2185 u108 108),(R Z6998 u116 116),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3373⟩,⟨⟨(R Z507 u76 76),Z5095,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1429,Z6071,Z1429,Z1429⟩,⟨(R u44 Z2465 44),Z7172,(R u44 Z2465 44),(R u44 Z2465 44)⟩,Z3641⟩,⟨⟨Z717,(R (R Z5328 u86 86) u90 90),Z717,Z717⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6619 u116 116),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2757,Z7442,Z2757,Z2757⟩,Z3832⟩⟩,⟨⟨⟨Z173,(R Z4813 u90 90),Z173,Z173⟩,⟨Z1064,(R Z5540 u90 90),Z1064,Z1064⟩,⟨(R Z2080 u102 102),(R Z6882 u116 116),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z3196,(R Z7670 u116 116),Z3196,Z3196⟩⟩,⟨⟨Z374,(R Z4988 u76 76),Z374,Z374⟩,⟨(R (R Z1286 u81 81) u90 90),(R (R Z5812 u38 38) u102 102),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R u44 Z2252 44),Z7071,(R u44 Z2252 44),(R u44 Z2252 44)⟩,Z3437⟩,⟨⟨(R u44 Z569 44),(R (R Z5158 u38 38) u102 102),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R (R Z1496 u95 95) u125 125),(R Z6159 u116 116),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨(R u113 Z2530 113),(R Z7319 u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3690⟩,⟨⟨(R u79 Z744 79),(R Z5366 u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1786 u36 36),Z6711,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u63 Z2814 63),(R Z7500 u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4736 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z5408 u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R (R u100 Z1870 100) u108 108) u116 116),Z6766,(R (R (R u100 Z1870 100) u108 108) u116 116),(R (R (R u100 Z1870 100) u108 108) u116 116)⟩,⟨(R u113 Z2946 113),(R Z7524 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4874 u38 38) u102 102),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1130,(R (R Z5624 u38 38) u102 102),Z1130,Z1130⟩,⟨Z2141,Z6936,Z2141,Z2141⟩,⟨(R u63 Z3241 63),Z7741,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u1 Z415 1),(R Z5032 u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1375,Z5849,Z1375,Z1375⟩,⟨Z2352,(R Z7115 u116 116),Z2352,Z2352⟩,Z3540⟩,⟨⟨(R u79 Z660 79),Z5219,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1517,(R Z6395 u88 88),Z1517,Z1517⟩,⟨(R u49 Z2596 49),Z7382,(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3746⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R (R Z4759 u38 38) u102 102),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z948,(R (R Z5474 u38 38) u102 102),Z948,Z948⟩,⟨Z2002,(R Z6794 u88 88),Z2002,Z2002⟩,⟨Z2997,(R Z7556 u88 88),Z2997,Z2997⟩⟩,⟨⟨(R Z294 u86 86),(R (R (R Z4928 u38 38) u76 76) u102 102),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1190,(R (R Z5724 u38 38) u102 102),Z1190,Z1190⟩,⟨Z2167,Z6972,Z2167,Z2167⟩,⟨Z3318,Z7851,Z3318,Z3318⟩⟩,⟨⟨Z471,(R Z5057 u86 86),Z471,Z471⟩,⟨Z1404,Z6007,Z1404,Z1404⟩,⟨Z2386,Z7144,Z2386,Z2386⟩,Z3614⟩,⟨⟨Z705,(R (R Z5284 u38 38) u102 102),Z705,Z705⟩,⟨Z1606,Z6555,Z1606,Z1606⟩,⟨Z2700,Z7412,Z2700,Z2700⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z4790 u38 38) u86 86) u102 102),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z990,Z5507,Z990,Z990⟩,⟨(R (R Z2052 u36 36) u38 38),Z6829,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R Z3093 u64 64),(R Z7631 u116 116),(R Z3093 u64 64),(R Z3093 u64 64)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4959 u76 76),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1208,(R (R Z5800 u38 38) u102 102),Z1208,Z1208⟩,⟨Z2189,Z7020,Z2189,Z2189⟩,Z3380⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z5111 u90 90),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z6091 u116 116),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R (R Z2502 u108 108) u111 111),(R Z7304 u116 116),(R (R Z2502 u108 108) u111 111),(R (R Z2502 u108 108) u111 111)⟩,Z3647⟩,⟨⟨Z721,(R (R Z5336 u86 86) u90 90),Z721,Z721⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6639,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2776 u38 38),Z7452,(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3848⟩⟩,⟨⟨⟨(R u100 Z186 100),(R Z4825 u90 90),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R (R Z1072 u81 81) u86 86),(R (R (R Z5554 u38 38) u90 90) u102 102),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z2105,Z6889,Z2105,Z2105⟩,⟨(R Z3200 u64 64),Z7683,(R Z3200 u64 64),(R Z3200 u64 64)⟩⟩,⟨⟨Z379,(R Z5005 u76 76),Z379,Z379⟩,⟨Z1294,Z5818,Z1294,Z1294⟩,⟨(R u44 Z2261 44),(R Z7083 u88 88),(R u44 Z2261 44),(R u44 Z2261 44)⟩,Z3460⟩,⟨⟨(R u44 Z580 44),(R (R Z5162 u38 38) u102 102),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1501,Z6291,Z1501,Z1501⟩,⟨(R u113 (R Z2540 u81 81) 113),Z7336,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,Z3696⟩,⟨⟨(R (R (R u79 Z757 79) u95 95) u111 111),(R Z5372 u86 86),(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨(R u100 Z1796 100),(R Z6717 u88 88),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2860,(R Z7504 u88 88),Z2860,Z2860⟩,Z3883⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24746 ok24746)
