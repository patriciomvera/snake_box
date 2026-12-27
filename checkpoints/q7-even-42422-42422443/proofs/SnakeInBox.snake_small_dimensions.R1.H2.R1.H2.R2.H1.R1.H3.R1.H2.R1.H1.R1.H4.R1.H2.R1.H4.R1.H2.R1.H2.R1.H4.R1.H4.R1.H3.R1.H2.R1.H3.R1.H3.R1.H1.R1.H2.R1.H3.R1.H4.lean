import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s18390 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1008923976355545174) (lf 57349) (lf 57349)) (node (lf 1126004372998078618) (lf 9002956945263654748180) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 1925349) (lf 3326247)) (node (node (lf 13624500363) (lf 1135039060915388488) (lf 13624500363) (lf 13624500363)) (node (lf 50033081294923) (lf 1062968266563715110) (lf 50033081294923) (lf 50033081294923)) (lf 139104396091621) (lf 3309929)) (node (node (lf 5838675991) (lf 666609712007053320) (lf 5838675991) (lf 5838675991)) (node (lf 1089990970752647314) (lf 9002984000946279481426) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 9298276040563618513076) (lf 1008926174237950042)) (node (node (lf 102816082649227) (lf 972854491231846412) (lf 102816082649227) (lf 102816082649227)) (lf 136904298930377) (lf 2056431) (lf 123151745450008))) (node (node (node (lf 1204363) (lf 963875885588070454) (lf 1204363) (lf 1204363)) (node (lf 1663171) (lf 93465468026916) (lf 1663171) (lf 1663171)) (lf 7852597349) (lf 3227975)) (node (node (lf 1140973579) (lf 1080987063388209236) (lf 1140973579) (lf 1140973579)) (node (lf 59929625469003) (lf 1062942977796407338) (lf 59929625469003) (lf 59929625469003)) (lf 16175194343) (lf 3424633)) (node (node (lf 12550627467) (lf 107756703219720) (lf 12550627467) (lf 12550627467)) (lf 64327403610133) (lf 2039929) (lf 98965710864400)) (node (node (lf 1351139264657915916) (lf 108861046964236) (lf 1351139264657915916) (lf 1351139264657915916)) (lf 9224371956382669815962) (lf 17249018081) (lf 981883686490947630))) (node (node (node (lf 4630814725) (lf 1080973874617516104) (lf 4630814725) (lf 4630814725)) (node (lf 1026932878448541828) (lf 852004) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 6912794663) (lf 3227987)) (node (node (lf 1224996691971784712) (lf 9932890132) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 130306960629901) (lf 8117540277710028996676) (lf 130306960629901) (lf 130306960629901)) (lf 17248952557) (lf 13087801368)) (node (node (lf 1319067) (lf 990899676335603720) (lf 1319067) (lf 1319067)) (lf 135804116066455) (lf 16846315739) (lf 95663149137944)) (node (node (lf 1378164161762451490) (lf 1062926485121990668) (lf 1378164161762451490) (lf 1378164161762451490)) (lf 139103322218701) (lf 3375377) (lf 136351925567608))) (node (node (node (lf 9740205143286557491204) (lf 1117010368217940054) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 8486466157489704943750) (lf 972870983906312230) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16846266603) (lf 3178845)) (node (node (lf 14161207443) (lf 13154902084) (lf 14161207443) (lf 14161207443)) (node (lf 8781650092016033906830) (lf 129755928952906) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16309182643) (lf 113262583898190)) (node (node (lf 6509830169) (lf 1098999263142838280) (lf 6509830169) (lf 6509830169)) (lf 66526426882073) (lf 1153060609204256988) (lf 112163071557656)) (node (node (lf 11437512784544503480342) (lf 7748515297854340235284) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 12986944728738600517664) (lf 3473693) (lf 1080973873812209736)))) (node (node (node (node (lf 155655) (lf 1080983769416859738) (lf 155655) (lf 155655)) (node (lf 516143) (lf 1062930883168501780) (lf 516143) (lf 516143)) (lf 1925351) (lf 3162419)) (node (node (lf 5167521805) (lf 138552155996236) (lf 5167521805) (lf 5167521805)) (node (lf 99740291233317385788735498) (lf 8707746001783609655338) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1135039063399416036) (lf 3285391)) (node (node (lf 12282159239) (lf 891789696731021320) (lf 12282159239) (lf 12282159239)) (node (lf 48933972369429) (lf 8707854113463434182744) (lf 48933972369429) (lf 48933972369429)) (lf 8121147479) (lf 98965710372880)) (node (node (lf 1053944578863022218) (lf 1098955282677268492) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 136354006221000) (lf 2023615) (lf 1008923970718318616))) (node (node (node (lf 1597587) (lf 109964049203272) (lf 1597587) (lf 1597587)) (node (lf 97926681115943860034904130) (lf 972885277557686308) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 7315693637) (lf 3195211)) (node (node (lf 5301985295) (lf 1135030266030194778) (lf 5301985295) (lf 5301985295)) (node (lf 51132458639373) (lf 108864805060676) (lf 51132458639373) (lf 51132458639373)) (lf 16040943791) (lf 3187075)) (node (node (lf 172045) (lf 129749620129800) (lf 172045) (lf 172045)) (lf 64327135043605) (lf 13872528070710259417176) (lf 1080962876280012816)) (node (node (lf 11745452175) (lf 115458116829196) (lf 11745452175) (lf 11745452175)) (lf 6510321755) (lf 3162371) (lf 138550546120750))) (node (node (node (lf 107762072780933) (lf 112163071623244) (lf 107762072780933) (lf 107762072780933)) (node (lf 98531217785703672605851654) (lf 990907372917112868) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 66528037642343) (lf 3424597)) (node (node (lf 87970662170764) (lf 778276) (lf 87970662170764) (lf 87970662170764)) (node (lf 1062970472097464460) (lf 1062957271447568452) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 7852679251) (lf 138550143377454)) (node (node (lf 1269911) (lf 13556596744) (lf 1269911) (lf 1269911)) (lf 9076798002144061472918) (lf 16846119099) (lf 113261777895448)) (node (node (lf 133603213598867) (lf 945837291111481364) (lf 133603213598867) (lf 133603213598867)) (lf 138553297944780) (lf 3490065) (lf 113262584037454))) (node (node (node (lf 5033271307) (lf 1117015865776078944) (lf 5033271307) (lf 5033271307)) (node (lf 48933166964745) (lf 972885277557686310) (lf 48933166964745) (lf 48933166964745)) (lf 16040943787) (lf 3408225)) (node (node (lf 7748434236364146507923) (lf 14094426194) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 50033483997203) (lf 129756465823826) (lf 50033483997203) (lf 50033483997203)) (lf 1675405039932162132) (lf 117660831973462)) (node (node (lf 123158188531856) (lf 7231790286609372577804) (lf 123158188531856) (lf 123158188531856)) (lf 66526426865737) (lf 1056863) (lf 131954281152536)) (node (node (lf 1499317) (lf 9002893894868871446548) (lf 1499317) (lf 1499317)) (lf 141302345474265) (lf 3473695) (lf 963882482523619404)))) (node (node (node (node (lf 1138821) (lf 138553498959968) (lf 1138821) (lf 1138821)) (node (lf 1564847) (lf 108856349081636) (lf 1564847) (lf 1564847)) (lf 1990891) (lf 3547567)) (node (node (lf 112709673787525) (lf 1135030265090670668) (lf 112709673787525) (lf 112709673787525)) (node (lf 8634058124478226456770) (lf 111062083518506) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 1135039063399366860) (lf 3482023)) (node (node (lf 13745439023113) (lf 76972793364488) (lf 13745439023113) (lf 13745439023113)) (node (lf 64327135158341) (lf 1098999263142936668) (lf 64327135158341) (lf 64327135158341)) (lf 16712130791) (lf 138548128972816)) (node (node (lf 7315218469) (lf 1062926485121449996) (lf 7315218469) (lf 7315218469)) (lf 104576584825608357357961242) (lf 8658034801) (lf 1117024657037197336))) (node (node (node (lf 1409359877) (lf 131954281758832) (lf 1409359877) (lf 1409359877)) (node (lf 125907840344261) (lf 1098986069003108388) (lf 125907840344261) (lf 125907840344261)) (lf 6778560549) (lf 3391821)) (node (node (lf 11745222795) (lf 14965587976) (lf 11745222795) (lf 11745222795)) (node (lf 130305886871749) (lf 120959433146436) (lf 130305886871749) (lf 130305886871749)) (lf 8855513644349823500462) (lf 3383707)) (node (node (lf 10478164982626674442252) (lf 972870983906312200) (lf 10478164982626674442252) (lf 10478164982626674442252)) (lf 103367511432038939215151126) (lf 16712114393) (lf 105562780631056)) (node (node (lf 1581231) (lf 129751768203276) (lf 1581231) (lf 1581231)) (lf 53332555767885) (lf 3293443) (lf 918834391621926966))) (node (node (node (lf 4764852231) (lf 1117004870659801164) (lf 4764852231) (lf 4764852231)) (node (lf 127007486189767) (lf 118754235842596) (lf 127007486189767) (lf 127007486189767)) (lf 13282160193960349040712) (lf 3473751)) (node (node (lf 5570207763) (lf 122608700391462) (lf 5570207763) (lf 5570207763)) (node (lf 12322920488879339945998) (lf 120959567364166) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 16577896691) (lf 138550680248374)) (node (node (lf 1564823) (lf 851976) (lf 1564823) (lf 1564823)) (lf 48934106603593) (lf 141304224719085) (lf 123157382692888)) (node (node (lf 8929061900174174208146) (lf 1098959680723779604) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 778327) (lf 3326229) (lf 123158188687456))) (node (node (node (lf 5033517067) (lf 138555109671032) (lf 5033517067) (lf 5033517067)) (node (lf 57729259970569) (lf 13556596774) (lf 57729259970569) (lf 57729259970569)) (lf 1941613) (lf 3514795)) (node (node (lf 98966046916740) (lf 14967046232) (lf 98966046916740) (lf 98966046916740)) (node (lf 102157552558725185994768402) (lf 129756868477016) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 139104933028083) (lf 131954281570416)) (node (node (lf 417827) (lf 8117234002149041668108) (lf 417827) (lf 417827)) (lf 53332287234073) (lf 909407) (lf 963880277192015896)) (node (node (lf 2039989) (lf 118757188632596) (lf 2039989) (lf 2039989)) (lf 1153045214564941984) (lf 3195173) (lf 138552156782668)))) (node (node (node (node (lf 1138823) (lf 105565600006198) (lf 1138823) (lf 1138823)) (node (lf 614467) (lf 882798990016725028) (lf 614467) (lf 614467)) (lf 1990819) (lf 3260741)) (node (node (lf 112159850864778) (lf 8855419053356566134862) (lf 112159850864778) (lf 112159850864778)) (node (lf 1679437) (lf 11409358890) (lf 1679437) (lf 1679437)) (lf 7584211023) (lf 3195253)) (node (node (lf 1269787) (lf 9932275720) (lf 1269787) (lf 1269787)) (lf 64327672078421) (lf 16577781975) (lf 105565197041680)) (node (node (lf 303117) (lf 107761535320076) (lf 303117) (lf 303117)) (lf 9224371956933029675210) (lf 17249050865) (lf 918833291707645998))) (node (node (node (lf 2483134469) (lf 927851487286640712) (lf 2483134469) (lf 2483134469)) (node (lf 1026932878649893058) (lf 13556596772) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 134156258156740) (lf 3457359)) (node (node (lf 13892968591) (lf 860280996711710732) (lf 13892968591) (lf 13892968591)) (node (lf 130305886871693) (lf 7969939303522319876164) (lf 130305886871693) (lf 130305886871693)) (lf 1657395039200723052) (lf 105564056190992)) (node (node (lf 221199) (lf 891820483057057800) (lf 221199) (lf 221199)) (lf 135804250415303) (lf 16980599027) (lf 9150485859658302554128)) (node (node (lf 1974465) (lf 9002956940865608237068) (lf 1974465) (lf 1974465)) (lf 12839366271999406669900) (lf 3178761) (lf 1116992775226589238))) (node (node (node (lf 108861718642823) (lf 123158187999316) (lf 108861718642823) (lf 108861718642823)) (node (lf 8486466157489772093634) (lf 1098999263142838308) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 1925227) (lf 3211609)) (node (node (lf 10403094675) (lf 122610311200806) (lf 10403094675) (lf 10403094675)) (node (lf 1071978770998051014) (lf 1062958370959196230) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 16577880275) (lf 109964049014856)) (node (node (lf 270361) (lf 1062964968028782600) (lf 270361) (lf 270361)) (lf 66526963769431) (lf 1153060609606975724) (lf 105565330522136)) (node (node (lf 16443154581) (lf 1062930883167961108) (lf 16443154581) (lf 16443154581)) (lf 1827031) (lf 3522841) (lf 918844287226576968))) (node (node (node (lf 13624254603) (lf 1117002666804412488) (lf 13624254603) (lf 13624254603)) (node (lf 13490503876) (lf 852006) (lf 13490503876) (lf 13490503876)) (lf 13429734148749317144652) (lf 3309923)) (node (node (lf 98966046916740) (lf 15838576703) (lf 98966046916740) (lf 98966046916740)) (node (lf 133605092909203) (lf 134155183489116) (lf 133605092909203) (lf 133605092909203)) (lf 139104933028021) (lf 16913006755)) (node (node (lf 10847144907794593103878) (lf 882782497342259212) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 103971162662587912732344344) (lf 2105583) (lf 1008918473160097816)) (node (node (lf 138001260109995) (lf 134150351650836) (lf 138001260109995) (lf 138001260109995)) (lf 942183) (lf 3326245) (lf 117659824472148))))) (node (node (node (node (node (lf 90117) (lf 1080981570393604182) (lf 90117) (lf 90117)) (node (lf 1126004372998013082) (lf 8707836061681529323540) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 1990885) (lf 3326251)) (node (node (lf 7453250302387237781643) (lf 981896874993287244) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 99740291233317385855918146) (lf 1062970465587003430) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (lf 132507057823949) (lf 3178861)) (node (node (lf 5838921751) (lf 76968229961736) (lf 5838921751) (lf 5838921751)) (node (lf 51133264076883) (lf 990907373722501202) (lf 51133264076883) (lf 51133264076883)) (lf 1117027414004498612) (lf 138553096167514)) (node (node (lf 837765199679471754) (lf 990868890009763852) (lf 837765199679471754) (lf 837765199679471754)) (lf 1117015867454570696) (lf 2056383) (lf 131948912214040))) (node (node (node (lf 1335435) (lf 1008911881861857334) (lf 1335435) (lf 1335435)) (node (lf 1728707) (lf 1062942977795899428) (lf 1728707) (lf 1728707)) (lf 7047258181) (lf 3293511)) (node (node (lf 1140973575) (lf 1117015860944044116) (lf 1140973575) (lf 1140973575)) (node (lf 51132458688525) (lf 107764085456946) (lf 51132458688525) (lf 51132458688525)) (lf 16175194319) (lf 3449251)) (node (node (lf 14698111115) (lf 294920) (lf 14698111115) (lf 14698111115)) (lf 64327672045637) (lf 66528440393833) (lf 963869285968166928)) (node (node (lf 1433647) (lf 891789699013197836) (lf 1433647) (lf 1433647)) (lf 1810525) (lf 17248952545) (lf 1008905284255219758))) (node (node (node (lf 10000375941) (lf 1117002671636545608) (lf 10000375941) (lf 10000375941)) (node (lf 1630279) (lf 15838576676) (lf 1630279) (lf 1630279)) (lf 16040911047) (lf 3277139)) (node (node (lf 1224996691971768328) (lf 14966489108) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 1062970472097464516) (lf 9002983993249698086980) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 140753663541484) (lf 16912769048)) (node (node (lf 1319063) (lf 1062957271447273480) (lf 1319063) (lf 1319063)) (lf 9076798002144061571270) (lf 16846315707) (lf 12886376472)) (node (node (lf 1378164161560985618) (lf 1098955282677825548) (lf 1378164161560985618) (lf 1378164161560985618)) (lf 1135030266232520908) (lf 3408145) (lf 16912957620))) (node (node (node (lf 9740205143287027277830) (lf 138552827969622) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1646665) (lf 1062942977795899430) (lf 1646665) (lf 1646665)) (lf 15906726091) (lf 3277149)) (node (node (lf 12013756563) (lf 13154115652) (lf 12013756563) (lf 12013756563)) (node (lf 1728595) (lf 1062960569982451786) (lf 1728595) (lf 1728595)) (lf 9224480056519836713138) (lf 113262785462350)) (node (node (lf 6509830161) (lf 129749620686856) (lf 6509830161) (lf 6509830161)) (lf 53332287332425) (lf 1056891) (lf 12885590040)) (node (node (lf 12282388631) (lf 7969876226739257507860) (lf 12282388631) (lf 12282388631)) (lf 106390194929471084095537184) (lf 3359007) (lf 138551888347208)))) (node (node (node (node (lf 155659) (lf 1117012566435889242) (lf 155659) (lf 155659)) (node (lf 1581247) (lf 1098959680724336660) (lf 1581247) (lf 1581247)) (lf 1990887) (lf 3424567)) (node (node (lf 5167521805) (lf 8265123241897275113548) (lf 5167521805) (lf 5167521805)) (node (lf 120410416455883) (lf 108863060230186) (lf 120410416455883) (lf 120410416455883)) (lf 1080994218402152652) (lf 3375473)) (node (node (lf 14429642887) (lf 909804095508938760) (lf 14429642887) (lf 14429642887)) (node (lf 51132995625029) (lf 1062968266563846232) (lf 51132995625029) (lf 51132995625029)) (lf 8121147447) (lf 105562780139536)) (node (node (lf 8633913991695749628042) (lf 765688905285812236) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 136354476007624) (lf 1958111) (lf 1117010363385823256))) (node (node (node (lf 7158066364012550996100) (lf 112163072458828) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97926681079912863791333380) (lf 990899676335603748) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7315693605) (lf 3244363)) (node (node (lf 9731956875) (lf 9150666047623862812768) (lf 9731956875) (lf 9731956875)) (node (lf 12249124504285601153036) (lf 111063828348996) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 16040911055) (lf 3219847)) (node (node (lf 6241296397) (lf 311304) (lf 6241296397) (lf 6241296397)) (lf 102762974726248130400632852) (lf 16712130805) (lf 1116991673299042320)) (node (node (lf 16040452267) (lf 118756651761676) (lf 16040452267) (lf 16040452267)) (lf 51133398294605) (lf 3187075) (lf 900825490267897902))) (node (node (node (lf 1105927) (lf 963882483328925772) (lf 1105927) (lf 1105927)) (node (lf 98531217821732469624815622) (lf 1062964968028782628) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 66527500755017) (lf 3359063)) (node (node (lf 1204243) (lf 1826852) (lf 1204243) (lf 1204243)) (node (lf 8707854107422429315212) (lf 1098986069003403332) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7852679219) (lf 12483723427)) (node (node (lf 1269903) (lf 14093533192) (lf 1269903) (lf 1269903)) (lf 9076798001593970114710) (lf 139105067245805) (lf 12080283672)) (node (node (lf 6863008549520194945170) (lf 972858889278357524) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 138553499295948) (lf 3522833) (lf 12886376532))) (node (node (node (lf 5033287691) (lf 138553499058272) (lf 5033287691) (lf 5033287691)) (node (lf 57729259986953) (lf 1062957271447273510) (lf 57729259986953) (lf 57729259986953)) (lf 16846250187) (lf 3440993)) (node (node (lf 1220629) (lf 14093639762) (lf 1220629) (lf 1220629)) (node (lf 63227623530515) (lf 134154512400466) (lf 63227623530515) (lf 63227623530515)) (lf 13724918087124272316500) (lf 119859855229018)) (node (node (lf 303139) (lf 81373255860236) (lf 303139) (lf 303139)) (lf 48933972287513) (lf 1007735) (lf 136352327729176)) (node (node (lf 1581239) (lf 111060607123476) (lf 1581239) (lf 1581239)) (lf 141302345441441) (lf 3490079) (lf 981896881033134156)))) (node (node (node (node (lf 1204357) (lf 1117024661063794800) (lf 1204357) (lf 1204357)) (node (lf 1581217) (lf 311332) (lf 1581217) (lf 1581217)) (lf 1925315) (lf 3178821)) (node (node (lf 79174300680324) (lf 963883575726997582) (lf 79174300680324) (lf 79174300680324)) (node (lf 8634004080183119200394) (lf 115460130095146) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 1957999) (lf 3506545)) (node (node (lf 48929945329673) (lf 1062926485121237000) (lf 48929945329673) (lf 48929945329673)) (node (lf 46734814781461) (lf 1099008059235991656) (lf 46734814781461) (lf 46734814781461)) (lf 16712130775) (lf 810743600102359056)) (node (node (lf 352269) (lf 7305676342096147333132) (lf 352269) (lf 352269)) (lf 104576584825608357357895706) (lf 8658034785) (lf 819754099905314862))) (node (node (node (lf 2483101701) (lf 136352328269944) (lf 2483101701) (lf 2483101701)) (node (lf 112713432342661) (lf 13288128548) (lf 112713432342661) (lf 112713432342661)) (lf 16443613413) (lf 3490125)) (node (node (lf 13892706443) (lf 778248) (lf 13892706443) (lf 13892706443)) (node (lf 112713566560397) (lf 13154189380) (lf 112713566560397) (lf 112713566560397)) (lf 1974385) (lf 3506559)) (node (node (lf 270351) (lf 93465468026888) (lf 270351) (lf 270351)) (lf 103367511432038939215052822) (lf 17249018073) (lf 1116998270368808976)) (node (node (lf 1433745) (lf 134149814779916) (lf 1433745) (lf 1433745)) (lf 6510321749) (lf 3318163) (lf 100067638411318))) (node (node (node (lf 4765048839) (lf 138552156880972) (lf 4765048839) (lf 4765048839)) (node (lf 127008023060679) (lf 1062968266563715108) (lf 127008023060679) (lf 127008023060679)) (lf 13282196222757368004680) (lf 3490135)) (node (node (lf 3422740499) (lf 122608834625574) (lf 3422740499) (lf 3422740499)) (node (lf 12322920488879339913230) (lf 13288407110) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 16846332147) (lf 12886425763)) (node (node (lf 1564815) (lf 15838576648) (lf 1564815) (lf 1564815)) (lf 66526426882133) (lf 141304224653533) (lf 131953475846168)) (node (node (lf 8929061901273685835922) (lf 882786895388786708) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 778319) (lf 3375385) (lf 131954281709680))) (node (node (node (lf 9597722763) (lf 1135019269705793608) (lf 9597722763) (lf 9597722763)) (node (lf 57730333745161) (lf 14093533222) (lf 57730333745161) (lf 57730333745161)) (lf 7584194667) (lf 3162467)) (node (node (lf 10000416900) (lf 14764728412) (lf 10000416900) (lf 10000416900)) (node (lf 102158438002440724053245970) (lf 134154915053656) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 136905641320629) (lf 131954483134576)) (node (node (lf 1400995) (lf 8707529812508821061644) (lf 1400995) (lf 1400995)) (lf 66526963769369) (lf 115457138689183988937637950) (lf 1008916274136809496)) (node (node (lf 2040001) (lf 120956211920916) (lf 2040001) (lf 2040001)) (lf 1153045214564909216) (lf 3227941) (lf 981897980544761934)))) (node (node (node (node (lf 1204359) (lf 900825490804768822) (lf 1204359) (lf 1204359)) (node (lf 680003) (lf 11408850980) (lf 680003) (lf 680003)) (lf 8929278100447367282850) (lf 3293509)) (node (node (lf 112159649513604) (lf 1008923970718318676) (lf 112159649513604) (lf 112159649513604)) (node (lf 51132458688581) (lf 129753781469226) (lf 51132458688581) (lf 51132458688581)) (lf 7584210991) (lf 3277173)) (node (node (lf 745499) (lf 945837291111350280) (lf 745499) (lf 745499)) (lf 51133264076821) (lf 16577781943) (lf 900818891184865296)) (node (node (lf 892965) (lf 7748515293456293724172) (lf 892965) (lf 892965)) (lf 8191345281055680184474) (lf 17249050849) (lf 927840490962403374))) (node (node (node (lf 4630618117) (lf 109964048367688) (lf 4630618117) (lf 4630618117)) (node (lf 918844288368394372) (lf 14093533220) (lf 918844288368394372) (lf 918844288368394372)) (lf 1892455) (lf 3490127)) (node (node (lf 1187857) (lf 9396019212) (lf 1187857) (lf 1187857)) (node (lf 130306960629957) (lf 8117513256112264724548) (lf 130306960629957) (lf 130306960629957)) (lf 1657395039200723048) (lf 107215269789712)) (node (node (lf 188431) (lf 13153894408) (lf 188431) (lf 188431)) (lf 119311441649815) (lf 16980599019) (lf 918813494458548240)) (node (node (lf 1974417) (lf 972854492306014220) (lf 1974417) (lf 1974417)) (lf 123709890977997) (lf 3211529) (lf 12886425780))) (node (node (node (lf 13745036271621) (lf 131954281152596) (lf 13745036271621) (lf 13745036271621)) (node (lf 7896134315035445444742) (lf 129749620686884) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 7315742795) (lf 3277145)) (node (node (lf 12013707411) (lf 134155384815654) (lf 12013707411) (lf 12013707411)) (node (lf 999912930287337614) (lf 9003074066341757288518) (lf 999912930287337614) (lf 999912930287337614)) (lf 16577880243) (lf 109964250579016)) (node (node (lf 270353) (lf 1098993765584617480) (lf 270353) (lf 270353)) (lf 53332287348761) (lf 1153060609606975708) (lf 12886425624)) (node (node (lf 134152566751380) (lf 1098959680723795988) (lf 134152566751380) (lf 134152566751380)) (lf 1827023) (lf 3375389) (lf 927851486481334344))) (node (node (node (lf 11476787339) (lf 138551887560776) (lf 11476787339) (lf 11476787339)) (node (lf 14497161414) (lf 15838576678) (lf 14497161414) (lf 14497161414)) (lf 139104396091627) (lf 3178857)) (node (node (lf 12080816260) (lf 15838576735) (lf 12080816260) (lf 12080816260)) (node (lf 1089990970954113218) (lf 15838576744) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 136905641205941) (lf 16913031360)) (node (node (lf 10847144912192639614982) (lf 891789696731217932) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 123709622509769) (lf 2105567) (lf 1117004865827602456)) (node (node (lf 138001260044443) (lf 7969939277134040809492) (lf 138001260044443) (lf 138001260044443)) (lf 942187) (lf 3162407) (lf 123157382692948))))) (node (node (node (node (node (lf 286725) (lf 138552827871318) (lf 286725) (lf 286725)) (node (lf 9224227823600260169882) (lf 9002983966861419020308) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1876163) (lf 3391789)) (node (node (lf 1155085) (lf 1008918473160163404) (lf 1155085) (lf 1155085)) (node (lf 99740291179273090748661770) (lf 129749620686886) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 139104396091597) (lf 3195245)) (node (node (lf 12282159251) (lf 765688905285599240) (lf 12282159251) (lf 12282159251)) (node (lf 48933972369477) (lf 9003002015344788996178) (lf 48933972369477) (lf 48933972369477)) (lf 1135041812513980596) (lf 138554572562544)) (node (node (lf 1053944579064422562) (lf 76972793561100) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 123159866687688) (lf 2023663) (lf 136347495596056))) (node (node (node (lf 1597579) (lf 1080969475899916342) (lf 1597579) (lf 1597579)) (node (lf 1613893) (lf 13153894436) (lf 1613893) (lf 1613893)) (lf 7047258149) (lf 3342663)) (node (node (lf 3154255887) (lf 1117024657037197396) (lf 3154255887) (lf 3154255887)) (node (lf 59928551710733) (lf 11946229810) (lf 59928551710733) (lf 59928551710733)) (lf 16175194287) (lf 3506553)) (node (node (lf 14698373275) (lf 118753161674760) (lf 14698373275) (lf 14698373275)) (lf 51132995510293) (lf 66528306077785) (lf 981883684477681680)) (node (node (lf 11142328850567594852366) (lf 8707754992490189996044) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 53332555817045) (lf 17248821441) (lf 1080962878293278766))) (node (node (node (lf 13221601413) (lf 138551888445512) (lf 13221601413) (lf 13221601413)) (node (lf 47834058006599) (lf 16375513124) (lf 47834058006599) (lf 47834058006599)) (lf 16577781959) (lf 3342675)) (node (node (lf 9731956877) (lf 14965588004) (lf 9731956877) (lf 9731956877)) (node (lf 990904631520952460) (lf 990899677141106756) (lf 990904631520952460) (lf 990904631520952460)) (lf 1990771) (lf 102266259660846)) (node (node (lf 1319055) (lf 1098986069003108360) (lf 1319055) (lf 1319055)) (lf 8191327264458147414166) (lf 16846250203) (lf 109963242962968)) (node (node (lf 102816485367955) (lf 882786895388770324) (lf 102816485367955) (lf 102816485367955)) (lf 123160135155916) (lf 3440913) (lf 109964049154120))) (node (node (node (lf 9740205143287027277828) (lf 1008926176184107098) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 57729259987013) (lf 13153894438) (lf 57729259987013) (lf 57729259987013)) (lf 15906726059) (lf 3318163)) (node (node (lf 14161240211) (lf 13288333382) (lf 14161240211) (lf 14161240211)) (node (lf 50033618231379) (lf 120960372670546) (lf 50033618231379) (lf 50033618231379)) (lf 2007157) (lf 12886237268)) (node (node (lf 15100813457) (lf 1099008059235991560) (lf 15100813457) (lf 15100813457)) (lf 66526963769429) (lf 1056887) (lf 117660629778456)) (node (node (lf 16577388723) (lf 8117450179329202356244) (lf 16577388723) (lf 16577388723)) (lf 12987084341976450695200) (lf 3408159) (lf 927853685504589900)))) (node (node (node (node (lf 77978150488493595035746308) (lf 138553096306778) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1564859) (lf 9003074038853966594068) (lf 1564859) (lf 1564859)) (lf 1892547) (lf 3506487)) (node (node (lf 630797) (lf 1135026966555738188) (lf 630797) (lf 630797)) (node (lf 129206509478091) (lf 891806191687614506) (lf 129206509478091) (lf 129206509478091)) (lf 1135039063399416012) (lf 3441009)) (node (node (lf 14429905047) (lf 9395339272) (lf 14429905047) (lf 14429905047)) (node (lf 64327672045651) (lf 9003074076237361938520) (lf 64327672045651) (lf 64327672045651)) (lf 7986667575) (lf 79170474541072)) (node (node (lf 352293) (lf 9395552268) (lf 352293) (lf 352293)) (lf 1794139) (lf 1958079) (lf 1080987063388209176))) (node (node (node (lf 1089541) (lf 113262584086606) (lf 1089541) (lf 1089541)) (node (lf 97926681115941660810297348) (lf 107759119400996) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 7852564549) (lf 3293515)) (node (node (lf 9731956871) (lf 1135039062526001248) (lf 9731956871) (lf 9731956871)) (node (lf 12249124504285601103884) (lf 115461874925636) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 16040911023) (lf 3416479)) (node (node (lf 761877) (lf 129749620146184) (lf 761877) (lf 761877)) (lf 102762974726248130400518164) (lf 16712130777) (lf 138550545874960)) (node (node (lf 131403384971407) (lf 120955675049996) (lf 131403384971407) (lf 131403384971407)) (lf 6241869909) (lf 3219847) (lf 105564793897006))) (node (node (node (lf 2617319431) (lf 1008918479602712652) (lf 2617319431) (lf 2617319431)) (node (lf 98531217821735768159698950) (lf 1098993765584617508) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 66528037642313) (lf 3408215)) (node (node (lf 1812111379) (lf 115455096930340) (lf 1812111379) (lf 1812111379)) (node (lf 1062970472097415308) (lf 115462009143366) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 7986896979) (lf 109964250480712)) (node (node (lf 1564827) (lf 14496235528) (lf 1564827) (lf 1564827)) (lf 1777753) (lf 139105067245789) (lf 117659824472088)) (node (node (lf 8929061901273753084066) (lf 990873288056274964) (lf 8929061901273753084066) (lf 8929061901273753084066)) (lf 794719) (lf 3277077) (lf 117660630548566))) (node (node (node (lf 2885902347) (lf 1117024661869101168) (lf 2885902347) (lf 2885902347)) (node (lf 57730333745221) (lf 1098986069003108390) (lf 57730333745221) (lf 57730333745221)) (lf 16846250155) (lf 3473761)) (node (node (lf 5704458261) (lf 14497079384) (lf 5704458261) (lf 5704458261)) (node (lf 63228026183699) (lf 120960775323736) (lf 63228026183699) (lf 63228026183699)) (lf 1675403390463279188) (lf 123158188548192)) (node (node (lf 319523) (lf 7748299120674179547148) (lf 319523) (lf 319523)) (lf 66526426865689) (lf 1007727) (lf 16913006616)) (node (node (lf 2039991) (lf 7748542319452104507412) (lf 2039991) (lf 2039991)) (lf 1153045214564942040) (lf 3522847) (lf 1008918478797406284)))) (node (node (node (node (lf 1335429) (lf 138554572701808) (lf 1335429) (lf 1335429)) (node (lf 565315) (lf 118753161691172) (lf 565315) (lf 565315)) (lf 1925283) (lf 3195205)) (node (node (lf 918813498284261508) (lf 1008919572671791182) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8634058123378647646346) (lf 118758665027626) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 7584211051) (lf 3539313)) (node (node (lf 10330573015638421454868) (lf 81366276538376) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 64327135158293) (lf 16577880279) (lf 819754097892048912)) (node (node (lf 892971) (lf 93467883945996) (lf 892971) (lf 892971)) (lf 121510733439179) (lf 8657969249) (lf 105565197287470))) (node (node (node (lf 4630585349) (lf 16913006778) (lf 4630585349) (lf 4630585349)) (node (lf 125907571875973) (lf 108858631045156) (lf 125907571875973) (lf 125907571875973)) (lf 15906676933) (lf 3359055)) (node (node (lf 11745222791) (lf 1826824) (lf 11745222791) (lf 11745222791)) (node (lf 130306960629963) (lf 129755526299716) (lf 130306960629963) (lf 130306960629963)) (lf 13577380161132323242088) (lf 98965710462992)) (node (node (lf 778273) (lf 1062942977795899400) (lf 778273) (lf 778273)) (lf 119311441748167) (lf 1153058410315284696) (lf 138551351181328)) (node (node (lf 1974447) (lf 7969939272735994298380) (lf 1974447) (lf 1974447)) (lf 6510321741) (lf 3326211) (lf 1008906384169500726))) (node (node (node (lf 13355835527) (lf 117660629778516) (lf 13355835527) (lf 13355835527)) (node (lf 118210990497927) (lf 1098997064119549988) (lf 118210990497927) (lf 118210990497927)) (lf 13282196226605860044872) (lf 3539287)) (node (node (lf 3422773267) (lf 122609640030246) (lf 3422773267) (lf 3422773267)) (node (lf 131405532717255) (lf 129755660517446) (lf 131405532717255) (lf 131405532717255)) (lf 16443662547) (lf 13087801530)) (node (node (lf 8191210140627507527822) (lf 16375513096) (lf 8191210140627507527822) (lf 8191210140627507527822)) (lf 48934106603545) (lf 139104664527069) (lf 136351522422808)) (node (node (lf 12148170901) (lf 9932423188) (lf 12148170901) (lf 12148170901)) (lf 1843423) (lf 3424537) (lf 136352328220792))) (node (node (node (lf 10403029131) (lf 963880277192114248) (lf 10403029131) (lf 10403029131)) (node (lf 119310502125765) (lf 14496235558) (lf 119310502125765) (lf 119310502125765)) (lf 7584194661) (lf 3228003)) (node (node (lf 12080816274) (lf 852063) (lf 12080816274) (lf 12080816274)) (node (lf 102158438020455122562727954) (lf 14764802140) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 139104664576181) (lf 136352328081528)) (node (node (lf 1466531) (lf 9002677717688710758412) (lf 1466531) (lf 1466531)) (lf 66526426767385) (lf 2105595) (lf 1117002666804314136)) (node (node (lf 136352328237236) (lf 9932963860) (lf 136352328237236) (lf 136352328237236)) (lf 843877) (lf 3260709) (lf 1080977172347093070)))) (node (node (node (node (lf 1335431) (lf 918839889314283574) (lf 1335431) (lf 1335431)) (node (lf 1614019) (lf 972870983906312228) (lf 1614019) (lf 1614019)) (lf 1876069) (lf 3342661)) (node (node (lf 112159850864772) (lf 1117010363385823316) (lf 112159850864772) (lf 112159850864772)) (node (lf 59928551710789) (lf 8707809052178392956970) (lf 59928551710789) (lf 59928551710789)) (lf 7449731119) (lf 3342709)) (node (node (lf 12550627475) (lf 1062930883167813640) (lf 12550627475) (lf 12550627475)) (lf 64327403610181) (lf 16577650871) (lf 918833289694380048)) (node (node (lf 7315169293) (lf 7969876222341210996748) (lf 7315169293) (lf 7315169293)) (lf 9224371956933029675162) (lf 17249050817) (lf 98967724130350))) (node (node (node (lf 2483200005) (lf 981894682815184968) (lf 2483200005) (lf 2483200005)) (node (lf 8412634141899923931268) (lf 14496235556) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 7047274567) (lf 3539279)) (node (node (lf 1224988445433233416) (lf 1062954524816015372) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 121509793800333) (lf 945863680867319876) (lf 121509793800333) (lf 121509793800333)) (lf 1657395039200706664) (lf 138549405024272)) (node (node (lf 778255) (lf 945863679390810120) (lf 778255) (lf 778255)) (lf 135804116164807) (lf 16980599003) (lf 8043708236831480463376)) (node (node (lf 131954281660560) (lf 9002983962463372509196) (lf 131954281660560) (lf 131954281660560)) (lf 139103322218715) (lf 3293449) (lf 119859251150938))) (node (node (node (lf 40133852274697) (lf 136352327729236) (lf 40133852274697) (lf 40133852274697)) (node (lf 8486430125394151096454) (lf 134148204068900) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 7181262891) (lf 3359067)) (node (node (lf 14161191059) (lf 12819185706) (lf 14161191059) (lf 14161191059)) (node (lf 1071978770998050958) (lf 120959835799626) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 16846315731) (lf 112163072270412)) (node (node (lf 794657) (lf 1062968266563715080) (lf 794657) (lf 794657)) (lf 66526426882121) (lf 1153060609606910172) (lf 12482936856)) (node (node (lf 1499191) (lf 93468420816916) (lf 1499191) (lf 1499191)) (lf 1843297) (lf 3391773) (lf 109963243061320))) (node (node (node (lf 11476885643) (lf 9150548940839411433544) (lf 11476885643) (lf 11476885643)) (node (lf 14497161412) (lf 16375513126) (lf 14497161412) (lf 14497161412)) (lf 132507057873101) (lf 3211625)) (node (node (lf 1237015) (lf 16376127604) (lf 1237015) (lf 1237015)) (node (lf 981902380672499858) (lf 16375513192) (lf 981902380672499858) (lf 981902380672499858)) (lf 139104664461493) (lf 119857706909780)) (node (node (lf 1400875) (lf 9395535884) (lf 1400875) (lf 1400875)) (lf 136904298930391) (lf 2105535) (lf 117653516222488)) (node (node (lf 855786745484361882) (lf 8117513229723985657876) (lf 855786745484361882) (lf 855786745484361882)) (lf 106994141370981130044981282) (lf 3211559) (lf 131953475846228))))) (node (node (node (node (node (lf 548869) (lf 1008926175378800730) (lf 548869) (lf 548869)) (node (lf 516151) (lf 9003001981259928535060) (lf 516151) (lf 516151)) (lf 1876131) (lf 3359023)) (node (node (lf 139277) (lf 1117004865827668044) (lf 139277) (lf 139277)) (node (lf 99740291233316286277107722) (lf 107763548586026) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 139104127590605) (lf 3244397)) (node (node (lf 14429642899) (lf 882782497342062600) (lf 14429642899) (lf 14429642899)) (node (lf 64327403610195) (lf 1098993765584797778) (lf 64327403610195) (lf 64327403610195)) (lf 2023543) (lf 138555109433464)) (node (node (lf 1053937981793255562) (lf 1062926485121433612) (lf 1053937981793255562) (lf 1053937981793255562)) (lf 136354476007638) (lf 2023647) (lf 16912121880))) (node (node (node (lf 1335443) (lf 1116998272918945846) (lf 1335443) (lf 1335443)) (node (lf 46734412161093) (lf 945863679390810148) (lf 46734412161093) (lf 46734412161093)) (lf 7852630117) (lf 3162443)) (node (node (lf 5301739535) (lf 9150593984532266614870) (lf 5301739535) (lf 5301739535)) (node (lf 59929625468997) (lf 129754318340146) (lf 59929625468997) (lf 59929625468997)) (lf 16040943823) (lf 3539321)) (node (node (lf 981886983751221386) (lf 6979616776) (lf 981886983751221386) (lf 981886983751221386)) (lf 64327672045589) (lf 13872528070710259515480) (lf 1008905282241953808)) (node (node (lf 11142328850567594819598) (lf 111060070252556) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 53332555817037) (lf 9482761497348356702400) (lf 1116991675312308270))) (node (node (node (lf 13221666949) (lf 927853686309896268) (lf 13221666949) (lf 13221666949)) (node (lf 98530627489893313900199942) (lf 972892974139195428) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 135255904018630) (lf 3391829)) (node (node (lf 10805715085) (lf 1564708) (lf 10805715085) (lf 10805715085)) (node (lf 1062962225558880396) (lf 9003002007648207601732) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 8255348851) (lf 107215270035502)) (node (node (lf 1564833) (lf 13288128520) (lf 1564833) (lf 1564833)) (lf 9076798002144061571222) (lf 16846250171) (lf 112162266251288)) (node (node (lf 133603213615283) (lf 9932406804) (lf 133603213615283) (lf 133603213615283)) (lf 138553499295962) (lf 3457297) (lf 112163072409676))) (node (node (node (lf 1138699) (lf 1080987068757049440) (lf 1138699) (lf 1138699)) (node (lf 40136939708425) (lf 945863679390810150) (lf 40136939708425) (lf 40136939708425)) (lf 16040943819) (lf 3375457)) (node (node (lf 14161436819) (lf 13556768842) (lf 14161436819) (lf 14161436819)) (node (lf 63228026200147) (lf 14093713490) (lf 63228026200147) (lf 63228026200147)) (lf 13724918087124272316500) (lf 13087801428)) (node (node (lf 15101075617) (lf 666609713080860684) (lf 15101075617) (lf 15101075617)) (lf 53332287332377) (lf 1056879) (lf 123158187999256)) (node (node (lf 1107989974220161174) (lf 882786897804951572) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 12987084341976450662432) (lf 3440927) (lf 112162266316876)))) (node (node (node (node (lf 1106053) (lf 1080987067951743072) (lf 1106053) (lf 1106053)) (node (lf 1564855) (lf 93461307244580) (lf 1564855) (lf 1564855)) (lf 1892515) (lf 3350935)) (node (node (lf 112709673787531) (lf 9150593979034708475980) (lf 112709673787531) (lf 112709673787531)) (node (lf 120410282221707) (lf 8707755008982864412714) (lf 120410282221707) (lf 120410282221707)) (lf 1135037413930598604) (lf 3457393)) (node (node (lf 963870385950048390) (lf 972854491231649800) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 51132995624981) (lf 1062970465587101788) (lf 51132995624981) (lf 51132995624981)) (lf 16712130803) (lf 1008885487810838544)) (node (node (lf 2885984269) (lf 972854491231862796) (lf 2885984269) (lf 2885984269)) (lf 51133398278219) (lf 9445859000902036996286) (lf 1117015860944044056))) (node (node (node (lf 872488965) (lf 123158188736608) (lf 872488965) (lf 872488965)) (node (lf 97926681115943859833552900) (lf 1062957271447273508) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 7852564517) (lf 3342667)) (node (node (lf 13892722831) (lf 12818087944) (lf 13892722831) (lf 13892722831)) (node (lf 121509793849541) (lf 118760409858116) (lf 121509793849541) (lf 121509793849541)) (lf 16040714415) (lf 3359103)) (node (node (lf 761869) (lf 11408850952) (lf 761869) (lf 761869)) (lf 1761367) (lf 17249018101) (lf 900825488254631952)) (node (node (lf 1071961176664260750) (lf 9396092940) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 6241869901) (lf 3285391) (lf 9150485876150976970798))) (node (node (node (lf 4764803079) (lf 1080976073640771660) (lf 4764803079) (lf 4764803079)) (node (lf 118211393167559) (lf 990910671452045348) (lf 118211393167559) (lf 118211393167559)) (lf 13282196226605860044900) (lf 3424599)) (node (node (lf 3422724115) (lf 122609640030244) (lf 3422724115) (lf 3422724115)) (node (lf 1695823) (lf 118760544075846) (lf 1695823) (lf 1695823)) (lf 8255332435) (lf 107215270101046)) (node (node (lf 1237135) (lf 14764703752) (lf 1237135) (lf 1237135)) (lf 53332287348821) (lf 139105067180253) (lf 119858847760408)) (node (node (lf 8929043885775664726162) (lf 1062930883167944724) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 778331) (lf 3293461) (lf 119859653804122))) (node (node (node (lf 5033385995) (lf 138554572800112) (lf 5033385995) (lf 5033385995)) (node (lf 48933166948361) (lf 1062958370958917670) (lf 48933166948361) (lf 48933166948361)) (lf 15772246187) (lf 3490145)) (node (node (lf 10182981044251920580612) (lf 14496292952) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 102158438020456222141603906) (lf 14496366680) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 1675405039932047444) (lf 123158390112352)) (node (node (lf 352291) (lf 7969660049559096819724) (lf 352291) (lf 352291)) (lf 66526963769417) (lf 974959) (lf 109956800512024)) (node (node (lf 1581237) (lf 115458653700116) (lf 1581237) (lf 1581237)) (lf 1013431976714764448) (lf 3178789) (lf 1080976072835465292)))) (node (node (node (node (lf 1597573) (lf 138555109572728) (lf 1597573) (lf 1597573)) (node (lf 581699) (lf 129749620146212) (lf 581699) (lf 581699)) (lf 1990851) (lf 3227973)) (node (node (lf 918813498284261508) (lf 1117005965339295822) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8634058124478159274122) (lf 120957688315946) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 7584211047) (lf 3178869)) (node (node (lf 10330573015638421454856) (lf 882786895388639240) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 51133264076869) (lf 16577880247) (lf 102266662158352)) (node (node (lf 7315218445) (lf 8117333081340843999244) (lf 7315218445) (lf 7315218445)) (lf 121510733439131) (lf 17249050873) (lf 900818893198131246))) (node (node (node (lf 1409392645) (lf 918844288031883336) (lf 1409392645) (lf 1409392645)) (node (lf 125907840311429) (lf 1062958370958917668) (lf 125907840311429) (lf 125907840311429)) (lf 16443547845) (lf 3408207)) (node (node (lf 13892706439) (lf 122604942049292) (lf 13892706439) (lf 13892706439)) (node (lf 121509793849485) (lf 134153572876356) (lf 121509793849485) (lf 121509793849485)) (lf 1657386792662171752) (lf 98965710725136)) (node (node (lf 221207) (lf 11945787400) (lf 221207) (lf 221207)) (lf 119311441748119) (lf 2056315) (lf 7527172381168909221904)) (node (node (lf 1581201) (lf 8117513225325939146764) (lf 1581201) (lf 1581201)) (lf 6241820749) (lf 3350935) (lf 1080963978207559734))) (node (node (node (lf 13355901063) (lf 119859653066836) (lf 13355901063) (lf 13355901063)) (node (lf 127008023109831) (lf 1062970465587003428) (lf 127008023109831) (lf 127008023109831)) (lf 13282196226605860028488) (lf 3178841)) (node (node (lf 10134659219) (lf 122610042732582) (lf 10134659219) (lf 10134659219)) (node (lf 131405532717199) (lf 8707854103567829532742) (lf 131405532717199) (lf 131405532717199)) (lf 16443662515) (lf 16912957603)) (node (node (lf 1318945) (lf 990907372917112840) (lf 1318945) (lf 1318945)) (lf 53332287348809) (lf 9445872513900345131228) (lf 16912908312)) (node (node (lf 16443154611) (lf 945837291111497748) (lf 16443154611) (lf 16443154611)) (lf 1827035) (lf 3490073) (lf 16913006772))) (node (node (node (lf 11476770955) (lf 1008916274136907848) (lf 11476770955) (lf 11476770955)) (node (lf 118760746303684) (lf 14764703782) (lf 118760746303684) (lf 118760746303684)) (lf 7584194637) (lf 3260771)) (node (node (lf 98966046916740) (lf 1826920) (lf 98966046916740) (lf 98966046916740)) (node (lf 120410953375891) (lf 129757136912476) (lf 120410953375891) (lf 120410953375891)) (lf 139104933028069) (lf 136352529645688)) (node (node (lf 1315106069256880132) (lf 76968364376076) (lf 1315106069256880132) (lf 1315106069256880132)) (lf 103972048137830297584173128) (lf 2105591) (lf 112155823800344)) (node (node (lf 102816351084699) (lf 129752305074196) (lf 102816351084699) (lf 102816351084699)) (lf 942181) (lf 3309861) (lf 138552291000398)))) (node (node (node (node (lf 1597575) (lf 105565330767926) (lf 1597575) (lf 1597575)) (node (lf 1630403) (lf 990885382684229668) (lf 1630403) (lf 1630403)) (lf 7315726437) (lf 3162439)) (node (node (lf 1171471) (lf 1008926169741606996) (lf 1171471) (lf 1171471)) (node (lf 42336231399437) (lf 8707836073776157229098) (lf 42336231399437) (lf 42336231399437)) (lf 16175194347) (lf 3252619)) (node (node (lf 14698111123) (lf 1098959680723648520) (lf 14698111123) (lf 14698111123)) (lf 48933972254741) (lf 9150697582724241866934) (lf 927840488949137424)) (node (node (lf 892941) (lf 9002893890470824935436) (lf 892941) (lf 892941)) (lf 9224371956933029609626) (lf 17249018097) (lf 963869287981432878))) (node (node (node (lf 4630683653) (lf 1008916280579457096) (lf 4630683653) (lf 4630683653)) (node (lf 1026930679425286276) (lf 14764703780) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 7047274535) (lf 3162451)) (node (node (lf 1224996691971784716) (lf 122605478920212) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 130305886822541) (lf 9002956971651933814852) (lf 130305886822541) (lf 130305886822541)) (lf 16175194349) (lf 12886237208)) (node (node (lf 86441664369572614215221262) (lf 972885277557686280) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (lf 118211661586583) (lf 16980598971) (lf 98967723819032)) (node (node (lf 1466419) (lf 9003001976861882023948) (lf 1466419) (lf 1466419)) (lf 139103053766861) (lf 3326217) (lf 123157786034272))) (node (node (node (lf 9740205138888510980100) (lf 16913006676) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8486466154191170060422) (lf 1099008059235991588) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16040960235) (lf 3391835)) (node (node (lf 12013723795) (lf 11409285162) (lf 12013723795) (lf 12013723795)) (node (lf 1071978770998018190) (lf 13556842570) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 16846315699) (lf 112163273834572)) (node (node (lf 2214797329) (lf 1062970465587003400) (lf 2214797329) (lf 2214797329)) (lf 48934106505241) (lf 1139548161054703836) (lf 109964048269336)) (node (node (lf 11437512784544503578646) (lf 107762072190996) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 12987084341976450695256) (lf 3440925) (lf 1008916279774150728))) (node (node (node (lf 13624369291) (lf 9150593976835685220424) (lf 13624369291) (lf 13624369291)) (node (lf 1663051) (lf 1098993765584617510) (lf 1663051) (lf 1663051)) (lf 139104127639757) (lf 3260777)) (node (node (lf 3691192343) (lf 16375513183) (lf 3691192343) (lf 3691192343)) (node (lf 1089988771729391762) (lf 134156257230956) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 1135043461982863588) (lf 123156241842260)) (node (node (lf 10994736874783047434250) (lf 945832893064970252) (lf 10994736874783047434250) (lf 10994736874783047434250)) (lf 136903762043081) (lf 2056439) (lf 119852807913496)) (node (node (lf 1126004372998078634) (lf 945837292588253204) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 1892581) (lf 3309863) (lf 16912908372))))))
set_option maxRecDepth 524288 in
private def p18390 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x179e30885e68bb318442ec45cb8c22172a09fc671027d18ce33886328c1f19c431d45c98ce217222ebc6710bad0036307800c8bf3183c2fc45bf8c1e16fa2d8c6650b6119e6348868e8c731a4431c46498d461922327c6a30c9d197e356865e8c8f1ab432346318d5a18c2302c6ad0c0919d635886748b6b1ac42da465d8d621972325c6b10c9518d635886348cef1a2434d46638d12198a32dc6890cb518ae34f862a8cb31aac32c45ed8d5217b22d4c6a90b5118fe354863e8ae71acc2b946758d5e15ca1fec67707f919ce33a83fc8bdb19cc1fe45eb8cf20ff209fc5eb027d17a62f4813e8bcf17b409f45e38bce04fa2dac5e3027d00362da800c8b6316c400645a98b5200325cfc0470c3d0e461e7839086630f44198433387a20cca169c3d305a50a1e10c82868507086414142f584360bd21f1c3cd07c50f7e1e683de87c30f341f04b9582e62e52533c3d714cd2d461068b5081f70f5c07d43f387aa0fca120c21d04812e0e1068b82971b088c5c64b6d82c62db25a7c221169d2cd610a8b34968b085c5a24b2d808a2cb2352c21d0d4906be10881ae85c30f6c170418382e6060a0c3c173030d06160b98184962b088458a423d843a08f21ccc3d7073108e610e8238852f088414b429184420a4216dc3db05b50b661ed82d885bf0f6c16f41e7841e079a17dc22305f50816106820483ff08340ff41fd841a07f20c4c17303112c660b98b18839705d40e541cf82ea073a17ec22305f9097e10f825e86970f641a5434987b20d221a3c3d9068d074e0ba81d2839b05d40e641d182ea07420c5c1730315098610f826084bb087c12e4259843e096212dc21f04b50a4e1108292852b088414a430184460c021a1c3d906850d161ec834487430f5c1d0439d87ae0e721cdc3d707350e7e1eb839e87df0f541f743ed87aa0fb21f8c3d507e12e1e1118b8696eb05cc5ba4b2987b22ca25cec04716452e6e15d848e973304545cbc66b0bab1a8c2ea45e58bca04fa4edc60d0ca719c4329460b8d46182a4e9c9d313b52e560d4807b030d2ae623d84810835299e09180fa93f705d429f853903a502d605a80b1005508b610a822c93af275c1838321063a27824ebc9d7062a0c444f149d793f60ca455c42ff84460bfa4e9c9d313ae0ca453349d3862a0c444e94abb862a2aea5c9c329062a2af25a8c53f03fd1e260438b5102610f9e1e683e689430db41b283530f11127e250849f08352e4633586a18d461a82582c3cd02ba0ecc1f14a7f93d22b0c1848abe94db281c563831316090bfe27082fe93b7276c53f831314d90bfe07382fe971f010c2fe4241808a0902100c20d0401180e3078602971b03741804b8b87b20f541c34b8983a600ac0c0812104052e1e1eb83d905f52e1611180dd05fd2e0e29f820097032e044e4830b13992e06192831314912d362cc8b4c96ff088c17f4b7d887a013c2298b7b80c22cc634085bd8cca16f2303cb310c0d2de605281a6840708341014b77841a14fc1014b7588de02040c44b73895a12a420d43f38b460fca39bc0870e6d258613884230459255e214822e8c37199430d45cf8cca173a2e8c60f0ba125064ab89610622250216ec3d5015e0b725b8c5a507e12dbe24d8209014a06925b6c3cd0b2a0f925b5cb550b2e163a5b4c21f07b60f641304b658b4a2d925b3c113064203ba304c6a90c112d961ea816707e52d8e05780c883bf081c0ef4b618b7618525afc03504552d7610f8055017209825adc6b10c0d054e0a3815301912d661e683e5026219a42eec6ad0bb92d5e25d8b310c692d5629d85390835027623384b081330264008809c96a7254c14e894896a304e405f439382360e4a59bc3db01722cda5a7c079052919be338866e8a8f08342a38b4d893e163a5a5c3d7041a15242c74b4989a2106c2888502968f10940bb4b458882014c1254b4380be2d062f885bb8d5616ea59fc53f0b1d2cf608a8b3b8c961ac42e94b39864e13b230bc6170d0f1a7c34345af8b5e1a6c27646278c4e1aa43094b35885a00fc194822e965b105c2018241857a0902594c51d021a0d1a593c15d027e0f8c2f186b10ccd17362fa86890b991a96022823c8c5b14a4314c5d70ce21a9207dc53d073903d607d801301e917f603b80928bf70f541f945ad844211bc0408292850b03c40108007018e024a003c0d901ae0552001c0030c5a2c9c0198b2b043a00b41208033086a290a002cb2d0bf5000e05280a7017618b45948b270066001c0018b3505320acc51c845b050a18a42d685fd000a284a59bc4af05b92cd6016809c8ac3065450d423b843a08ea2afc55f0aea1582300c3db05b916de2db8600966717fc311c6650c452cc6358868a965f1aa4313461f843a09022d5c5ab0c3d00160028001087e05e2596c6a90cf52cae15f8a429647087459146438b5e190a33ec5ad0cf9139e22983f909cd2ca60198a40847f087411f4b27806a00cc5124b258d5617f2591c437048118b6019802f12f9036e06d80f88b6716cc3164b218b22149a58fc6a90bf52c7621f84529637030c2e3c66d09231a442e3448d820e042c0154109892210042464105821204140154b1980f606a40c54b1786ce0d941a7878a962b011458a4901808603e201bc037120200bc0198966920300dc48a8039120100de0188037007a240a58ac2b30481) (ReplayFast.packedGroup 6 0x9a64d98aff033a2912034c3ff005a003c4fa826915fa01a45858a51033a26ea034c401083a0ffc01689c314b6258c4e08c45099203440168011001e0bcc17a832f071a097c14a8ad915c6013c03484ea9387270c4d74c45988a1912275c16b0992034410d85a9001a1a5c32284ea9387067452044eb85e613ac1978521071109a6134825f065e270c642896319062c4a4e1c9c31222320e0898c82990b3214089819d124d3216641819d14b9320e06884c905e619142e880ee84d309a44d18a35033a2b62134cc8504d2320a642c76f0226320e4b18927033a2442606c4fd0ab1241e28e8c0c807300e40198906964b2c942f848dd886201040bb48bd8866141245cc8c711ba06340cd88b9186e22f246ec8dd118d3206089806098ff118c24748dd831a237263ec04318f703740794c79880231de20884fe98eb0e3c17a4c738b6e1872638c019012d31be0098021012931b60098021013531ae264831518d316bc2fa4c67862a319626484ec98a7311434e48fd8806314a474c8e9062223f2631c04d00c131860af85911785237661c88dc988f0ae46234c5f8bf20f9262ec05f1662114262dc27b047d316621e845098af05dc5d9822a915f010401a88ae831710440c54c55806a08b45b0805e9847188c2f54bc78812123a328c5bd178d18e631c86508ce30ffc204848a8c5318a408a46079846181c3384c538822123a628c4330aaa13fa5e3c04f00c114062088500889f2f1c2274be197c205da613cc270d21313e5e38450989b004c30f4c4b885e05da5e4c42517920f92624c1130ee9311e2318b4e988b17e40bb445d8a420e2a038c07108ba0a1a120c4370481310e30685d70229310615f861e987f135427f4c3d81ce13840e94c3b857e08f261cc20d042230ca61bc20d04222efa614cc2902ed30d629881f4986701dc0c14c31886a0aec11c4c2f84d610f402781e08b9b03bc2e68176985b084410581bc98570cd45c24c2989d6309e33b85f4984b276c1994c23893612e260ac3611829137e17c834a89b7137c26d4c21886e1a925e6c0a917992fde0b180a717ee0f9a5a0c061168205da1cec1250a920e7260fc0ab015a00aa3aac59b0ea919960b38664983b146c0f34c1b82ca17ea60cc16317c5305e0b183e6982b04042848330982706fc27281da9823039401541c381fe142c0e14c0f86c20db444d4c07980e1e141b18774981b04341a54c0b8a12149a5cbc0ff172d039607280e102a930261b8836710f1301e1b783650edd2e5e2c9816106e62e5a5ecc05d17b1205e0c384a7102d301625780b905bd2fc60818bf0980701dc600c465030d2ffe14781250faa080a345c6750d152ff62e380be97bf16540b18bde8bd317a405f4bfb809a05ea5fcc05d022d2fde1688bf58c7219b25f9c10d06912fc628681de851f0a3c091839e97df021c4ab45e38baa178a5f6c04301252fae08d839097bb19f430a4ba98102061a40bc46f0c01204e09282008e572f74395480b8802104428147d5830e060c2378ba88f8306ec08447b9833628fa395c72b0fa91e9e2c084c28e57204c39587d48eab0f041f8472b8362205c395808702b61e9c10480a5017e1f042e08b5b16de05f45bb8119024a202c0f583cf0eaa1ee407f85b497d303b409848138372204a5f3c5a502ce0b041f84be58b8e2f025f1c0a7017d2f865d9822c97bf126405389568c97192c33383e697bb06dc3ea4bdb88ee12e25ecc0ff022d17a624885e88d171a2c25c4bd7886e140a5e5c49b014a199c3368b5b092219e45b78bcb017d2f562bb857f0ab92f4e2cd853f0ab92f4628a858e979f0a045e6c49d05a1136e26d858e834b12740d24bcb832e12e25e4c453178f19f42f84bc58a7a0ef42ae4bc3814a126c4ab4bc1814a02fa5dfc46503092ef61138aaa977710dc11f4bb980ba03025b3cb6709712e5e1f38b97022d2ede022823a976b166c1e08b7c976717e430e4bb180ba0dc406185c707cd2ebe05482d2975b15241d04bab81da04525bcc49916f12ea6092839e8bcb17742f24ba7833a26522f0c5e1017d2e9621a8238974712641684ba1862a2ab25c4c14b01912df60b283f08cdf0a2c59b460f82c6029c24c84b90d2619bc30783e705a60d3412182768acf04942a4839e897b093c16d44b7897a159c25b4b79814e0b425b8c0790135091624c824505a52d9e5ac83e696bf092c5acc66f0d252d3631a85c0834f12740d345e189221782321c6430c312d1e14f8a2496732db42e380c0964f098413c4b1b80f602043004a7f82c6022c58d824a92c316c42f5457396362db209fc13f0ae5255e05f84b90f13172c34a46b38946130a358c0e709c2074207cc00f003603e2357c17517110a1602182848d5b056c3c446ab879a2c9a273c42109cd1aa61358b7c8d4705745ac469f93ae29fa34dc03116cd1a462138b388d1f10bc2764689806a258229dc53b169919c61048b788ccb0f545b8463b842a255a308c21516bd0e4e1e7839287cb05ac5a341a5841206920bfc16f02fd0a2610c828884970f341f241e1842e092a0e1c20703c105ee0b6817a82f305b40bc41a78412069a0bbc16b02ed05c60b881c2838305c40e0422b842a08aa114c215045108be10a822e85e7086c1794247842e091a124c2170491093610b824c85df086c17742f184360bc2168c3d305a1)) (q (ReplayFast.packedGroup 6 0xc546144cdf89aa140a66ec3bf073d01ee03d818699b72dfc1d04cd782c203fc66b4cd9844e0ab2314c6290a4d0f9e2c983e699af2e641f04a87953209c45434cd582ce1d52669c36f096930be07687fc8f6703b43d94b41809e30bc5a0805e896b113425a4cd1921a26bc1388998999f188c4854ccd85ca0cc20efc0ff03bd332e0df81de99930e7c1cc811f16fd331e2848332998b16541f343df8b2a0f7a661c3bd073d33064918a2504e2290265fc041045d208e43484b5104532f62c6858b0b0a079c0fb815499770dc41b988429973093c25845e38bc6045265bc0e302a932d6057807500f20f6c64c82da9967049408e8300964b2c940bb4cb192a62bec1358ad4995f0dc460b490b8882242a606c0e506012e462c0857918190d761ae83690ef922ae15e823a914b01d404948738b262e423c8c47710e51e363c68791114a0d9c4554bcf8ed621a41b3885c8c5b142c3168bce995b01345b04ca3887e0ff4002c00508a122861c081f48f1b22843c683650f0522861b9836d1141326602b833b04bd301e5b88c06991f16042bc83c10aad04fe28580ff027d322e2c9816106e60f9a634c00f18d12d1614e861081e3010c07846238bfe188c5a24c7580ea026a25ac5910969316e018892098532e641f34c159662017a078c0f1181300840494b9186de2e441f34bff8a620e2a5b0c03500be2d8430844b58a1612d429486a10d192fce101812101352f86655805e97b3132c067817095c72b8c1154bb182be2ec220bc515082d181e24d8606979f057c5ec48a78a922ffa250c4a1114d230e0b188c28bdb0d642f645cf861e173a59fc20d167d2dc61b98c0896d302a45e74039808200e226fc51509bd1a2610a8688962f108c64c4ad3808a0acc5b84aa9872a0a5220bc419082e123401582550691251e28e8bf29273135c0eb850283bf142c0ef42d384962fd416948db8886097246bc05502a9235646d88d511ae09ac55948d591aa24ea46dc8db11aa24e246dcaa911af09c41338ad291ab2544132894687b70f6c057815491a71f2c0768742914f2c5c3c78b1706aa229a468c4a70835230e0528bfd16d922fe053849905a522de03b8188916315e42c085568ff3165c29a464b85fa100c62645ed8b2605843258c148b9f034463a45cd8b6e188c2fb444b989e05da21ec03d02ed0f5e07a88c281df10f421f843b01de235c1eb88d111a60f641ed827504b10f5e21f83d708960ca418985cd11b5112e21f80ef11ae112c46d85311716235a225c3d7007e17b41fa844a87af10fc07788d707ea230c2f683d71946010446a88db0622112e5f083f507f2112c61440ef8b9e10fc07788db0a4a0d342c3857b0a6a22dc3c245cf8b0e0d342bd80ef0a6a22dc64540ef887e03bc2e6cb8711a903be45b83d507b2173407787fb06b61fe2077cc8f0bda10fc4588273086e22dc1a683f5087600cc0bb85f70b9e16f40308b69001203bc461804718b503be01e80ee8b9b22dc21f83f503b217b445f803d01a2173408988b0991f234445b83f5195e17b2343c68708f123660ec80f4916f10fc46c88db170e22dc46a830511a1236621f8307064232b446a48b7887e2e1c46a8303191e236412088b6995f01041368be0995b0f5c4614b6987b20f6c12c8b6904c6012c0304cab963e16e2654c04117c1329e0268453000a05e2652c077030d328e2988b8a968316fc3124801806601345a0474d8e9a20043a8474d86b20dcc3a64ca18866140a61dc435008a30ea64fc045047d15ce0b18572993b008400880f28d5300bc3544c9b835e06f264cc2710c21325e21f8450918b11940c445ed887e2312176c5a905da17b245fc43f117d0e161ea83d90709234621f88d091b310fc46c4c9599220f82649c465091132465ac84b8991f06644654c8b991e0f541ec8c8b1139323e1ea83d9181d323602984410491310602284351881322e1ad88a297232e442944c0f86e6303a028c0510b5116be2d78618978f0ffc5e34c898fda0ea43f54c87857e2e72642c2bb173f10d45cf4c83810211bc14b4c6b89ae0742634c0190125319e0f381f4834b02a40d24c5f82ba2fec1254c4b86f2196430a4c458b2a2db45fdcb59097520061b0880087af0f641eb8bfa970f13545c34bfb81ba0bf25eec46305212e262a4812504052cfe2cc8b3e95c72f742284a5182822e22485c05302f1242620881888fbb066449142f5808e0bd448c469d8b0a130a17ac95505ea248a34dc53d07311916232848e85eb00b417a45d188ca122a17acc4b085e31aa179c463052508de3bb8373110908d6237829480d301140238437086a08dc11a806905ea0bcc18a89b289d707c41c542f385ea0c5452282f5062a067457f406980d20bcc17ac2f512d50ff621f804d02f10bd64fb819d138d0bce200841d07fe00b40098011001e09a427589230992034410d816b0ba2244c32282f305ea0cbc1c6825f052a2424485843d08b616bc1fe464598be19122e8c19d12a513ae201841d07fe04a427545b7887a09ac027824889d7132427587dd0b6e1a7463345b7899203442e885b70d36260452881d318ce04b434b89830c7e0bcc17a832f071a0e141e483e90a7e1562528c1dd12ee270e21f8bfa8fbb31a40bb44eb89920344275826b0fba0bcc197825f13411f7632285f907ca25f2275c1db0fb9) (ReplayFast.packedGroup 6 0x24ba2dccb41103221a4508804d0b7121a60c78a8a9033264c0c8897a83c320640f08933124e063c4884819946a2a340c789a283c3013c0f0405380a620645a08827925224d40c7891290332a3c51b818f1349014e542896315b2014c0f0461d9a3e119c16345bb836606ec0938103176a0e2c2068387036e023c06280c7012218741c38d11091a339440c8c108b73017c2dd85f107ca28ca0f0c05f0b7216ec2d585f103c20fd40bb8a4090330e1c688838b069a110c12a8275013a00ac1618cb7074616042bc855909ca07a443088331062164441783e30cd61a84293850b103118760938bb5018a06cc0dd84a7049e0b6c1598d1e887310a401a861119d21874027804d0bf205dc508435389fa10e21a8c35106a520962c085790ab22e4427a88d0824f07c409348238752220a093c1bb036610342c08127029606cc055877d040606ec06281b7020620ac41288308ef316042bc855c8ecf1de444741578b2a208a093c5810af2040c2ac855d024e06ec0db83c502ae1d9c2efcbcf19f6177a3b3c8610926209c434886d0ece0cca413c8310b2220ac249882710c30574684482788ee2d9c41747798ef20db4442478f9362064c54d45d793562a540c78a3c82af04940eb8b82824f049c081857902ca306c1bd80c907e21e3c68085810af215645c884f50482234443a8278824f049c1ae8369024e0d740dd81b70926055c2eb4825811a11dc4d845d78bae20fc41b875f1082164c0b0882388ee2d9a0abc1030b0215e42ae812706ba06ec0d981571a0e0e2c11c8d0e82af0e8c093835d037606cc0db8103094e2e44329849302ae175a410c8211989055e064882f02ae164c41883e3104311345fd481d889a12ea3b9c19d14390d760b280c886a70d4c1ae887906aa21f21a1c58508860d0c6864127837606cc0db8103024e1dcc1b4838b1a0e1a9468088db11aa20dc420847715e11dce3b984fd09ea23443c7c0150046026a3b9c1030ec9175e2eb876790a211dc43641278366339406381b7020615e42c28c1b07e20e241de8d010eca13f427a8c210b16049c46d88d5069605245bb8828824f129c32981268ecb15e42c085588b1716342c58c0c824f163425384ab169e32d416d809b1932004c093475993fa0c444f24369980e21dc3b9878106d21e3a2efc5df0ecd12de5ac84b68ca70484319817511a118ce0e381208bbf0d943b145d78ed621b4434816119760cca25ac877180e1d9a199c59516cd040e0dd81b3036e07c40f4845f02062ed419984b5069a09ec65c84a110ba33ec3b144b5976a12d43b5886d104e21a42ca80ff160a217225ac471092612d40ae85930bae2d9c3b445d7896a164c0ae84710926175a25acbb5081a346c417433388e2124c2ef83330ed632ec4344333866612d22efc4710926177c3b5886d10d218362ca815916cd177e2388493096a124c2ef81610b26175e5b385d68bbf124c41145d7904a33b442d450d833226aa081c45f0b0215e424584fd086a040c2ad845f08e2124c68f83a30a1a1dac43688690b2a056465d8c948a1b0e8c25a8333104605841f085930cda19e41c584b91a1e210225ac7690ebe1d64669876686670dcc1ba883e8207117c2458d07015e10d427e840308e215e4249816518360fc45b1834d07460ef40428ca5169e33f416d81db048606fc68a8b77023212d41bd81030ed6209c43080ff0a1a175a081c3330eb21d9428581030baf30945f8433382b2175c40f882117d2142408083330c9e177a2ebc50b01fe077c30686530bae0ccc08a80ed10a912d625a876b10a221746758842896b18cc3b4875f096a1d62319cd210b2212e434686930c1618cc0ef881d103e336440d4d21909e2104675885a913b22741ad87849a3f09e413e8cb9070d0d661ac87809a3b32e413c4d1b890e117c2c08579024205d40e381d70836156c22182bb04f104865a88121170534660a1814f0191345e10f821d04ed32de2c0811d196e081268accb703a5344e0e981da9973110c65c4c598502269a0bdc05302f5039e073830096e305041f84877980e2dc41ba836d10ed09961328c58996f16342c580df196d344620784150961103610f840c95df0cd413c4875888609823c5c24f070d1dd626b81ce881b08842068771815e0b6a3b7c59310cd0dae056805886bf2534567826b15dd0d761b6836110e90d4e3b7877106a61dd21a8c35106be0dd41b5889c86a30d743c283510f1521961d688649a1f2534557827115dd343622182589a0f0ffc6834127824e0f6a685c9eb13ee0a744ef4d0982b21d9a411c867107e11344114d07880212c2674c42916c130462c6858b0b0a01641a58223182110362068ce880e701d403981549a0b01140494d0380aa09723bec469030d0d661ac877c9a03003c00c809a96e32dc4451836b10fd33fe0868b9903cd33f6021809b004203ca67dc37306da2162355c3a902361aaa5d4c469175133e623b87f099ef13d467ac5810af21564160855a99e705d40f34cf1803a0972677c40b082212c2409c1c71025332e3058cca824304840c34ced81fe2c12675c0ed044e277a674c4130961339e22f848899cb11a46524ce388be122a468c4ab11a1338602180f286870d1c1a1810b04b930a6111821f06852e660ba822309c2106a582c36702c203b45cc8b0498170d9c08085ed1816))) (q (q (ReplayFast.packedGroup 6 0xd1a3c1c57703cd0be610f8253020e0d1c17c841a8f03108c21f8ae28eff166c1e083ec8ec71c343b14777886232a2034c23b00d208e2122c0a706ae09145fa895c8c7305741d4824a87cf058c1f343318a120d840808499014e0b4431c833088df093c5854081810211bc0c346518ca217da3aec39506011d060ad80891785141620084110a090d061ec8bd085bb136c0e94133821a14740f340c38682098203cc16500f20b742bc858d095632d460d40bd817a04cc06146478c8e0c9c18d8a548c8f29641908a4e865b0f8c19686470cd11c363c281b117d61ddc0db870d03721e0c3c38781010e1d04461875d07460ea4453877e97d706dc38681b90f061644043815b17d51e1e5f781670eaa1e1a5f7c1b90f0616440db870d010e056c3bb8beb88ee2f0c0d88740896f12dc5b6478583e61e125f0c5951796257236ec6df0dba00aa5e7c51d07112d1e5a38a38975f118c14a4959858a256416644b1884612c25d6c305063a26e25d4c173035d2e9e2178c5318c92e461d68bea8c9b02942f445658aca158c17283310722197c32644ad842212b42c744c3890a130a091c3bd01f5047e091811e8c5303b41b686288b3f167c2614acd8a822b341cf459f8b3e166427f4b4387160e1c1278b4296cf05941f74b4396860b7a5afc1250a9208025acc14707e12d3e255825705bd2b3611084331599047e08f802a9687053c1a54b418a7a0e8259dc12517591e3e2fc80dc8a8b166c1de8b710f1d15062a0854508352c6e2518600961702bc16f4b07808e08fa582c015004e03ca573c335072a2aa420882fa95b311842318398912f149444b4acd88c6106a564c4bf0b1d2a862cd8c1a8cc3190c33083b8952b167c2614a8f8b3e2a3628985349517006c0794a8980f2025a543c37b16c90ee61e783cd07710bbe1e783d109920bba533c01b16fd190e1e983cf08b60a0a068c643079e0f4406882f08cc32cbc3304a61857e0262524c5a307d91ace2d186b2946f013c1234a3588b60a1a44ec49907662272513c4a316363002316c3750c5908d604082349447005401180969423137426c858e8a2b14542c784dd0695282e1868a2693fb0c4452449cd86460ca44e649ed887e00124e4c4d309a2163a4d3c15b17dd069e05481a68a5315bc29449a581da0d5408a8b3b0661268e288850f0835264e23288b6931704041b08cc692f70dec127827a923706f405c84af1235258e0af8bf892bb165460b4349849e3012032c4f10ff1018e289834880030194000806292b716841c083ec92b3118c14b4933888a163a498c2c9058a249e21a823e923f0c2c1918b0692372cdc5ba81ae922f126c40ec591103924462198c77091120964128aca881f103c678490587fe1024244405584b2097c02a860091b7118424448218b222082451c5a10bf522762ca8c5e894f10c425348138b2621aa3b7c5910edd1e3e29e8cc28c2f152440944df893a2eba250c03307c90bb608384de8437086c176422988f2185c114435989420d6444e88a286b3303c1ac4467832e1e3a148c4670521223e67f8b2890fb1a7c4eb831f060a280242bc8590752215a43bcb7505890a6e14d89a690db0ebc1da889e90d310c40208c56904f0c544cd4825960e0c4c505418f904a063c4e8482586220ca44e4481995ce2b34135894a8ee705945b146e581da0a0417289ec87bf165464883de8d7f16545af84b8832f065c0c88ba6832f065c4be4653884a09ac02783428c67341c671461d94ce0bca2ddc3230616256a2dcc04d17c1162e21a8ce2896310b452e44a78852108c52d4439884a10ac2188ac885ab290c14e8a3884ef09dc48b891b0622247a13bc27706520c4c4ad4277928a0c5449e418f86262932093c4cb09d9040e51389c5062a28c204ecbb711a9014e543892e803b049c0818053003a06cc0dd82d5013a08c405d818f1a2e098c13d844304ee10e40ce8197832e286a21cc97d032224141a981911315063e093810300a600740d981bb05aa027411880bb1a2e098c13d844304ee209c21c84a7031e064c511418f884a063c55044a7930e10944e044398872064c511840d14c510e64c38991081b01341a1427782e611a40c286330835027613b809d058d0b5609381f1176a0da40dd81b3003a040c09380530176103416a8439094e12c43be8011172208fa258c58b096226040cb8a1c89630d4c258458b921e065c4984353809a0d4a258ca61031e263a253cb0b1502294c4ae804d084a0d0a21cc35f1356110c57881970ee605cc234882509610b561638ba90bad027622182d501390076093810300a62ed405d81b7036606ec06280c7081a00721a9c42b068700cc5a1817685eb28bc0c68a88803b339414c81f10ef20efc15e835304fa0da41a1801d19de0bd200ec4430ef20af413e83bf0b0a129c3298cf7104a162c00e825f10660d1c07e8831105e1b9435f859116090d0e578835f068610e455743439262064449242f591b60d0c00d830080a707c402940e789c2039a16ac2d5058d0b6e17a895883c300f448b40dd885605da029c12702062ed41c585bb1a3206cc0dd840d070e0cbc13180bb0b0a187411982750696078405580af0efa344460f80dd006e014a0f0c1b30376040c09380bb18f61de401b83bf055e0b6c677830100421df4029c05303c216e44868923031e) (ReplayFast.packedGroup 6 0x2ae224fc017093d172600b86ae8b4b005c5b54573802e2d222b2c01716a9041600b8104891b005c246402b802e00aa20dc0170835158e3a6872a8a6f0e1c13d40c3888a030a287c53d19b912c621884b089870b0404c40658a1e019205ac0170346005405a44a982c2302a220c3b710d902be0578600882b022c23b895687370dcc64584410cd5065e2cd8bc4827f0fc40a181e6804f05d40b9802716a21b4c013817502e62d440f786ca804f1be40db86bd03d61b440dc87050d86057c0f98707002a029436b8591002a126c104817502e60e6c0ff81fd0e0614dc08c83cf027d00562548015036606c435c4015804e12a42b981b503621bc437080bb004605cc00a8197014e12642ca89a6832f024c0cb4027804e12a40d886ec87332bdc51f8191152d08162cc84c282af08140ab8700840b0ea41d986fc82af0eb437f4027895206cc013412382660e22013c175004e15d40b984a90af206bc0a582050b4a1b4a013c4a90aca06d4011801502ae06c40498027036a101c20a84890ac5009e00a8023012615cc20c8027082a0f043aa877f073205040a2837b17522dfc2498123052e0b2423886b90dc21bc437a80a70b91103e1dd829682af15cc207815702ce179446a86d88bcb0054203823e8b9316444d341578ae606d42038023082a00543aa83f1077608fc14b84070046105400a81568acb12a40d984a9144606d42b24573817212bc5d44565882a101c245856382e6119a288c53d0ab512a636284a90d910e6e092839a895305d40b98b50894712a40d744418a1603fc2ea860b0d4204540ef852701d6304a100c20103fa104e2368ca4880b1444223402993ae1a7c35d802887c70eb41d988a8873705d40b98549040900961d0839b0a7a0f2a00bcb0b004a005c36643a78aaa123a1a7c5810ab50b962bf855a82af024c0ab42458b221134316421f9332087c4d4422382c60f9c0458be484430b945c8421f862226ca10ec16317c105ee04488c282af1224163406b936a2672028c06b00a10036006862f0511005e0f78016818310a45a24095888205ea014ca0506262c02012c21f043a09e200fc49b02ad005e2e486ef079a025437d80c10d8e0824014801f004a087400b8221069e1b8c11180a90dba10141d3815d0c1e091416386e9010a1a4c37384130d8109161d382450cce0f8a1d3c6fb003e005c0148025012a0d3c11186dd074e1bac2e485730ddd0f8e2e486ef0d820d6c080801f002e00a40128095069e088c36e84050df60e9c37583e30aca1b9a122c01f002e00a40128095069e088c36e840501821b1c37180a90b921bbc1e68209048a16d2202c6fb074e046c37543a7877e10121a7c21f04421dc2111c5c90dde0f3437d80c10d8e082437180a9074e1bac20284a3074604640ae822307c2199c2da86930dd2091608086c084471bec25181490dce1724377821f04460d341a78244874f172437186ef01821b1c1d3828116d218dc31a865f0cce0e4c2b186388b93025437d8029002e087c1108223176a166c2e486df0dd6179436d8c1b06f61b9c3b886c101e61ba437286e28bcb1bec2e486eb012a2ed436f821f0442098c3b886e30dce0a042f24095818206f437d8029003e009410e80170442025436e8485058e005c0128092812b025435f44a38442088c5a04095812a128c37746bb869a21f2251c6bb02c6030436382210446022c5e085c10c6a1b545b48b0c812b0a6437d84a3012a1b8a367c163017d1afe25186e28497058c5fe824a8d37126c35f4693843e088c48386cf01fe1b02251c21f0442128a307c471090a1bcc24c86be8bcb1b7c10e8221177a1b6a2e4c3bd080903060d980c08a8b058c35f44138bca2fa2060c1b10181101611082230d350d1624c833285c3067c60c40c1836a0302122c3450dd1025636f86bb004a005c1108545012a1bac0448c588183030436f82450db6101411386e6848b091406086df05c21b8c37984990d76104c5f585c90d262f6a2e4c0a70b92022405f44138b221bdc1c08d16880b1b7c37984050826087424584771569091606086df0d760b8437186f3043a1bbc2ca824508ee183a122c6bb02c6126436d82450dee0dbe1b78820848b1aec36d82450dd2165424c821d0a2630a4360834d00ba2ec45fb829f1275030635d80c1043a087c13c86db00ba1b02060c6f301821654377894b0df50e661c0877e81831bec35d86f305c21b8c24c80a7043a08841cc86ef17d60f0406085c90d262b8c25c439987321bac0538bd092970f044a54beb82be1b024a5c21d044624ec4a5894f06161b9a5e8c163018212443368b6d0ae70e9437343998442088c29e839907460efc1de86df0dde02242b942e1895e0b82586cb3b0dd50b8610f822101720b82585c21f043a2352251c4a305b12b8e23882c2951f06d40c344dd89ba0bea527c37f151d0d8e1b7836310b928362a9854f0b1d280e501837506de1d42501c7df06e61d12447caaf15e60ca44f8449d82c2127222fc45f08c2163a24ec0a9093a0b4a28ec2530a3a223a3c2cc2f0ea5191e32389ca8a0310042804107820e1e12253c4d5060110e621c84a7145e107c51649e589e213dc20d40b1842202c403f8154863327a418c89e4937b26f4501831d141926f618f8329161926d65d689b5062226f23c3c187030611b410047858a26)) (q (ReplayFast.packedGroup 6 0xe8206fc0df1445232e4d28108911321f42b246b991121ae419388ca8a3b0b8c28e48038866117c2a5848886b7203c3a9835b10051d7655484110eb9275e07180df13ae073217ec39505f90a8e4cc82a3155518365598a8d15bd019603286010c190f5e01383d6953711b42348770952f155428048d7841e235a4d6c9ad025227ca546c29f135d29b6532898d053e29c2510c5910e81062e0fb818b03a5287e2368a21031114d62bf85750a6926ae4f8812913550b1e16382cc8c1b165c50f452f89361832279c52f09e5278e201848885bf183c16f49a58866154422f848a80a3085c028451d82b21472366c3b50d99115e05584569157011445548ad8b2222b231dc59d0c751afe2cd86be8b5f009c2d740c380ae030a4a3c395055e100414a802108060c02314c48108f6009c20d400d843200322a1c1590c51147608089a48953164c254451b8a3a251a207c49f088d0c5e18b85428633103c28d8318881f2b04561832713c50b1e20782c68a870c742a14a638da22aba51acadd135a0a7c55848cb861e232c55f4a2789c232cc3584a2381c605521b1c36310860d9441d4a2183f2076a45ac48d068d222653688b515761ae22f2c3b5076622221a0c4810b3217942b28340910322041c24a1f8c5a241c2a58384942313540ed42058b32081424285810ab916960ac85a4941f011415e8c74941b011447b4a07856231fa502c26b12451e9e12982550f4d260e4c18193143d265e0cc818d132d014e660818d00a513ce29584f29407080c08e846b03fd280621984fe91e3152466d488b841e0414015815501c6079a2bdc4330af5113e22783e489e7117c279488594a2054c5b188f08d97001c07943ad8d96222c1d688848d970ed43654019944e300400c82608af715ec27f49e9870e09f228cc519088d279620d887d8a3221f24f0cb4712f9275e10681549347066c4eb4887910e24a24cec99d142d001621f8005138524d60cd89a2910f063449a45618336158234ec5770d3908de11b888693af065451049b19362066452149c9833625f24e0c3ff081613fa4dcc18d153d26ce0c68a9a934f024401549a3832a283a114c429064608a24cec18d14c5261e51e8113138d24be497819112452616236838492eb1cac3a383730fd91bd607786f502a925b60c38401047125a62bd84db03b5252e23d84810aca235a0e1c0ff1886070a28bcab71742277a20bc3730ff50be628b81e685db105c17c82ec915b164c456493381da1cfa2a1c51b140d0f56106838507aa150a483c62d0a69043608681548a0310cc280848891ef01cc04d48f181de098224ec7c90f2a12743a148dd99920bea2f6c5ed0e4d235e28b838486fb0ffc1be48d192fa1ddc4cc48cf864a0ca452c48cb864a1ae245ac6b9065229b2446c4610a87150c20d48818682146420d487d84a6111a030ccab00c121b61898329137103960728b7e904725a44ba831112d920866028c828a370c7c190831b158d145e28d851708351e9e2a0839f823e0e7a3c8c1890822074a3b8c52b0a5e0e123acc51f07091d360fa87078a5a14cc1c2448f891e14e420d4705888e1592381c45f0b1e123a380c279067609f2100c51f0b1d060e03b820103051bfe19b802507891bf62cb85588787151c5a583c28df70fe422843a788660e9a37cc62d07ad1bde2a8857a8deb0cec12d46f3809a10fc62e46f1818e03140aa46ef8e4203b438446ed8dda261c20f89848ddb109421589c08dd7052c0a780e88dd3280c39546e781be043a21ec42f0879002e597863f146a002c17846e593562bc40ce8a3c88d7136c0e7429788d60a5a0fdc1fb03111b8e2a0839e8dc313242e7435786ae1f3203fc07f0529032630580c88dbf2e2407346dd886232fa05ac0b5035d1b6e13887768daf108458e46b98d721b5c500832313c11b5e185830d13d11ae63ac8a068c7714fc2ad45a586da2eaa282c7911101134e21988bd0a0a134426985a5091103be07786b8888703bc22145a581de18ea058c0ef0161117e077845e8b1f03bc50642dd81de0b72256c0ef09591456077851480e703bc039458781de28422bdc0ef1391151e0778b3e89b703bc26d40e581de039229dc0ef0a750f5e07785a487ab03bc2a3400781de001a142c0ef05090e16077858e82ab03bc0aa437d81de1ae412e43098b420df454640ef919622d4019830911ee03bc5c5838504c614845e4430991e222d41ea81f10a421b5c2bd858711ee14d40778b870db2233c1eb811306121d2a36cc03317911b5e13988f68dab102c28146d38066318a1ecc0210311049e217812687ab0f541ec83588da323742188bb3197d1b361d4888c8d970ecc41146c98822100c24546c789c6106a362c00f18e11b0e10683d50b3614fc22146c1847608e400783ff04b91afe1de8b7c8c77130456445af88fa120c20d44fb88fe121c31644f389f613cc20d442d885a0c8c15385af0c751af65c481d28d7704cc0fa4693814a1a4a0bdc3b502f5115607f810108a91ae602b88d68d5f15d43d340b7816e00aa34fc4d519662e0a349c1631671092661182488c4701640154457811e032222ac62301290fd622b83f508a9197e0188c808887110c4994017802e279231cc0171599150600b8540823f005c08f462d802e268a307c01711a1182e00b8c1e8c03005c5b945e5802e) (q (ReplayFast.packedGroup 6 0x153c440884d836234723c9c96b135904a601b88d1025228c23a5c74b070e1f2c57786b88e97039416083870f9609e419a82f3820606b60cc861681cb06b45cf827d01ca07bc179837b0ce204240f381ad193a2ebc2748b9f164e2cdc0de42f381ca07bc4308099035a2e7c1a681090d9211c413c8c2b0f260d3c17282f305362d0c3a542f3973e0bcc13c47938d9230ac04c83c5193a0bcc59d88c502190bce64e82f28b9311940908bbe835b06b413e80e503d219c436481090b92166c1bd851f0f2610d430f848b158e083422f484783f20e123c9c6c901ca07a433885c906f6147c08481e70b3607bc0de821103b609e404c82a904c2006c4fd83850e8306ac08642a9855202e22e4c0e50b9210d42e88ce303de07a408486c9037a06bc0a58b771591172616b8c3701ca076c0f781e90d9204240de81a904f202640b4804901be074c4fd85c903ee03ba288c5530a9e26142c7417b941606f2072c0f50212039410586c902f6059c0f581b105ae01ee2328bbf00f6287409042d7813204320bdc0e508e207ac39581b102f62884288815d159a2ab43c983b105ae335c51a8932839b073c0e680e316ed14463958a210b2625d44e883730ea61d0439f42d78e52088c3d240e581ca06b621a809903271744086c99503250396364810901ca1f2c0fa81e7035a04320f3c59b077a1442086c10d02660bea086c099021906b62cd81ad0d72156c29e80e6835b0ef404c80e7021b185c043871881cb07d43e581690d92042410781ad05ca1ae40de810d0266079c0a780e4821b083c35882ff144e06a408641ad841e1f2c52a886102d202643648471035a2934099884714560394149c1a90bad06b60b481090d9207940f1820f078a154c2c78ac3035a1ac45c481d113c60084071802505ae0a4a0d6c20f035a32f44f141ad835a01ea400c4b1020609dc16e89d3006605dc21f8801081a17bc2f88b1f0cfa0ff46308450908f254401443ab85360eac3f3474b908e213220bca55082e1d2a4cac199031a26520c9c97d0326286a526c795149a1f42411c57710452b363a98a350e7d25065bb81d2911b10d413e47b7911a080a3c9c793146a1eda220c44112812b2e27482609593187c563c013008e344a562cc7b0dbe076a561c20f03ca117a4f7c3b519110c3e1878327061a27ba095c9d5131a04ac53b4a3193f2271c5d389ee945b2be45728ba7147d22261878ae5062a27ca187c9f915d60c3c57c4123824607d2258c889096228c42108a2c839708340e54a6394c628f245acc9d18f622d2202c40507ad2af61058abc9583166c5be4abf93be27d41388918915305141f8489191220ebc45449d18e561c9c1b9870892d704b4097896a939b27344e845ed8e4617b4384439b82c20e6a20bc4170e552ab65568a20957b213c4404aad8fde28d43cc44b98b2212e2510c72b0f46203c3f68a210e4d149e2c9852694b316844834915806a00fc48a4a4d946a1f4a515c1ed12a31aec1c3475b85f207d2137cd0f04de09b4139893a84df2acc1378950816f20cc1b9875a816702cc05b495595fa2adc1388954869f15e41a74a1183aa138a172c57705c9187630e8bdc84af095c28c4a0b96ba06ba4ffc27705ba270c4e949fd810612324a2c27705ba09c428b493d95da2bcc1918aae87570eac4f34105820a079a26ec53d09b92226258842f084a2b2a427c5811111209642788251289247e48f893c928b282c518493d957a0c34565484f94b227f451545bb96222b141888b02888316ec49e830d12890e961d2880c87570eac3f583a50fd90eb622083ac908f213c1a2884693cf2b9457c83111561214e1d8885293af294407d48f181be11aa436c30d1559209e0ea86df0d710eae1d883ab100d05ee0bd87e68d63039c5c486b0904b0c8c1858a4c8c9b0824326409596660252411c57f0b0a1624440407f88c601fa3fdc9d7039d1b7e36f8c3c82f71e743fe87fb02f61c822a0c44308350f660738a1106010b764128b9313fe0c444f341fb80fa07ea0fcc46d03f20f6416e43a18a820e8230bc82310da209c4cf45ad9712185c2d6812516be07144784ab9809a10fc55c4549987a152407349dd91c221a44634687832227722f9c6870be52aee0098c088e6f023439b4985867213ba102c3c1040924be043872e910f24bc443478b9872261445b42f38f160bca525c6f70a96110c314470f82b61c3a3bdca4b0626273a3b3c869170108de11b876706ce0d943bd4ab996f61142555c58705f52a2e007825e94ab1cac1b2836d0ea11cee04680870e75287606f81ce895f253451e8af106a629d205cc4af017126e650e819b1371287650e8a52921f26ec4c0898f14aa243a05cc0b9035d295621284a1087e313a277c3850886147a274c00f1515128e0a284a281b3338464e80d901ae1bc45f643f789de0fdc2744285818a0a1245ec18f1179291e03b877d83561df250ec195143928d624d833293c7037c0e8450d8a1a28f216cc60f05b10c661e4812510690c5e18b8318831f10444f14103831e040a225c425054710fc225429b946a0a6c15149af948226bc0ce8afa9397291c4e5831514a92aa61bf8062936326c44e4c19f1391266e2178b12860f0c1c4cd4a9f81be1722546c5510a96235a43ac4af10e90aa611a8b3685370aa414d4a23955e1ddc51e411f823e) (ReplayFast.packedGroup 6 0x9e413e837f120a04240c7853103da07cc4508263037a006c3ff8299041603e4130866f03be0e94558420b85320c8a00dc29905820ad459b8261003613a45bf87cb0a2e0664081413f84fa083c00c81bf0a02154454b84330416199428189391142134409f420b841e06fc219838712721aec00c820f086606fc1c3850308221404105884d0ded083e00c800683bf21a44678825170a27320dfc019004e07bc0f481f103be06fc21985510a9613d40de827d04f2084430089850739077e00c81f1031e28040dfc01903e2001a00cc027037212fc13e8279003206fc0ef837f04a608a40fa41df837e0064240847b098212fc2598263004e083c0ef81dd151a235c25884dd01ea088a0efc1bf003209f40dc81df097e14b42a387ba841f06fc0dc87ca83bf09f40dc81bf11420064240847b098212fc0138488837f0064240827904fa12fc2598263004e06fc1298341066a0ce4427862911c222bc25184f514220a8a0dfc1f1003211ec242827904fa130425f81b5037212cc1318387013206fc10781df03aa32740f38121052a20ac258860d13c200e40bb85f10cfa114421f8a6c841f11ec24283a716b2292a0efc2dd05fe076a0dfc01904fa07c40f4827904860d3426084bf0372098c2518a4b03be146c0df80eb03b5006600c81f103721f5a00cc1b90fae06d400c8c9d17da0536600810c803300640a6827d06f6120c14c81b90966098c10784ff10be21c4431876d05ba142428e420f898212fc259885f041e27742bd420f85ba13840ed414d803209e413e84c1097e06e40a689e904a625440fa85af041e136a16ec10304ee00cc151414d836a009c25f84c10032120c13e8279070e0ce412983d5177e16bc19a8263029a07640ea846b0b060364086414d804e0a644b4814d11c2128c1d08766803306e400c81f10fad088e4e982dd13da27fa00cc8fd04fa0d3413c84c1097e06d40dc84ab185600641bd833911fa280411180990786279c429886a87870f0c5df810c80332f1c00c8cfd0219146e42a885d0e621d8c080898b02be2cf2255c27d069a09e40da81b909560dec19a88fd14020f2c35c82238e62216442e87ad04462122271c82710bd12ae5e3801905ad0a8e25882a283bf217442a881f0ec6262c4ed81de894723843bb88c688d7094c19a84e30b5d072e0e5846a89130e1c55e81f4873b117c2a04323873a0cbc191832713bd07461d681d0888f25a428842a382060b7415189d287df11844c2845e87d3005c31684ac87c705245c143dd8bca21aa1d8c8110fe20ec43ff43c7923e16ea1d0c2b507420f1a05ac1af0dd602d209fc13f14550e963ff83a5102108a61078228862f1b3444842ed87ba0f8a0c5c07d0315095e255825685270c5c447428f88060bb2124c1490dfd085e10b8248845316644a5412f886618e2094c2a7045103ce3be884681cb24f45314007825e01640728129086a0afc119828f03de06f41f481bd042205a42ef89ab01e60a4c003428f81ca04a415f8435025e01641478b6503620fbc20b85d687df2efc31d8c92851f03940948435025e01640de81f5051e0fa63bf83ef0912324c251428f81ca10d415f80f500b20434232851b06b226aa128c5670a7a0a3c462412f81ca0aec094c27d00b304a401380e5090e01642cd83c10ab6159417287550a7e0d3c0f381450cca04bc13a8446825f06f413c8251035e320c4c982c4825304a402c81ef06f6039414c8263037a24140c78705192608c445681e90a3e0fa4197812f0a2d0fa60d5821106f60ad41f48b37108e09e456581da8e0b0394094805906f607bc0de8905021a0afc15c8c6910f91526160810c8a73274c081840d04ed145e4cc886912f901663828058873b2adc4348a44865f2ac44348a3e83a3265c4c1412b8292053c4fe40598256039402c82bf02d20a6413189dd070e0cd419d8073012600b455d8ce105820afc35c8a31025a28b2095c0e500b20afc13c40b1869e339a02cc1d1070e0cbc0b4812901ca098c0de81a303d202c421a827504660164095433792e226fc18a89b680b3084463d8337158a076c2328b9509c2152402c8a9e8257009c09581d510021d2a095c5170256333c29c40b1870e0d240b482c504f21c0419a80b112b20e745ba810c8d8f1b7c2328b9883a3039415d83870252009c0e881db193a09e4129833506721d0423f84870a9e1b1a3a0c3c7021a2d7c46241d181ca0e1c09481bd04220aec0f48279067207443a0858e83a306f410885a703a1200623f8487069e0b9422385650d8d1c160f781288a7306644d045179426333c51941d1821a06ac423412981ca0a64131812906f6074433283bb05760f0407a818f05f61ffc08188690a2d074609480e5004e074421a82bb04ea22843eb847f069e0b942cd870511ad074609480e5004e22843eb83c10eaa11fc243834f0b36079c0a188d70a7e14e42b28c1d03a2008455d8800915b31a415c8905180621f659b8b26825303d4094480192b2094413c40b9817206f2094c0e502520aec15f87928e97324c086412981ca009c3a581291002121c1a7859d0ab6159443e8386900304a43a583870e5606c439688ad08e2056c40a879304f2021419a8bc30d721e72094c74b04160394013838711a21cac1c380e5058211c41318279066a1cb409480871001234623f84870aa6))))) (q (q (q (ReplayFast.packedGroup 6 0x20ea025c17507160e1c13c870101c500b601281db03de07c40f481bb017600b4550804b18da1b244fd81d30366300c5f98045096209bc13e84b500eb29d451e840d1299012e0f78025005a2a840ed81f103d2157c63689fb009609f45078045013601dc10189b9016e20ba025c025005a157c550801d03e2031c1b480bb009609bc257404b817606fc1a9402d804a00740ed81f103d206ec025810b020606cc6018d0118da1b2433886bd13f6074c6238b7717e602bc03a802d008a09e42888261066a055c4138a2c820707bc085886103b60094025834d003a07a40dd8c3b1a0231b4364867113f6074c0d98c0304062e2403f80af04ba235441b8841020620fa085c1db004a012c00e81ef03e207a405d8ac10d7e166c62080e712d212c4288827901df235429c883a80970d3400e81ef03e207a40dd855f009621840858387078a11bc07787010de20494415882f106220b423b8344821707a402584ea8207007c3d540ef95a60924316404b82ca147406280de804b009414c81ef03e206ec05d804b01de0cdc42f811f0bae324c20e84350a6503be0f481f103de076c012804b01de217c08182c1057e0a4a081c85f023e21ac081884504fa0acc15e8647106a066c2b382ed1611040e42f811f011e2bc4081819b1395040e0dd85a706be0cf407989b881c7095401580e30de103be5b383bb01ce03bc42f811f00520aec37240ef857a09f403cc26f1089012e0f781f10376012c03c8a5101de217c41a8103086a13641794103920a324c21040ef936201e603c804b004a076c0ba81f1018a031c0478091015b037c015838704aa123203cc4eb009706cc01281db03de07c40f481bb02ca01e41bd84570096294405689051802221413c82310193108441a40ad86ba02b43b9816508ae032413a864d08120b1a064c17504f208cc06481c51069012e0ed81e903e207bc01281b300f20314048816508ae05d406f802b00960dec17f8263017603bc13a84b110be040c1a1827681df042c13c4079837601e41ae8773015603bc6818409120a0b6a077c35d015634640b289b118020e2436f834b0aee0fc415d88d5108901e60b28175018a023c04880df005601e4077818b03be0b0415f84e283bf062c36f810b10be2514270410b857a0276187885e80f30dac0858388804b02740f481f103de01e40ef826304f609f41be83cb0376042405d80c718da011456988f70c3e052402b833f083a009418b85e50a0a145c11b41df80f207c40ef8bb706fb06ec08489b0813b01e45b381e903e207bc0ed81bb02120f2404e833790be1b9408fc76d06da21c204ecc1b0aea05d4680809d04f609f40228ad30c5a047c19f86e6813b306c2bc8b6702ca02740df81df84de077a0dfcad30d4a283c057837c80f307a40f881ef03b606cc03c81bf07160e1c1e5827506470cd418cc6b910bd06fe0f780bb07ba0f2c25540798376042403c835d0ee602ac05681bf0c9a102416dc18708cd06fe3b98165037604240ba80bb037e098c1bd827905fe217c41a81c50b5a03241e483190b060b6c02683228633067c0cd833712fe0c344c441bf86ba02ac42288d512da06ec084846680f305940628d010c7601e41bd82750dce1bc40df885f0632209a03cc63b18da34040b288450ca601e404d8817008a014a329c64d0d821bd4205818b0d7a0f24271463b9a02059431d809d813a2112326c25d06f6098231dc37b04f21b9c506463987662192299c26f0a65177e13e85bb84de0da4299c53310d229a4206893e8a6728a450a8cad1249141605d84ae861f0c3c44441df896206ec05d81090a0a177c29989bd0eee294c4948a5b03be31221a9c35f095d0a962dd82a512fa24341a9898c8c5b011463a86f0821f0204233405780ae043a2f2c95f14ae103454145df94d628bc20689428b7729c451c83531291160e4968a85142e194c53745498376146c3e94541804207144624533937a1ddc4e7451f83c60f540aa451d8b3627ec2ac451b8fa21d0c3ca81610d35145e23b886e8a03143c48286e2891b12341b544d9870e2bbc1c5433d867a111426c851e88a7305422942018d9219c410044e19052211429f859b0ab10c1e4da830689bb110c12f41338266307413042d585aa289226dc3ad095513462cd855908da14fc58c44ab95ea253c5688653147d128e3eb8b510f750e9e1b583a68647128c1918b13064e2822191c32309560c9c48e8343139d12ae52f89650ca62b6a251c95f14ae2b5c3298b0e89132b544a98a430ca62bea235c437160d055e0ab89a70759108601387b687af279c42441f787fe1b5203ec07d01be07dc3c843d580fa07dc48489e2878710dc49c43ab90460d2a1d3ccf311150e865988000873b20a45c1884486ff172464943578afe15d4401432f8646296c2138a5c86471094210841f14bd04fe4f7813f19110b761ab87c48547042436485d11281088e21a85d0841f05dc06e899a8417290457d81911531077e529852514bd06fe0aa80df031504fe1d7880681f30564387401b82be193200cc13f04fa14b42998019003630b4298837f03da06fc0f988a104f2148413180f9069e156c29f853d09ba246c0ef8299090e0f5c21d87cb0882209436c891f065d077e3388b270c3a1b141d540f983e606f4616858f035621d42a486c50219006e00c81bf027e) (ReplayFast.packedGroup 6 0x95217ac8b90332231a14fc29f05e90bf602682ff0a4a0bf217fc2730cbd0bf659886d685db0cd41764235872a08d2176c2fd00422b9a16ec38d06010b6e1388780858f2dd40408b5f10410a9611a8b5f16e90a8e026803504e21bcc23b8b60853f066c0ca8a18852726cc521428f93ee1a1c4e34237846e271c0188922850b240c0cf892884cb04645bb42618836159422f855c84ab251c30f801100261d72128c42b0c7e1a5c632424d8bde17d42d58677049a0fe43484107820e2ca40e741f9882207e20c0c42304c905762ba8180805b00b43ea40f982ba03e2108c4651729051e0dd825481e3051c078406584220192106c20d140507e620c828e830f166452541818b0207e206cc14701b1025604a8c8c82e7029c08d82810056176c31a865d05a215b41c940e982b2056c385408f811e0f0403c8c3701d205cc0c3870682e701e4047848708ca05cc0c08823071107265208a051465061e0d584651806061a0c0c255078219942cd808f01d206f461b81ab070903a61e08260811f166c03c8c3704aa0e04047857f10060162047c3c10b3601e41c08487011e156c2728b7508ca061459b86650b360d340b98471106620c441684990f7612e427a868d08361a8425685071641023e04782b104aa0062047c3c10cca09540de80790782095404782c504ea08cc3aa8145028605cc0c08623078201e41288755028605042cd837b0702121c61b828501ea072407481ab1555072612a81c90a060162047cc0300ee34146348b37011e09e2130c53f13262dd413088c480f31dfc03c4285804215045c188c480f32d94649888d086a01e213bc99310ed095661b8255003d061e0c3808104c300444984257986e1bdc26b81ab0b9109560d984331926095449c837e84ab13e40b984330b2e11942a583e906fe061c01081ed0ee909262cd837b0eb108f621a8a06846f00cc01e8918846308c45208423144908c6212843115650806133890b18e618420f2c19919a102ae01380aa83bf243449d829f129106fe241840f0b5d05463f0871b0fb62f7c3ef4147918e051c47088d9008631ec67e829911d21b420a3c57d028e05441f8818b857a33f20a8c18b037e05442c4804307160e1c13a8c7b069506fe0a3857d0bf623b40c5858900862c1445a8358831707c407a4175988200620abc19b0332264209fc463027d054e2968388829b11842474149886e327a09fc4350562122a078c28501e1047e44084dc816702cc25e410f971a0d1a085c23904760ffc54541038b0a16341a789a50ef10246298893880d7024403540ef894a339a071c2810b8218d45bc40bd8746256a031c0630286228a05bc153003d02b62e380bc80af0cec02b40ab84ae0d0204dc593073502465d68307133d01d6274864c8057056c0448130803f007c0d98075005632740a6402b803e03d4015807581b2007a016c46d030d00ae0d98a51003e07542338c9d0f0d00a649b8aa504e22a8a012c56f10e5007e0128029003e2ed4015834d082e009c3fc853509f61bf2015c02b036e00a400f81b3004a2ed443081bb1392293200fc02b005206cc0db8025003e0d34016827d069a2a840dd807507460f1420b853d0ff21bf428984710a360d6a03ac1bb0abe10d40c9402d836e0d34550802d069a1ba43fc851305b900b60db87d0803f00ac01481b3036e0094048802d003e11c403a401f90c2007c04d87ec803f06ec00f87c6805b06ec5508ac106ba1dcc45080ab005a18cc600858f03ca128a048c02b036606dc01280ad136211c404840ad805200ac0d981b7004a06ec5508ac10ee600b42a786330b1e1c1c5e781f48137218413181bb0176293408782a4812315243e883b50f8d023e361864c80eb21840dd8a4c80e729ec4a9840d148500ae0128029005606dc0f6859703660314063807519ea01cc47884a280e7104c0394075818e03142cb81bb18da01d43fd81cb0d921d9203ac7bb0a7e2d44039cc030df900ae0138029004a06dc0d980c5018e07d4047851f01be078c0f286f100e601d404d809100560e9c05680b7070e09541c540ad857e0af42af409b811e07d428f81e300e601d404d8045015a02de137827d0f8902b60dd872b0ede0e1c3dd8125027e014c3e887c504f2093c121849c803f1f4c00f879480eb2b045078a270962014c03a408f83ea128c0c18413180605243c1855880eb02ec29c87ca809701dc40b4029804a06dc3eb4025804a076c0f881e90052346452881b31362012c550807504fa02dc15882bb0a1e0b94073834706b2143203acaa1017601d414c808f096216ea047caa1124e0da40088c010bad01d65508a51037602ec04784b104de0da403a404b83b6009401489b11a3200740f881e900962ed405680e304f21e4c2a9844681c7121c13a82bb0a6e146436382e5069502b65da84ea8097076c0128029136200740f781f103d206ec364804b015a02dc13c8511070e13644eb83ad08de187414d83d6816f06ec5288435189a0a8a056c1e903e207bc0ed8025003a00a44d8804b09d5023e21a823d00260a8a025c1bb0d9202ec56086bf04021444073837b186212c4077402d86ba13442334029804a076c0f781f1017600b414c8bb5011e024401482bf0962177c0ed817503e213ac06280c7015900a6048808f176a157c1df82bd01ce012c13e826f0052)) (q (ReplayFast.packedGroup 6 0xd4020890284a304340a389b0849b040466641e381da1d12056c0ad07cd0786489819b1205073e21585f30879073601981e0831b00f45d340f381ce1a7a06fc1b703ae073407981f503c6073c06380c504a2037c48089390d62107421980bb053e014c443824d031a3154026899c831b06343bd424d926a0a8c4d1418d851e06341898a9c839f075c07984d7194226c2079c1d709ae14ac2cb81ed01e507360eb84d70786165c295824d01e7073c0e6802101e5094606380c507aa0d7a126c1ed0785091e19c83c6846b171c4ae418b833228f20c0c7970fbe1c6c10e87e08037009c24f401583460054300400b8016006a0b2c00b0d1504f600585e2826b002c2f440e1801616d2065c00b0bcd02ce005867480bf001c1c5400b80be239400580cb11c60eac059804501a309d45dd400b9166002c05988ef119223d429882710862230406888eb09aa21a43bb8299064a23cc1768c5111ce038447d40d18626034434440cb91de002e47a800b0196044c45940cb8016032c18f803f07a20f341368c4b0315032e471800b075602cc1e883cd048210dc02288f30636059413188b302260de432b861f18822c54597829911f6190c473400b9182032c1d5804301660f3c1e88c7b11c609046438b9d056622cc47988e711f623ac14c8303001623d42f7840c8197032c4608c7d075503860608627058d032e46088f5116609b4211803501c208b4309863f0db60eac05983cf07a2233417881d901962402070c30511d5017e45988f501c2238c12385ab0cf6184c31285bf009e099c01a8571026a04f42b48b1700be10540c040e181c205960598437193e0eaa070c263075601140598437116603846208b23162a188447d829902ca239a117c4330aa211fc1ad841a831709b4211822c82cb18ac32140e187a60f4451b40b3860223fc45d824d01660384475816511c60ca417c416591fe0c0445d824d0166011415e823b119223d40b28431118105961e9832111de09d445988e50b9a1282070c311062a238c0c588c0816723fc05988eb05de18fc34b84c90d1e2322059c24d060222ec11788e3057a01141e983cf07a20f3412a861f0476101c0708895113e226c17b80b281c308bc471824d060222ec15e804511ea08ec47f83d307a20384449837b0612225c47740e1965a0af4022823b12f609845bf82b1072e03840b28340845f093447f82c911f6109c18088bb079e2324020825111d608d41178613165e0b1c47382b7072908d612888eb05320a7447382350322237a128c25105dd093616488fb11e6103c12688e3054e0ee4331861905e90936479840f059223ec47f830111760f4c1e8804508622304220823b119223d41bb88ef04ea22cc47284a1009e0932220c299056619844734377916614941e883cd04e60ddc32d86590cfe1a6427344318602036445d440f91fe0c0445d832701b223021cac3951105103625088c885930b241d5c8bb0603066446442f998fa230217ac6dd11910b2646482c9031a237a16fc1bb05720262164cc03028e0214238857107a60f3c09a813d0ad20b7c18082b9166e0b2439e895711310b7e0da8c028593264c0a384c30acd091e1e983d1009e099c12342c7853a190a041ca5101050ac66378b7e852f33e440a42618c960bea102c8d500d220620d7cabf0fc5045e02e815f0cd619b42ea8491022e04ec18e4197835e08140cb81bc840b07bc3ce41af83721eb20cbc1b703661eb207dc15712ed004e102877f035e14c4163814917760e24008801305f213d40d7840d004e0f042cd83f10282050c0a280fb05be065c23f82b10756140425341978782166c0cb82f50ab903ee19c833504c203ec1ad8b4f052e0d5c16442f9835e0b1c2988389081a024466a86ba858f06bc20680910a62009c66a875502860b1c40582f911410b1e13a81af081a02441e08bb50862023c163840e88632ed420681af09ea1d540a28cd50833009c0de86011935103e11985fd0591072e46b81ca841f0f9410742df91520b7a0d7cbb5078233542cd855f040a0d3c0de83f1028a023c0d7440d99aa121c1e084370b36155c29f88b108022ed41f886af028a103445b8c9a881b0b245ba8466880b1284019865085eb0a5c164424985ea0922130c2f504c10fbe17a86ca81570bd4055411f85ea047a1f4c2f50a3d01f617a807c87ab0bd41ea43dd85ea0fba1edc2f50af503ce17a80f287af0bd4288407b85ea01ea1e5c2f508090f2617a8aaa830f0bd40c3415d85ea05721e3c2f509dd037e17a80de86af0bd41ab43c585ea2a6a1dac2f511950eb617a8880874f0bd4279439b85ea25a21c9c2f50de90e1617a874c86ff0bd43b8437d85ea1c1a1b7c2f50df10dae17a870286bf0bd4378435d85ea134a1adc2f508850d4e17a851486870bd42c3434185ea0f6a19fc2f50a750cee17a838482ab0bd40aa4337878e2554220827110da279a18ec15f177101660db8058804b0dbc226802480b307bc0f587b103de1d1c0f981ef0e5607bc3f7850b01fe07bc38e824500b21f62187c1b10f3101660f7871d0b2207cc04c87e701ea0c3c043836d0a8616944b784e50ba606c402c8b5b12ce1e644b9819116dd0c5e27a84fd08350c3e07687e6860f0c7418f89f88603051c04c42ff85662a2200fc2f5003d0b7616e8286855f2f5c13c4255855e) (ReplayFast.packedGroup 6 0x23e13787c503e207541b4888f144501ee02c81f3071607cc02c8369011e024421a807b025e04246498082811f06c40f781f3002e0164047407b842606c40488c3b03de07ac45e85d704ae01ea048c1ef03e6005c02c81b10265023e374818080d702040864017828e007c03581d7002e0d5c0ff81f1036e016443080c280d7007c45e81b7028e037c1ab81ff0f75016602c806b176a023c00f406b80b202c4009801907823354035843305921d542988141028a02441c48b8304ee048c27a86ba824710cc20c40b180d6023e21988bd031e07c427f406b80b201ac21a80130576199446d8c93031e10640a58203106901ae00c806b03de04bc3f1805900d62f9c0358b65003204bc13080b103e60e2404788d5066a185c0438710816301ac0f780f5003201ac386812f011f07bc0f581f3035e053c3c286ef0f660914395406b80b201ac24383c10eaa051404780b1193501ae035890500321f5c02c812305820eec42288d504de01d40e8885e8247211446a826f00ea0c8c12c406b8fae07c400c806b071201e446a833500b206f459b82b5066e217a064c3eb02a901e600c884480d7016403c80b880b3032421984010212079c0a68435003204bc201812300d6026400c81bd04de0aa45ee87c503a20162035c099003232745c6829500b209bc39b806a82470324219810903ce053404c8435003204bc20183ff024606f41548bdd00b207445c6807511aa1cdc10f41d183b6039c17940598132016439d860d03be278436d89988247079c07a81d105f6039c184812283a3026404686170f95059e35c861d053601620a6c0c90866007a064c0c9029a04242cd855516f9053600f80c98212174433886c9019200640a6812f017210640a58d0308422354414414d8b3615540b340c9804e19c40a68ce30d9204245d280c90702001c13a81e303d20aba0b3c66507e2051420c412f836e07ac0f781d1025e059c0dc81b10d9201ec16b412f83e604bc0e881ef03d606dc0dc821303621b2403d86e900a606020e8c12f03de07cc0db848519aa06c41c5813386d209bc0c0412f8b3a2e9415d81ef069e11fc61d8435004e04340d8818a820b084c0b44103886a2e6a03fcb8900fe07f2061c831105e20a40128832815f1eec29f87d681070a74029405981060164424408383722122010c0ed0105006600b8018803b11b40fd4017803e09240138555158206ec05d8017003a19c4364802104ea03bc528812f09b5008612481bb003a155408181b70866122c00b8531028e037c2a581ff0aa209e40f081e90f75007600b85310492009c2aa8ac101be152c2a8843308fe00741c381b70d75005e124802701be152c2a88433028e06ec13d827d06b604fc057847f057e08cc00b83170ae606dc010810503e902be13e81bb027e09ec12485551582040c05781b703760ed406185550206152c1bf84330916051c06f813303d2310419e8ad903a104ce0fc81f5165204cc68085630bad007600e83ad070d092621981bb004e0924482818f074e13fa124c1bb117908f663482c4826f096412d840b14cd0236046813684770a6404c829a844308842b5820c847331e40ed412982520fec216422b857a03ba0c6c30d031908361aa824c806b00d416d41cd808207320fcc43719bd01f60a5807c83c70e0412441e188220f720b9c3af02e501f60a0807c826f021c38e413181ea27ca041c66b0cd217542ee8115026e04c2011c76100b206e43b0402180460084008860b0105072e03b8d04833307840cc8284837f14fc46b820c83172efc60085c90a7e00840e5417b8ac20a4a05bc42f08562bfa01dc437012100e664280b6805f00ec01c8921005e25e20a7c1e310f504ae1388035085217fc58f861b0cf608ac23b8c96822f0dc408b8cae821f121430f40f7851a0b6206dc3270ffd035e13982fc816f035c05b823b01b603dc00c843519ce236c136827b06fa0e1a07bcc9d036a300414f40db816e006411d80d70472011c21a802701b611f425f84c1104603dc1a981be81ef050c0a783ee81b7006406d8047086a08f40138c9302562aa400340d7816e006411d8239008e10d411e802704ea036c06b87a704a603dc52785131926063c095810e81ef006406d8047086a009c07b847d000d03de411841b193a07e206dc1d906b9035e11d817b08fa02dc00c84c1096609d40648239008e10d401382630372035c0f883590316243a06bc35d01b603dc48380d70eb505ee05b8019086a324c4828ce704c205ea11dc0b7173e006211cc175016f03640dd80b703b222f2114c041122900f601f803d18b50676613843c821703b43ab40ef81320114591801e80d32474096895e801f09d45d280ef001e2ba413a806881df09d419a810a801f09d45db806904720ffc11d800f04be0cd44d4819d14750326446802704f609f45b280ef1492168c25f82bb190a0dac22280c908f618a4114836f073607d2064c27b16ca223413e80ef14920aec1f984bf0b460dac322844502820322077cb65056206f416380ef0026162a163c2b116ca06f416382b105920424649829e8593166c2aa83ec858f0ac401380070b422964184853506b6119450542b1954209f45b382bb0f810a9e1e4834313c90a7e00c829d857e0432136c0190576256c133c911000d09860f780f484ab011417f403b8076))) (q (q (ReplayFast.packedGroup 6 0xf84010876880db10442048c7903c62a82023c01f000e06cc4058028808302ec039403f994a016201ec067012500d603e81da800b0014018c00715f6066c5204005836a001200ec1d901e10016002800702f5003e0138c69073d001602c8007148e2a5434e8ca5067e31e402c8ca5000e06ec03b8b8f001e10040408005006208dc06e85f70c3600d400e8043157e25541388b53166900d614c803500862afc59a8954806b098c64f400f80b2001c03b869d194a291c54a833f0802116404081bb171e00140188007009206ec259823701ba112c2f785f70be229c44ea892b0c7e186c33e80c108a2010c1fc801d057a0a6453b81cf0b9e29f461f8a72800b016400280d9138d0016491803d0456010c01f8215001e021400380490966284c0b6804d0de600146518c97157200d407f81a300161a0416a8081019a16c40368a1a807b003c51f804100860c9401f8007009208b430a867d096600f2020ca3f0082001c21b804709aa006c2cf4047947e00c40dd825514720a8422d800f000e01242598a3b08f21a0c342863f0cfa1bec2e74041801e00c40038049037612cc023804304aa010451c4047948a00fc094404188b60a8423c86850cfa00f664b8a12801f00c400380490d5e06ec25982630392248c660827104e609540238a3d1472271c00788ab0292116c14c8a3f148a11e4341863f0dc228ec19a8c9f08062372018c00714860164003803d0082098c02389f700ea254c0188a7a8083001c020895280eb001c5788953000e09cc020c0330966010201ec007007901062258a7a807b00f41388952807b001c53d804100fd00c60038031096610fc0418263196209c4021822b02922bdc57f818d00ea2ba4290803d066a1acc1c14083806201fe259844a80931094024407b82560ff203cc08917c501d6212844e80d720fc40d884301361d7a032c0af0df9017e003805e808f010c023892700bf03644d84059800e26c202ac7dd1219012620f8a428087001c512819b156900f613a804280730e34141402f84d61012014c17b194a26c200ec045012d006624c8b571745005e01e89c48023126c2c884ba80131ff40f7885a800f001c0088019097e13040dc81bb004e12cc004848508f6120404c802f003a1cdc01481f1105214fc2a383ad02a60d4400b4029800e004400c801d03721f1200ec0070012120423d81b5097e13040dc8027003a062c0df87ba803b00740048007097e004446a818704de06ec2428099003213040f881e9073613ac0ed838907ae079c07380ab02cd00760048007097e004446a818704de120423d8485003206d426081b90376009c07a8c9d09d20754275811f0242079c2a7882b175e08ea004c007002206ec0dc80e9007203ac024805511aa3304137834d01b223643eb876d005e12c44aa81f103aa05dc43880290bde00742658b1f0c1205c40e0800901aa034c10381c3027a027c58d8075087605e4052873480ab001c0dc801100f1012600380110032012400381b5010200e426081b903761f5c41a81f103aa21c403f81fd003a0ad45b840398072015400381b500d5015616f8006807300e40038011003213040dc81bb108a1f5c46a826f03e221c400e83f1028a2c6c02a833500be0c6202ac0110032001c25f81bb00aa096c11e8bc68073001c0dd84c30022006425f84c1037221143eb88d5198209bc0f883db0712217c19a81ac80230194232843500b2001c01384bf098200443228103036a061445382a700be00e40dc809c80cb001c0dd8a610219017e00384bf09820d740f883da8023001c0dd8a6108f6017c0088a8f0219017e21a810f000d01660038ba508fa10d411f8011151e020c0038ba5090a01260dc8844803b1db44358813022e1cd200bc9bb1302112c4c74007803a005c0ba801d003210d40c9801d00320aec15f879301ea007400b81f104ce07c400e8017000e016400b801d03de07c400c843506ae154427a8a6100920d641c3850c8093009c0de810d002a11941d6401d80920074618846b18761e4a024c049003a09bc29880590715012603d8017009202643e2801d03e2016400b807b037a08c40d18357004e02e4488829909ea08bc1b48acf129a29d41008aae8093005c03d81bd003a017c0f881d903ae01243c984330aaa30fc6498ce70169017e03d87c480870cd409b401d80f6005c021813f00b206f459b8c3b086a043411181ab0422324c15d82e500ca143402f837d079605a400e839280bf005c02c805e80cb010c21a807b002e324c2328059037a023c013834d00ca1ba2047c05903e20da40218c3b01721432021c043011e01640f8838b06d21432021c08f002e01ec04880b103aa010c452839c816301ec00b8091037a068c25882370172030c0bb85ef01ae2c7c05840d78eee0c1c44740c3947a248c4e38a451482035c50940b980b213aa058cab314ca0ff449d409180b213ac137408f80b2005c04784b108e202c404280f1046e054466081770bde1824029801701e22afc4aa826f00b211945ca8bd90052024408283e8816301ec058408f802e016404781ed00be023c03d81e904de1f12047c01700f606f405c8b3700b2023c152829905720ad4061826f01ca1f140f88368818713ac058c7c503ca3302047c01700f602e402c808f0123057400b807b037a06ac02c84eb0709) (ReplayFast.packedGroup 6 0x21c03e4095908a07bc3f140098346016a002c0050011023600280cc8113001414b4079800a0312037c0050181018e00287a480970014025402d800a1d4a015c0051029006e03781348033006403c87d100561cac05e801a805701e401587d0803700b404180050fa6006c12188bf0c7a172c31b85dd11a61ab200dc06300361f2c395836d0e85018e03c87d100360d343e5874306aa018c3e6407980361f2c1b38742803700b404180050fa61f2c00d87d10766029c04380788037006c395802b8fae00143e980190f9600b4003808300561dfc00983c1013a010c161874306f60c2c13f83310f9900ae3e58083005a0b3c00287c7005602241db83bd11a603d404c8970803700641c088d301ea27c200cc7d70f8a1f2c01680050fa60054395844d003222743e84019810602343e280150e5600b400287d30b221134042801b000e029c00983c1059609fc00c408d812a023400d87d7013b0f044698130812b02543e287cb000a1f4c19287d7002a1cac22680f513e90256046801b0fae004c021408d8f96020c00287d3005a029c3e885950766092a00dc7c50f96006c3e340798b2a092a016c02d00cb00543eb405b800a0272016c7c9005a1cac02d87430fa2322c33586a1000a1f2c25487cd0692027202dc7c90e5600b43a1806504c600143e98591010625ec3e68079048630143ca81f503ba0254509892b0c0e29e402d85b70f1e189203cc7430202020c0af872b131619542ec88d3022901961b983610fa225ec3e6402d8e5600143e980830f8a1d0c226859106ea00b434a86a70a522072016c5cb0bb20c7409d89628057020c3e787d30f8e037c3e440238132016200dc22701ad005600a800703e607c4032401583e6005400385970aba14fc27c87ba802b02ec27884f701ca006c00a80af09260e8c27c8521005601d43a9873f0e92056c05280230ea21654622869311860ccc169841f0d51008e03a83c1077a008c3a78079169a2da2015c0bb09f203d427884f701ca006c00a80af092616142aa83a301c6139407681590056012c0358073041202a4046807d07c216543358667065a0b4c32786490c6a1974112824306560b44171827f1a1601041df802d0d56088407e834b00fd023603583c1077a010414880e9005900ae0ac80e301da02ec27884f701ca005405783a309f203ac1e083bd01e2029404687f30fca046c04485e10055023627c84f709e2039405780150782038c07683bd01e2006c07980a5041205642c2854d0746139407b87eb01f2023405f40f98236056407685c50b82193c32486350cba038419588bf044203f4171824306961fa207bc17300f217042e18b5b0bba2dbc015817d0232080c3de40f38fea1fbc0b9880881d7056407180ed017613c427b80e500360e8c27c80eb101e0f84334866d0bba124435640eb89f2038c0f980ed07461f442ca8087019502ee07184f901d602ec1b381f30fa102ee27b84f101ca13e400d80eb002a0e8c03a87530ea21cfc05d8b6d0b2a2f2a075c4f109ee039400d80af09f20f041de80eb00ea1d4c3a4802301be1d3a075c1f301d503c63d0879b02e61e62075c0e306aa0ef41e0834d09ee13c407280af09f2234c3e780eb0f9205cc04140eb81ca161427884f91056212c0798347020e0f8a074c28113d503962a6837e81c707cc27c87ca81bf038c03cc15b00f1009e200802681bb091c19d40278822009a06bc059176e010a06ac2350d9d032e35181390495020603e8b97010100f610480a50195005e11481cd002d0006000803c801f000400740d380022e3a066c0010301009e01380f6818f00040e5408d80020232062c0010831030e0008d048183000464d40bb800203e205cc0010bd902d60008aba8167000449740b1800231a2057c0270c1d02ae0138564813f00042fe40998002026204ec0010379026e00086b6812f000435a409380021c82048c0010e2d023e000872c8107000438c408180021c5203fc0010e4501f6000872680eb0004384407380021c4a036c0010e5d01ae000871e80970004394404980021ce2020c0010e3900fe0008732805b00043924021916e11a43c5401f800a1f840f788408003007c00e80011246008429080070176007c52085311426012451e804d087e09cc22940218002001c01080bb1246290c00f8a41036e284c23b801d008200fc0ee81f5005a211441b8bb500d5010600089230042098c226827310a221c451e8bb517fd00b605d80070002290c5098923148201241518043036e06cc00f825102f600a41208a4700ee104c016806d147e18e442b401d80b2007411b4033899a133c059400183360164003800101b227da000c00712a600cc57d842502ee17dc2de80bb00822bc4089827300010106003895315f6109405d848900b2012c02182710081012e02280d1003d011e00389530336248a01fc5b9138500860db81b30042001c0f881ed003e30d4023803f1371011e00f81b30042011c01fc3c5007d011e00380210a4202ec233820b110e0364139828f07ea044c1d04021836e06ec0d98007003e016406380c5003a011c0eb802902f6060c2048c330096049408e8073004201d43aa8aa107b234043268205108101d60dd886e80e70164003804702f606cc209802908d2007c0f4806d004306ec02c886110ce0214004878d0766)) (q (ReplayFast.packedGroup 6 0x17dc2de819b0bde2c7c0f7800104e60024089812d0da62a0a004c00913b1000600380590002000c250819b0bde2c7c0f78a81001300241fe400b8006002c00c81ef00b607540eb8c41016e068c0188237008e066c0064019800e07540eb81ef006e016c10781a30bde2c7c4d7819907fa055a005c00b002209f4002401384fa004a00bc269033203ec37286ed135e149400a400b8016016a009c00500b500460038059000210e4005805b0346017c02180470062005c006819b0041003653d8a43164a0ff2002c00d002214340088007135e0014008827300a90046006800504de0014063801a801b00140068053001a001c0008466800b06c400c8013002214840038845000a12d45784019812a0014011883f00322cdc337883d0752016415b87b88033001441f80110a420d8c002801f00da20e441f80a701660352009c0190025003602c801d00221484006838a804301ec509400d802214840d481b103ea0084000807701a606ac002800d143e076c01a81c5038e211446a805701920372006c005036221140088521000a270400088d5013202c412e8cc103360032010c1b100ee034c00885210312104400e81f50026001411c80b503a500760f4800280271174008c01300160044023876b00ba00fa00dc0070416221c233827104e6010c00089b88023004400cc0050129005602d81a3087e329a008c011002707cc0f88064802321e4008887f0092058c00f859516da2f2c3d781b1108500461d9887e801b0a646608abf166e010c00382b70da20c9457b400b83de000e00680070006001400c81f30cca1cac005801301ea00ac00880ed012a27dc543808907760072009c01300050046005815b000600640f9872b000a06c43d48087122e1e245e0400d800600143ff400b8006001404740038032000c01681f30e56002c0d880030096018c0528163191619b424880bf010a0162001c02500320084008800d002a1cac005802500ea322c33686790cce18d45ad801906e6058400184770082082424d881d004e01ac26f81a5034e02a40be845501c209940484011801a0054395800b004a01d4645866d0cf2199c31a8b5b0cd6193c00c8373000611dc04d8097003611cc23a859500fe02e4080898b009e06c403982090936004440e8033089219cc10b862b034a02a45e686ab00e100960068015001600942b1821d005200e439f40298016003400a80250ac62574335864f043a006c395805d003200a44c582430362003400a85630a6e0232014c1b10f3d009600d800d002a000c23b800b005e257410e866d0922009402e8019061e009c17081b10f35009e0d88007011a093c0138028804b08740b1872b0e7e00ec3a48349004a1d1201dc95d0cda1244170402f801a005420b401b801a005420b800d002a1cac00d8075003207ac040401b801a005439580030016067c056400d811e000c00d8cf88007002c006808f02c6000c017821d068a1ea43fb83b10cde0e92017c00d0eae002c1b387fe801b005420b80030746001c2af84e50016003400c81b100e614bc03a400d802a1cac0b183e7066619ac2b786a10a4d000e005800d16da058c2ca8bcb000600bc18787c6805f002c0068b6d02c616545e58545093200bc3cd803983620062017c00b001a058c2ca8b6d1796001c57b802f032e021c49980ca805f2cdc15b8058801b003400540038016000c006c08f002a1cac01783df093601cc0d88082800716540b18b6d0a8a12dc0458a7f0cce19a45e5856d0932125c24a824b0cba181431881390142028c00182ab055a09c4211803d001a0e4414480390c5d003610c803b0512003459785b30c2617ac175822c807b05ac0b781a08077086c309822d05d20b9c4b040398c0617e40bf84a10341006e0058087007220341d480191186006a01cc0390016021c2ca828b0f86159c1d180cb02161ffa01cc00b010e16543fb80a704960ecc3ff402f86ca024a010c1b100e5002e408801903e61cac04e807d03d606c43a887b50f46057c07f800b17821efc08c85c519962e0a00ec005002620340af8005100a046c2848101041a195401e801b83621ea2009c0050ead003e1fe804d00c1001601183c1000a001c2af400580460f04002800717a500162cd800f0046004c1e08015003633543aa8143000a121c5ea8c67016a31aa002c01503ee02ac002401b800e0b32007c0070046004c1e082cd0eaa051466a800f003613d427e807880373354647806e801f166c0104005800e1572000c001003a310400780050336254a002c00f000a000402280d101de0acc62080850076066c0b589f711f22b8457d8ad5154e122410c83e5009e00bc06785ef0b52057c08880510035003e0778b2b008a065404f8a1a800b2364000c00118822bfc0cd8a448003036407782bd008a3104000809f073100060228c410002027c147400181de0acc14c804518820c9c00780b7087a17bc2fa8b2f0cee019c0008ae100722bea000c327000a10f400085ef165e06440ce8473098a027c05a82dd1521019e0c68ae90322027c549400f81de0acc14c8b2b1472116c0078a3b0dc20e3c320862b050e019c061400f81de0acc15e8045188205ec2af80db00ee287c0ed800f01cd00e600288f907ee13b409385910a460fec2638aa702ca039c24c803880432f545e98020813b) (q (ReplayFast.packedGroup 2 0x9a40cf8525002a285a004c00900b600040028263034608dc4918a41001e284a004c001130e248a000c003000200440f780128003000c003800b00b20024000800d01a6221a006c19b00d1000602c80d90016000c02c80090002001c0cd8b0f025a2822004c241057a33f40ed400180b2036400380030942) (ReplayFast.packedGroup 1 0x70022000c0f78001147a000c02d8009000a036400081d9065e098c0cc89af002e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18390 : (runProg 6 (evenMask 217) (s18390,get4 s18390 0) p18390).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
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
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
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
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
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
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h14 h22 h30 h40 h76 h78 h84 h86 h88 h92 h104 h106
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u92 (R u88 (R u84 Z1001 84) 88) 92)
  have u82 := (R u92 (R u88 (R u84 Z1007 84) 88) 92)
  have u68 := (R u92 (R u88 (R u84 Z1013 84) 88) 92)
  have u116 := (R u92 (R u88 (R u84 Z1014 84) 88) 92)
  have u24 := (R u88 Z1182 88)
  have u28 := (R u92 Z1394 92)
  have u94 := (R u30 Z1500 30)
  have u29 := (R u30 (R u22 (R u14 Z1508 14) 22) 30)
  have u32 := (R u30 (R u22 (R u14 Z1514 14) 22) 30)
  have u26 := (R u30 (R u22 (R u14 Z1517 14) 22) 30)
  have u62 := (R u30 (R u22 (R u14 Z1520 14) 22) 30)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s18390 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5573 u26 26),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1496 u94 94),Z7162,(R Z1496 u94 94),(R Z1496 u94 94)⟩,(R u113 Z2526 113),Z3506⟩,⟨⟨(R u65 Z239 65),(R Z5787 u62 62),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1873,(R Z7390 u83 83),Z1873,Z1873⟩,Z2790,Z3799⟩,⟨⟨(R u15 Z519 15),(R Z6713 u68 68),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z2134 u106 106),Z7836,(R Z2134 u106 106),(R Z2134 u106 106)⟩,Z3013,Z4694⟩,⟨⟨Z1063,(R Z6912 u82 82),Z1063,Z1063⟩,Z2285,(R u127 Z3254 127),(R (R Z5038 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z5602 u32 32),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7199 u82 82) u116 116),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u49 Z2543 49),Z3645⟩,⟨⟨(R u15 Z302 15),(R Z5847 u106 106),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1932,(R Z7486 u116 116),Z1932,Z1932⟩,(R u127 Z2837 127),Z3860⟩,⟨⟨(R u79 Z658 79),(R (R Z6754 u68 68) u82 82),(R u79 Z658 79),(R u79 Z658 79)⟩,Z2152,Z3071,(R (R Z4819 u26 26) u106 106)⟩,⟨⟨(R (R u22 Z1099 22) u24 24),(R (R Z7002 u40 40) u104 104),(R (R u22 Z1099 22) u24 24),(R (R u22 Z1099 22) u24 24)⟩,Z2347,(R u127 Z3296 127),(R Z5426 u26 26)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5714 u32 32),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1763 u106 106),(R (R (R (R Z7275 u40 40) u82 82) u104 104) u116 116),(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R u49 Z2610 49),Z3701⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z6143 u40 40) u104 104),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1970,Z7759,Z1970,Z1970⟩,(R u88 Z2900 88),(R (R Z4080 u32 32) u76 76)⟩,⟨⟨(R u79 Z742 79),(R Z6844 u68 68),(R u79 Z742 79),(R u79 Z742 79)⟩,Z2235,(R u127 Z3162 127),(R (R Z4959 u76 76) u106 106)⟩,⟨⟨(R (R Z1257 u26 26) u29 29),(R Z7034 u116 116),(R (R Z1257 u26 26) u29 29),(R (R Z1257 u26 26) u29 29)⟩,Z2388,Z3392,(R (R Z5530 u26 26) u29 29)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z5741 u32 32),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1817,(R Z7302 u83 83),Z1817,Z1817⟩,(R u113 Z2731 113),Z3742⟩,⟨⟨(R u65 Z447 65),(R (R Z6542 u40 40) u104 104),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z2029,(R (R Z7801 u40 40) u104 104),Z2029,Z2029⟩,(R u113 Z2958 113),(R Z4522 u32 32)⟩,⟨⟨(R u15 Z765 15),(R Z6880 u68 68),(R u15 Z765 15),(R u15 Z765 15)⟩,Z2252,(R Z3229 u94 94),(R (R Z5003 u32 32) u76 76)⟩,⟨⟨(R Z1366 u28 28),Z7131,(R Z1366 u28 28),(R Z1366 u28 28)⟩,(R Z2476 u40 40),Z3455,(R Z5548 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z5578 u26 26),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z7170 u116 116),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u113 Z2530 113),Z3553⟩,⟨⟨(R u14 Z262 14),(R (R Z5801 u62 62) u106 106),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1897,Z7451,Z1897,Z1897⟩,(R Z2801 u86 86),Z3823⟩,⟨⟨(R u79 Z555 79),(R Z6722 u68 68),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z2140,Z7844,Z2140,Z2140⟩,(R u63 Z3024 63),(R (R Z4737 u26 26) u76 76)⟩,⟨⟨(R Z1074 u86 86),(R Z6916 u82 82),(R Z1074 u86 86),(R Z1074 u86 86)⟩,(R (R Z2292 u76 76) u106 106),(R u127 Z3259 127),(R Z5043 u76 76)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5653 u29 29) u32 32),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1733,(R Z7252 u82 82),Z1733,Z1733⟩,(R u49 Z2547 49),Z3663⟩,⟨⟨(R u15 Z320 15),(R Z5865 u62 62),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1942,(R (R Z7734 u40 40) u104 104),Z1942,Z1942⟩,(R u127 Z2847 127),Z3866⟩,⟨⟨(R u30 (R u14 Z688 14) 30),(R (R Z6762 u68 68) u82 82),(R u30 (R u14 Z688 14) 30),(R u30 (R u14 Z688 14) 30)⟩,Z2156,(R Z3096 u28 28),(R Z4823 u26 26)⟩,⟨⟨(R u88 Z1158 88),(R (R Z7016 u40 40) u104 104),(R u88 Z1158 88),(R u88 Z1158 88)⟩,(R u14 Z2352 14),Z3317,(R (R Z5430 u26 26) u62 62)⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),(R (R Z5718 u32 32) u106 106),(R (R Z87 u68 68) u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨Z1788,(R Z7279 u82 82),Z1788,Z1788⟩,Z2652,Z3710⟩,⟨⟨(R (R Z401 u68 68) u104 104),(R (R (R Z6207 u40 40) u82 82) u104 104),(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨(R Z1974 u104 104),(R Z7766 u116 116),(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u49 Z2920 49),(R Z4366 u62 62)⟩,⟨⟨(R u79 Z747 79),(R (R (R Z6856 u40 40) u68 68) u104 104),(R u79 Z747 79),(R u79 Z747 79)⟩,Z2240,(R u127 Z3166 127),(R (R Z4971 u26 26) u76 76)⟩,⟨⟨Z1280,(R Z7047 u82 82),Z1280,Z1280⟩,(R (R Z2399 u78 78) u106 106),Z3397,(R (R Z5534 u26 26) u32 32)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z5748 u32 32),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1827,(R Z7357 u83 83),Z1827,Z1827⟩,(R u113 Z2739 113),Z3759⟩,⟨⟨Z455,(R (R Z6630 u40 40) u104 104),Z455,Z455⟩,⟨Z2090,(R (R Z7821 u40 40) u104 104),Z2090,Z2090⟩,(R (R Z2988 u26 26) u62 62),(R Z4532 u32 32)⟩,⟨⟨(R (R Z810 u76 76) u78 78),Z6891,(R (R Z810 u76 76) u78 78),(R (R Z810 u76 76) u78 78)⟩,Z2256,(R u63 Z3235 63),(R (R Z5009 u32 32) u76 76)⟩,⟨⟨(R u92 (R u84 Z1422 84) 92),Z7136,(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,Z2492,Z3464,(R Z5553 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5583 u26 26) u62 62),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z7179 u82 82) u83 83),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u113 Z2534 113),Z3620⟩,⟨⟨Z286,(R Z5813 u62 62),Z286,Z286⟩,⟨Z1918,(R (R Z7461 u40 40) u104 104),Z1918,Z1918⟩,(R Z2805 u86 86),Z3830⟩,⟨⟨Z567,(R (R Z6728 u68 68) u116 116),Z567,Z567⟩,⟨Z2144,(R Z7850 u116 116),Z2144,Z2144⟩,(R u127 Z3049 127),(R (R Z4750 u62 62) u76 76)⟩,⟨⟨(R u22 Z1083 22),(R Z6930 u83 83),(R u22 Z1083 22),(R u22 Z1083 22)⟩,Z2318,(R u63 Z3269 63),(R Z5054 u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5660 u29 29) u32 32),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1750,(R Z7256 u82 82),Z1750,Z1750⟩,(R u49 Z2551 49),Z3672⟩,⟨⟨(R u79 Z340 79),(R (R Z5968 u68 68) u83 83),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1956,(R (R Z7750 u40 40) u104 104),Z1956,Z1956⟩,Z2855,Z3881⟩,⟨⟨(R u14 Z693 14),(R Z6788 u68 68),(R u14 Z693 14),(R u14 Z693 14)⟩,Z2212,(R u92 Z3113 92),(R (R Z4852 u32 32) u106 106)⟩,⟨⟨(R u88 (R u84 Z1213 84) 88),(R (R Z7020 u40 40) u104 104),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,Z2359,Z3325,(R Z5512 u26 26)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5723 u32 32),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1797,(R (R Z7284 u82 82) u116 116),Z1797,Z1797⟩,(R Z2670 u20 20),Z3721⟩,⟨⟨(R u1 Z415 1),(R Z6256 u83 83),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z2001 u40 40),(R (R Z7778 u40 40) u104 104),(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R u113 Z2940 113),(R Z4466 u62 62)⟩,⟨⟨(R u79 Z752 79),(R (R (R (R Z6866 u40 40) u68 68) u104 104) u116 116),(R u79 Z752 79),(R u79 Z752 79)⟩,Z2244,Z3214,(R (R Z4975 u26 26) u76 76)⟩,⟨⟨Z1286,(R Z7052 u82 82),Z1286,Z1286⟩,(R u63 (R u15 Z2420 15) 63),Z3420,(R (R Z5538 u26 26) u32 32)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z5752 u32 32) u62 62),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1834,(R (R (R Z7370 u40 40) u83 83) u104 104),Z1834,Z1834⟩,Z2753,Z3763⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R (R Z6636 u40 40) u104 104),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨Z2105,(R (R Z7825 u40 40) u104 104),Z2105,Z2105⟩,Z2992,(R Z4542 u32 32)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z6897,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,Z2260,(R u63 Z3244 63),(R Z5015 u76 76)⟩,⟨⟨(R u92 (R u84 Z1435 84) 92),(R (R Z7153 u40 40) u104 104),(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,(R Z2504 u104 104),Z3489,(R (R Z5558 u26 26) u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5587 u29 29) u32 32),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z7192 u82 82),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2538 113),Z3637⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z5829,(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨Z1924,(R (R (R Z7471 u40 40) u104 104) u116 116),Z1924,Z1924⟩,(R u63 Z2814 63),Z3843⟩,⟨⟨Z618,(R (R (R Z6741 u40 40) u68 68) u104 104),Z618,Z618⟩,Z2148,(R u127 Z3061 127),(R (R Z4815 u26 26) u32 32)⟩,⟨⟨(R u30 (R u22 Z1093 22) 30),(R (R Z6994 u40 40) u104 104),(R u30 (R u22 Z1093 22) 30),(R u30 (R u22 Z1093 22) 30)⟩,Z2342,(R u127 Z3292 127),(R Z5422 u26 26)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5709 u32 32),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1759 u106 106),(R (R (R Z7265 u40 40) u82 82) u104 104),(R Z1759 u106 106),(R Z1759 u106 106)⟩,(R (R Z2593 u82 82) u116 116),Z3684⟩,⟨⟨(R u79 Z346 79),Z6042,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1960,Z7754,Z1960,Z1960⟩,(R (R Z2883 u24 24) u40 40),(R Z4006 u32 32)⟩,⟨⟨(R u15 Z732 15),(R Z6839 u68 68),(R u15 Z732 15),(R u15 Z732 15)⟩,Z2223,(R u127 Z3151 127),Z4866⟩,⟨⟨(R u88 (R u84 Z1226 84) 88),Z7026,(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,(R Z2369 u62 62),Z3351,(R Z5519 u26 26)⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),(R (R Z5734 u32 32) u106 106),(R (R Z139 u68 68) u83 83),(R (R Z139 u68 68) u83 83)⟩,⟨Z1812,(R Z7289 u82 82),Z1812,Z1812⟩,Z2700,Z3726⟩,⟨⟨(R u65 Z437 65),(R Z6280 u83 83),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z2024 u104 104),(R Z7794 u116 116),(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u113 Z2952 113),(R Z4514 u32 32)⟩,⟨⟨(R u15 (R u14 Z759 14) 15),(R Z6872 u68 68),(R u15 (R u14 Z759 14) 15),(R u15 (R u14 Z759 14) 15)⟩,Z2248,(R Z3225 u94 94),(R (R Z4980 u32 32) u76 76)⟩,⟨⟨(R u92 Z1330 92),(R Z7066 u83 83),(R u92 Z1330 92),(R u92 Z1330 92)⟩,(R u127 (R u79 Z2446 79) 127),Z3439,(R Z5542 u26 26)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z5772 u106 106),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R (R Z7380 u40 40) u83 83) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,(R Z2774 u62 62),Z3773⟩,⟨⟨(R (R Z510 u78 78) u106 106),(R (R Z6645 u40 40) u104 104),(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨Z2125,(R (R Z7829 u40 40) u104 104),Z2125,Z2125⟩,Z3004,(R (R Z4550 u32 32) u62 62)⟩,⟨⟨(R Z940 u20 20),(R Z6907 u82 82),(R Z940 u20 20),(R Z940 u20 20)⟩,Z2264,(R u127 Z3250 127),(R Z5025 u76 76)⟩,⟨⟨Z1491,(R (R Z7157 u40 40) u104 104),Z1491,Z1491⟩,(R u49 Z2515 49),Z3496,(R (R Z5566 u26 26) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5574 u26 26),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1497 u94 94),Z7165,(R Z1497 u94 94),(R Z1497 u94 94)⟩,(R u113 Z2527 113),Z3525⟩,⟨⟨Z244,(R Z5797 u106 106),Z244,Z244⟩,⟨Z1892,(R Z7393 u83 83),Z1892,Z1892⟩,Z2791,Z3810⟩,⟨⟨(R u15 Z531 15),(R (R Z6714 u68 68) u82 82),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z2137,(R Z7837 u116 116),Z2137,Z2137⟩,(R Z3015 u106 106),(R Z4706 u62 62)⟩,⟨⟨(R Z1070 u86 86),(R Z6913 u82 82),(R Z1070 u86 86),(R Z1070 u86 86)⟩,(R Z2289 u106 106),(R u127 Z3256 127),(R (R Z5039 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5604 u32 32),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7200 u82 82),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u49 Z2544 49),Z3649⟩,⟨⟨(R u15 Z305 15),(R Z5848 u106 106),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1933,(R (R Z7590 u40 40) u104 104),Z1933,Z1933⟩,(R u127 Z2840 127),Z3861⟩,⟨⟨(R u79 Z659 79),(R (R (R (R Z6757 u40 40) u68 68) u82 82) u104 104),(R u79 Z659 79),(R u79 Z659 79)⟩,Z2153,Z3073,(R Z4820 u26 26)⟩,⟨⟨Z1129,(R Z7006 u116 116),Z1129,Z1129⟩,Z2348,(R u127 Z3298 127),(R Z5427 u26 26)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5715 u32 32),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1765,(R (R (R Z7276 u40 40) u82 82) u104 104),Z1765,Z1765⟩,(R u113 Z2632 113),Z3703⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z6144 u40 40) u104 104),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R Z1971 u104 104),Z7762,(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R (R Z2906 u104 104) u116 116),(R (R Z4118 u62 62) u76 76)⟩,⟨⟨(R u79 Z743 79),(R Z6846 u68 68),(R u79 Z743 79),(R u79 Z743 79)⟩,Z2236,(R u127 Z3163 127),(R (R (R Z4968 u26 26) u32 32) u76 76)⟩,⟨⟨(R (R Z1260 u26 26) u29 29),(R Z7035 u116 116),(R (R Z1260 u26 26) u29 29),(R (R Z1260 u26 26) u29 29)⟩,(R Z2395 u106 106),Z3393,(R (R (R Z5531 u26 26) u29 29) u62 62)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z5742 u32 32) u62 62),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1818,(R Z7305 u83 83),Z1818,Z1818⟩,(R u113 Z2732 113),Z3746⟩,⟨⟨(R u65 Z449 65),(R (R Z6543 u40 40) u104 104),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z2083,(R Z7815 u116 116),Z2083,Z2083⟩,Z2961,(R Z4524 u32 32)⟩,⟨⟨(R u15 Z767 15),(R (R Z6881 u68 68) u116 116),(R u15 Z767 15),(R u15 Z767 15)⟩,Z2253,(R u63 Z3232 63),(R (R (R Z5005 u32 32) u76 76) u106 106)⟩,⟨⟨(R u92 Z1370 92),Z7132,(R u92 Z1370 92),(R u92 Z1370 92)⟩,Z2477,Z3460,(R (R Z5550 u26 26) u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5579 u26 26),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z7171 u116 116),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R u113 Z2531 113),Z3575⟩,⟨⟨(R u22 Z263 22),Z5807,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1899,(R (R Z7454 u40 40) u104 104),Z1899,Z1899⟩,(R Z2802 u86 86),Z3826⟩,⟨⟨(R u79 Z556 79),(R Z6723 u68 68),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z2141,(R Z7846 u116 116),Z2141,Z2141⟩,(R u63 Z3025 63),(R (R Z4740 u32 32) u76 76)⟩,⟨⟨Z1075,(R Z6917 u83 83),Z1075,Z1075⟩,(R (R Z2294 u76 76) u106 106),(R u127 Z3260 127),(R Z5045 u76 76)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5654 u29 29) u32 32),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1735,(R Z7253 u82 82),Z1735,Z1735⟩,(R u49 Z2548 49),Z3665⟩,⟨⟨(R u79 Z328 79),Z5869,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1948 u40 40),(R (R Z7741 u40 40) u104 104),(R Z1948 u40 40),(R Z1948 u40 40)⟩,(R u127 Z2849 127),Z3868⟩,⟨⟨(R u14 Z689 14),(R (R (R (R Z6772 u40 40) u68 68) u83 83) u104 104),(R u14 Z689 14),(R u14 Z689 14)⟩,Z2159,(R u92 Z3101 92),(R Z4824 u26 26)⟩,⟨⟨(R u88 Z1159 88),(R (R Z7017 u40 40) u104 104),(R u88 Z1159 88),(R u88 Z1159 88)⟩,Z2353,Z3318,(R Z5454 u32 32)⟩⟩,⟨⟨⟨Z88,(R Z5719 u32 32),Z88,Z88⟩,⟨Z1789,(R Z7281 u82 82),Z1789,Z1789⟩,Z2655,Z3716⟩,⟨⟨Z406,(R (R (R Z6208 u40 40) u82 82) u104 104),Z406,Z406⟩,⟨Z1975,(R Z7767 u116 116),Z1975,Z1975⟩,(R u49 Z2921 49),(R (R Z4374 u26 26) u29 29)⟩,⟨⟨(R u79 Z748 79),(R (R (R Z6863 u40 40) u68 68) u104 104),(R u79 Z748 79),(R u79 Z748 79)⟩,Z2241,Z3208,(R (R (R Z4972 u26 26) u76 76) u106 106)⟩,⟨⟨Z1282,(R Z7048 u82 82),Z1282,Z1282⟩,(R (R Z2400 u78 78) u106 106),Z3399,(R (R (R Z5535 u26 26) u32 32) u106 106)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z5749 u32 32) u62 62),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1828,(R Z7360 u83 83),Z1828,Z1828⟩,(R u113 Z2743 113),Z3760⟩,⟨⟨Z459,(R (R Z6631 u40 40) u104 104),Z459,Z459⟩,⟨Z2093,(R (R Z7822 u40 40) u104 104),Z2093,Z2093⟩,(R Z2989 u26 26),(R Z4536 u32 32)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z6894 u40 40) u104 104),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,Z2257,(R u63 Z3237 63),(R (R Z5010 u32 32) u76 76)⟩,⟨⟨(R u92 (R u84 Z1425 84) 92),(R (R Z7145 u40 40) u104 104),(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,Z2499,Z3465,(R Z5554 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5584 u26 26),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u92 (R u88 Z1649 88) 92),(R (R (R (R Z7181 u40 40) u82 82) u83 83) u104 104),(R u92 (R u88 Z1649 88) 92),(R u92 (R u88 Z1649 88) 92)⟩,(R u113 Z2535 113),Z3632⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R Z5817 u106 106),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1920,(R (R Z7468 u40 40) u104 104),Z1920,Z1920⟩,Z2806,Z3831⟩,⟨⟨Z580,(R Z6729 u68 68),Z580,Z580⟩,⟨Z2145,(R Z7852 u116 116),Z2145,Z2145⟩,(R u127 Z3050 127),(R Z4799 u26 26)⟩,⟨⟨(R u30 (R u22 Z1084 22) 30),Z6937,(R u30 (R u22 Z1084 22) 30),(R u30 (R u22 Z1084 22) 30)⟩,Z2319,(R u63 Z3270 63),(R Z5418 u26 26)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5661 u29 29) u32 32),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1751,(R (R (R Z7258 u40 40) u82 82) u104 104),Z1751,Z1751⟩,(R u113 Z2572 113),Z3677⟩,⟨⟨(R u79 Z341 79),(R (R (R Z6003 u40 40) u68 68) u104 104),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1957,(R (R (R Z7751 u40 40) u104 104) u116 116),Z1957,Z1957⟩,Z2859,Z3885⟩,⟨⟨(R u15 Z728 15),(R (R Z6790 u68 68) u116 116),(R u15 Z728 15),(R u15 Z728 15)⟩,Z2214,(R u92 Z3116 92),(R Z4857 u32 32)⟩,⟨⟨(R u88 (R u84 Z1214 84) 88),(R (R Z7021 u40 40) u104 104),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,(R u14 Z2361 14),Z3326,(R (R Z5514 u26 26) u106 106)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5724 u32 32) u62 62),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1799,(R Z7285 u82 82),Z1799,Z1799⟩,(R Z2671 u20 20),Z3722⟩,⟨⟨(R u1 Z420 1),(R Z6260 u83 83),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R Z2002 u40 40),(R (R (R Z7779 u40 40) u104 104) u116 116),(R Z2002 u40 40),(R Z2002 u40 40)⟩,(R u113 Z2943 113),(R (R Z4470 u29 29) u32 32)⟩,⟨⟨(R u79 Z754 79),(R (R (R Z6867 u40 40) u68 68) u104 104),(R u79 Z754 79),(R u79 Z754 79)⟩,Z2245,Z3217,(R (R Z4976 u26 26) u76 76)⟩,⟨⟨Z1287,(R Z7058 u83 83),Z1287,Z1287⟩,(R u63 (R u15 Z2421 15) 63),Z3432,(R (R Z5539 u26 26) u32 32)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z5760 u62 62),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1838,(R (R (R Z7377 u40 40) u83 83) u104 104),Z1838,Z1838⟩,(R u22 Z2757 22),Z3765⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),(R (R Z6639 u40 40) u104 104),(R (R (R Z507 u76 76) u78 78) u106 106),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨Z2107,(R (R Z7826 u40 40) u104 104),Z2107,Z2107⟩,Z2995,(R Z4544 u32 32)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z6899,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,Z2261,(R u63 Z3247 63),(R Z5017 u76 76)⟩,⟨⟨(R u92 (R u84 Z1438 84) 92),(R (R Z7154 u40 40) u104 104),(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,(R Z2505 u104 104),Z3491,(R Z5561 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5598 u32 32),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z7195 u40 40) u82 82) u104 104),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2540 113),Z3639⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R Z5839 u106 106),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1929,(R (R Z7472 u40 40) u104 104),Z1929,Z1929⟩,(R u63 Z2815 63),Z3847⟩,⟨⟨(R u15 (R u14 Z622 14) 15),(R Z6742 u68 68),(R u15 (R u14 Z622 14) 15),(R u15 (R u14 Z622 14) 15)⟩,Z2149,(R u127 Z3062 127),(R Z4816 u26 26)⟩,⟨⟨(R u30 (R u22 Z1094 22) 30),Z6995,(R u30 (R u22 Z1094 22) 30),(R u30 (R u22 Z1094 22) 30)⟩,Z2343,(R u127 Z3293 127),(R Z5423 u26 26)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5710 u32 32) u106 106),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1760 u106 106),(R (R (R Z7272 u40 40) u82 82) u104 104),(R Z1760 u106 106),(R Z1760 u106 106)⟩,Z2594,Z3686⟩,⟨⟨Z353,(R (R Z6075 u40 40) u104 104),Z353,Z353⟩,⟨Z1967,Z7755,Z1967,Z1967⟩,(R (R Z2884 u24 24) u40 40),(R Z4008 u32 32)⟩,⟨⟨(R u15 Z735 15),(R (R (R Z6841 u40 40) u68 68) u104 104),(R u15 Z735 15),(R u15 Z735 15)⟩,Z2224,(R u127 Z3152 127),(R Z4869 u106 106)⟩,⟨⟨(R u88 (R u84 Z1227 84) 88),(R Z7028 u116 116),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,Z2376,Z3352,(R (R (R Z5521 u26 26) u29 29) u32 32)⟩⟩,⟨⟨⟨Z152,(R (R Z5735 u32 32) u106 106),Z152,Z152⟩,⟨Z1813,(R (R Z7290 u82 82) u116 116),Z1813,Z1813⟩,(R u49 Z2706 49),Z3729⟩,⟨⟨(R u65 Z440 65),(R Z6292 u83 83),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z2025 u104 104),Z7796,(R Z2025 u104 104),(R Z2025 u104 104)⟩,(R u113 Z2953 113),(R Z4516 u32 32)⟩,⟨⟨(R u15 (R u14 Z760 14) 15),(R Z6873 u68 68),(R u15 (R u14 Z760 14) 15),(R u15 (R u14 Z760 14) 15)⟩,Z2249,(R Z3226 u94 94),(R (R (R Z4991 u29 29) u32 32) u76 76)⟩,⟨⟨(R (R Z1339 u82 82) u94 94),(R Z7067 u83 83),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,(R u127 (R u79 Z2447 79) 127),Z3451,(R Z5543 u26 26)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z5773 u62 62) u106 106),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z7381 u40 40) u83 83) u104 104),(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116)⟩,Z2781,Z3793⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),(R (R Z6647 u40 40) u104 104),(R (R (R Z511 u76 76) u78 78) u106 106),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨(R Z2130 u106 106),(R (R (R Z7830 u40 40) u104 104) u116 116),(R Z2130 u106 106),(R Z2130 u106 106)⟩,Z3006,(R (R Z4552 u32 32) u62 62)⟩,⟨⟨(R Z941 u20 20),(R Z6908 u82 82),(R Z941 u20 20),(R Z941 u20 20)⟩,Z2273,(R u127 Z3251 127),(R Z5027 u76 76)⟩,⟨⟨Z1493,Z7158,Z1493,Z1493⟩,(R u49 Z2518 49),Z3498,(R (R Z5568 u26 26) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5576 u26 26) u62 62),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1499,Z7166,Z1499,Z1499⟩,(R u113 Z2528 113),Z3528⟩,⟨⟨Z247,(R Z5798 u106 106),Z247,Z247⟩,⟨Z1894,(R (R Z7395 u83 83) u116 116),Z1894,Z1894⟩,Z2793,Z3811⟩,⟨⟨(R u79 Z550 79),(R Z6716 u68 68),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z2138,Z7839,Z2138,Z2138⟩,(R Z3016 u106 106),(R Z4726 u62 62)⟩,⟨⟨(R Z1071 u86 86),(R (R Z6914 u82 82) u116 116),(R Z1071 u86 86),(R Z1071 u86 86)⟩,(R (R Z2290 u76 76) u106 106),(R u127 Z3257 127),(R (R Z5040 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5605 u32 32),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1712,(R (R (R Z7250 u40 40) u82 82) u104 104),Z1712,Z1712⟩,(R u49 Z2545 49),Z3651⟩,⟨⟨(R u15 Z308 15),(R Z5850 u106 106),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1934,(R (R (R Z7615 u40 40) u104 104) u116 116),Z1934,Z1934⟩,(R u127 Z2841 127),Z3863⟩,⟨⟨(R u79 Z660 79),(R (R Z6759 u68 68) u82 82),(R u79 Z660 79),(R u79 Z660 79)⟩,Z2154,Z3085,(R Z4821 u26 26)⟩,⟨⟨(R Z1153 u24 24),Z7007,(R Z1153 u24 24),(R Z1153 u24 24)⟩,Z2349,(R u127 Z3300 127),(R Z5428 u26 26)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5716 u32 32) u62 62),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1770,(R (R (R Z7277 u40 40) u82 82) u104 104),Z1770,Z1770⟩,(R u113 Z2634 113),Z3706⟩,⟨⟨(R u88 Z382 88),(R (R Z6172 u82 82) u83 83),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R Z1972 u104 104),(R Z7763 u116 116),(R Z1972 u104 104),(R Z1972 u104 104)⟩,Z2912,(R Z4322 u29 29)⟩,⟨⟨(R u79 Z744 79),(R Z6847 u68 68),(R u79 Z744 79),(R u79 Z744 79)⟩,Z2237,(R u127 Z3164 127),(R (R Z4969 u26 26) u76 76)⟩,⟨⟨Z1267,(R Z7043 u82 82),Z1267,Z1267⟩,(R (R Z2396 u78 78) u106 106),Z3394,(R (R Z5532 u26 26) u32 32)⟩⟩,⟨⟨⟨(R Z167 u20 20),(R Z5743 u32 32),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1821,(R (R (R Z7355 u40 40) u83 83) u104 104),Z1821,Z1821⟩,(R u113 Z2733 113),Z3756⟩,⟨⟨(R u65 Z450 65),(R (R Z6575 u40 40) u104 104),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z2084,(R (R Z7819 u40 40) u104 104),Z2084,Z2084⟩,Z2965,(R (R Z4526 u32 32) u106 106)⟩,⟨⟨(R u79 Z793 79),(R Z6883 u68 68),(R u79 Z793 79),(R u79 Z793 79)⟩,Z2254,(R u63 Z3233 63),(R (R Z5006 u32 32) u76 76)⟩,⟨⟨(R u92 Z1371 92),Z7133,(R u92 Z1371 92),(R u92 Z1371 92)⟩,(R Z2478 u40 40),Z3462,(R Z5551 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5580 u26 26) u62 62),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z7172,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u113 Z2532 113),Z3578⟩,⟨⟨(R u22 (R u14 Z267 14) 22),(R Z5810 u62 62),(R u22 (R u14 Z267 14) 22),(R u22 (R u14 Z267 14) 22)⟩,⟨Z1900,(R Z7458 u116 116),Z1900,Z1900⟩,(R Z2803 u86 86),Z3828⟩,⟨⟨(R u79 Z557 79),(R (R (R Z6724 u40 40) u68 68) u104 104),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z2142,Z7848,Z2142,Z2142⟩,(R u63 Z3037 63),(R (R Z4744 u76 76) u106 106)⟩,⟨⟨(R u30 (R u22 Z1081 22) 30),(R (R (R Z6925 u40 40) u83 83) u104 104),(R u30 (R u22 Z1081 22) 30),(R u30 (R u22 Z1081 22) 30)⟩,Z2295,(R u127 Z3261 127),(R Z5051 u76 76)⟩⟩,⟨⟨⟨Z35,(R (R Z5655 u29 29) u32 32),Z35,Z35⟩,⟨Z1736,(R (R Z7254 u82 82) u116 116),Z1736,Z1736⟩,(R u49 Z2549 49),Z3668⟩,⟨⟨(R u79 Z331 79),(R Z5870 u62 62),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1950 u40 40),(R (R Z7748 u40 40) u104 104),(R Z1950 u40 40),(R Z1950 u40 40)⟩,(R u127 Z2850 127),Z3875⟩,⟨⟨(R u30 (R u14 Z690 14) 30),(R (R Z6777 u68 68) u83 83),(R u30 (R u14 Z690 14) 30),(R u30 (R u14 Z690 14) 30)⟩,Z2162,(R u92 Z3107 92),(R (R Z4825 u26 26) u62 62)⟩,⟨⟨Z1171,(R (R Z7018 u40 40) u104 104),Z1171,Z1171⟩,(R u14 Z2355 14),Z3320,(R (R Z5457 u32 32) u106 106)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5721 u32 32),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1791,(R Z7282 u82 82),Z1791,Z1791⟩,Z2664,Z3718⟩,⟨⟨(R u1 Z411 1),(R Z6211 u82 82),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1976 u104 104),(R (R Z7776 u40 40) u104 104),(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u49 Z2926 49),(R Z4384 u26 26)⟩,⟨⟨(R u79 Z749 79),(R (R (R Z6864 u40 40) u68 68) u104 104),(R u79 Z749 79),(R u79 Z749 79)⟩,Z2242,Z3209,(R (R Z4973 u26 26) u76 76)⟩,⟨⟨Z1283,(R Z7049 u82 82),Z1283,Z1283⟩,(R u63 (R u15 Z2411 15) 63),Z3417,(R (R Z5536 u26 26) u32 32)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z5750 u32 32),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1832,(R Z7361 u83 83),Z1832,Z1832⟩,(R u113 Z2744 113),Z3761⟩,⟨⟨(R u14 Z472 14),(R (R Z6634 u40 40) u104 104),(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z2102,(R (R Z7823 u40 40) u104 104),Z2102,Z2102⟩,(R (R Z2990 u26 26) u62 62),(R Z4538 u32 32)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z6895,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,Z2258,(R u63 Z3238 63),(R (R (R Z5011 u32 32) u62 62) u76 76)⟩,⟨⟨(R u92 (R u84 Z1429 84) 92),Z7146,(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,(R Z2501 u104 104),Z3467,(R Z5555 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5585 u26 26) u62 62),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7183 u82 82) u83 83),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2536 113),Z3633⟩,⟨⟨(R Z295 u78 78),(R Z5819 u106 106),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1922,(R (R Z7469 u40 40) u104 104),Z1922,Z1922⟩,(R u63 Z2808 63),Z3832⟩,⟨⟨(R Z588 u28 28),(R (R Z6731 u68 68) u82 82),(R Z588 u28 28),(R Z588 u28 28)⟩,Z2146,(R u127 Z3056 127),(R Z4813 u26 26)⟩,⟨⟨(R u30 (R u22 Z1085 22) 30),(R (R Z6939 u40 40) u104 104),(R u30 (R u22 Z1085 22) 30),(R u30 (R u22 Z1085 22) 30)⟩,Z2326,(R u63 Z3272 63),(R (R Z5420 u26 26) u32 32)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5662 u29 29) u32 32) u62 62),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1754,(R (R Z7262 u82 82) u116 116),Z1754,Z1754⟩,(R u113 Z2573 113),Z3680⟩,⟨⟨(R u79 Z343 79),(R (R (R Z6004 u40 40) u68 68) u104 104),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1958,(R (R Z7752 u40 40) u104 104),Z1958,Z1958⟩,(R Z2880 u40 40),(R Z3993 u26 26)⟩,⟨⟨(R u15 Z730 15),(R Z6791 u68 68),(R u15 Z730 15),(R u15 Z730 15)⟩,Z2217,(R Z3118 u116 116),(R (R Z4858 u32 32) u62 62)⟩,⟨⟨(R u88 (R u84 Z1215 84) 88),Z7022,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,(R u14 Z2363 14),Z3327,(R Z5517 u26 26)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5732 u32 32) u106 106),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1800,(R Z7286 u82 82),Z1800,Z1800⟩,(R Z2672 u20 20),Z3724⟩,⟨⟨(R u1 Z423 1),(R Z6272 u83 83),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z2015,(R (R Z7780 u40 40) u104 104),Z2015,Z2015⟩,(R u113 Z2946 113),(R (R Z4472 u29 29) u32 32)⟩,⟨⟨(R u79 Z757 79),(R (R (R Z6868 u40 40) u68 68) u104 104),(R u79 Z757 79),(R u79 Z757 79)⟩,Z2246,Z3220,(R (R Z4977 u26 26) u76 76)⟩,⟨⟨(R u92 Z1317 92),(R (R (R Z7061 u40 40) u83 83) u104 104),(R u92 Z1317 92),(R u92 Z1317 92)⟩,(R u127 (R u79 Z2437 79) 127),Z3434,(R (R Z5540 u26 26) u32 32)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z5768 u106 106),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1846,(R (R (R Z7378 u40 40) u83 83) u104 104),Z1846,Z1846⟩,(R u22 Z2766 22),Z3769⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),(R (R (R Z6643 u40 40) u104 104) u116 116),(R (R (R Z508 u76 76) u78 78) u106 106),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨Z2108,(R (R (R Z7827 u40 40) u104 104) u116 116),Z2108,Z2108⟩,Z2998,(R Z4546 u32 32)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z6900,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,Z2262,(R u127 Z3248 127),(R Z5019 u76 76)⟩,⟨⟨(R u92 (R Z1443 u76 76) 92),(R (R (R Z7155 u40 40) u104 104) u116 116),(R u92 (R Z1443 u76 76) 92),(R u92 (R Z1443 u76 76) 92)⟩,(R u49 Z2509 49),Z3493,(R Z5563 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5599 u32 32),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7197 u82 82),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2541,Z3641⟩,⟨⟨(R (R Z299 u78 78) u86 86),(R Z5841 u106 106),(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨Z1930,Z7477,Z1930,Z1930⟩,(R u63 Z2826 63),Z3849⟩,⟨⟨(R u79 Z656 79),(R Z6746 u68 68),(R u79 Z656 79),(R u79 Z656 79)⟩,Z2150,(R u127 Z3063 127),(R Z4817 u26 26)⟩,⟨⟨(R u22 Z1095 22),Z6996,(R u22 Z1095 22),(R u22 Z1095 22)⟩,Z2344,(R u127 Z3294 127),(R (R Z5424 u26 26) u106 106)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5712 u32 32),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1761,(R (R (R Z7273 u40 40) u82 82) u104 104),Z1761,Z1761⟩,(R u49 Z2597 49),Z3688⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z6094,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1968,(R Z7756 u116 116),Z1968,Z1968⟩,(R (R Z2885 u24 24) u40 40),(R Z4046 u62 62)⟩,⟨⟨(R u15 Z739 15),(R Z6842 u68 68),(R u15 Z739 15),(R u15 Z739 15)⟩,Z2229,(R u127 Z3153 127),Z4878⟩,⟨⟨(R u88 (R Z1232 u86 86) 88),Z7030,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,Z2377,Z3357,(R (R Z5527 u26 26) u29 29)⟩⟩,⟨⟨⟨Z159,(R (R Z5736 u32 32) u106 106),Z159,Z159⟩,⟨Z1814,(R (R Z7291 u82 82) u116 116),Z1814,Z1814⟩,(R u49 Z2719 49),Z3733⟩,⟨⟨(R u65 Z441 65),(R (R Z6322 u40 40) u104 104),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z2027 u104 104),(R (R Z7799 u40 40) u104 104),(R Z2027 u104 104),(R Z2027 u104 104)⟩,(R u113 Z2955 113),(R Z4518 u32 32)⟩,⟨⟨(R u15 (R u14 Z762 14) 15),(R Z6876 u68 68),(R u15 (R u14 Z762 14) 15),(R u15 (R u14 Z762 14) 15)⟩,Z2250,(R Z3227 u94 94),(R (R (R Z4995 u29 29) u76 76) u106 106)⟩,⟨⟨Z1341,(R (R Z7075 u40 40) u104 104),Z1341,Z1341⟩,Z2454,Z3452,(R (R Z5544 u26 26) u106 106)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z5777,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z7382 u40 40) u83 83) u104 104),(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,Z2782,Z3794⟩,⟨⟨Z512,(R (R Z6650 u40 40) u104 104),Z512,Z512⟩,⟨(R Z2131 u106 106),(R (R (R Z7831 u40 40) u104 104) u116 116),(R Z2131 u106 106),(R Z2131 u106 106)⟩,Z3009,(R Z4654 u106 106)⟩,⟨⟨Z1023,(R (R (R Z6910 u40 40) u82 82) u104 104),Z1023,Z1023⟩,Z2274,(R u127 Z3252 127),(R (R Z5036 u76 76) u106 106)⟩,⟨⟨(R Z1494 u94 94),Z7159,(R Z1494 u94 94),(R Z1494 u94 94)⟩,(R u49 Z2524 49),Z3500,(R (R Z5569 u26 26) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5577 u26 26),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z7169,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u113 Z2529 113),Z3536⟩,⟨⟨(R u22 (R u14 Z261 14) 22),(R Z5800 u106 106),(R u22 (R u14 Z261 14) 22),(R u22 (R u14 Z261 14) 22)⟩,⟨Z1896,(R (R Z7446 u40 40) u104 104),Z1896,Z1896⟩,Z2796,Z3813⟩,⟨⟨(R u79 Z551 79),(R Z6721 u68 68),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z2139,(R Z7841 u116 116),Z2139,Z2139⟩,Z3018,(R Z4730 u62 62)⟩,⟨⟨(R Z1072 u86 86),(R Z6915 u82 82),(R Z1072 u86 86),(R Z1072 u86 86)⟩,(R (R Z2291 u76 76) u106 106),(R u127 Z3258 127),(R (R (R Z5041 u62 62) u76 76) u106 106)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5606 u32 32),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1723,(R Z7251 u82 82),Z1723,Z1723⟩,(R u49 Z2546 49),Z3661⟩,⟨⟨(R u15 Z309 15),Z5858,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1941,(R (R Z7616 u40 40) u104 104),Z1941,Z1941⟩,(R u127 Z2846 127),Z3864⟩,⟨⟨(R Z669 u78 78),(R (R (R Z6761 u68 68) u82 82) u116 116),(R Z669 u78 78),(R Z669 u78 78)⟩,Z2155,(R Z3094 u28 28),(R Z4822 u26 26)⟩,⟨⟨(R Z1154 u24 24),(R (R Z7009 u40 40) u104 104),(R Z1154 u24 24),(R Z1154 u24 24)⟩,Z2350,Z3316,(R Z5429 u26 26)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5717 u32 32),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1787,(R Z7278 u82 82),Z1787,Z1787⟩,(R (R Z2645 u83 83) u116 116),Z3708⟩,⟨⟨(R u88 Z393 88),(R (R (R Z6206 u40 40) u82 82) u104 104),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R Z1973 u104 104),Z7765,(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u49 Z2917 49),(R Z4328 u32 32)⟩,⟨⟨(R u79 Z745 79),(R (R (R Z6849 u40 40) u68 68) u104 104),(R u79 Z745 79),(R u79 Z745 79)⟩,Z2238,(R u127 Z3165 127),(R (R Z4970 u26 26) u76 76)⟩,⟨⟨Z1268,(R (R (R Z7046 u40 40) u82 82) u104 104),Z1268,Z1268⟩,(R (R Z2397 u78 78) u106 106),Z3395,(R (R Z5533 u26 26) u32 32)⟩⟩,⟨⟨⟨Z194,(R Z5747 u32 32),Z194,Z194⟩,⟨Z1822,(R Z7356 u83 83),Z1822,Z1822⟩,(R u113 Z2738 113),Z3758⟩,⟨⟨(R u65 Z452 65),(R (R Z6603 u40 40) u104 104),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z2089,(R (R (R Z7820 u40 40) u104 104) u116 116),Z2089,Z2089⟩,(R Z2986 u62 62),(R (R Z4528 u32 32) u106 106)⟩,⟨⟨(R u79 Z794 79),(R Z6884 u82 82),(R u79 Z794 79),(R u79 Z794 79)⟩,Z2255,(R u63 Z3234 63),(R (R Z5008 u32 32) u76 76)⟩,⟨⟨(R Z1393 u83 83),(R Z7134 u116 116),(R Z1393 u83 83),(R Z1393 u83 83)⟩,(R Z2479 u40 40),Z3463,(R (R Z5552 u26 26) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5581 u26 26),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z7173 u82 82) u83 83),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u113 Z2533 113),Z3613⟩,⟨⟨Z277,Z5812,Z277,Z277⟩,⟨Z1906,Z7459,Z1906,Z1906⟩,(R Z2804 u86 86),Z3829⟩,⟨⟨(R Z562 u76 76),(R Z6726 u68 68),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z2143,(R Z7849 u116 116),Z2143,Z2143⟩,(R u127 Z3045 127),(R Z4747 u76 76)⟩,⟨⟨(R u22 Z1082 22),(R Z6927 u83 83),(R u22 Z1082 22),(R u22 Z1082 22)⟩,Z2300,(R u127 Z3263 127),(R Z5052 u76 76)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5659 u29 29) u32 32),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1737,(R Z7255 u82 82),Z1737,Z1737⟩,(R u49 Z2550 49),Z3670⟩,⟨⟨(R u79 Z335 79),(R (R Z5962 u68 68) u82 82),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1955,(R (R Z7749 u40 40) u104 104),Z1955,Z1955⟩,(R u127 Z2852 127),Z3880⟩,⟨⟨(R u30 (R u14 Z691 14) 30),(R (R (R Z6786 u40 40) u68 68) u104 104),(R u30 (R u14 Z691 14) 30),(R u30 (R u14 Z691 14) 30)⟩,Z2189,(R u92 Z3110 92),(R Z4849 u32 32)⟩,⟨⟨(R Z1181 u83 83),(R (R (R Z7019 u40 40) u104 104) u116 116),(R Z1181 u83 83),(R Z1181 u83 83)⟩,(R u14 Z2357 14),Z3324,Z5471⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5722 u32 32),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1796,(R Z7283 u82 82),Z1796,Z1796⟩,(R Z2669 u20 20),Z3719⟩,⟨⟨(R u1 Z414 1),(R Z6212 u82 82),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1977,(R (R Z7777 u40 40) u104 104),Z1977,Z1977⟩,(R u49 Z2929 49),(R Z4428 u32 32)⟩,⟨⟨(R u79 Z751 79),(R (R (R Z6865 u40 40) u68 68) u104 104),(R u79 Z751 79),(R u79 Z751 79)⟩,Z2243,Z3211,(R (R Z4974 u26 26) u76 76)⟩,⟨⟨Z1285,(R Z7051 u82 82),Z1285,Z1285⟩,(R u63 (R u15 Z2417 15) 63),Z3418,(R (R Z5537 u26 26) u32 32)⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R Z5751 u32 32) u62 62),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1833,(R Z7368 u83 83),Z1833,Z1833⟩,(R u113 Z2745 113),Z3762⟩,⟨⟨(R Z483 u26 26),(R (R Z6635 u40 40) u104 104),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z2104,(R (R (R Z7824 u40 40) u104 104) u116 116),Z2104,Z2104⟩,(R (R Z2991 u26 26) u62 62),(R Z4540 u32 32)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z6896,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,Z2259,(R u63 Z3241 63),(R (R Z5014 u76 76) u106 106)⟩,⟨⟨(R u92 (R u84 Z1431 84) 92),(R (R Z7152 u40 40) u104 104),(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,(R Z2502 u104 104),Z3488,(R Z5556 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5586 u26 26) u62 62),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7186 u82 82) u83 83),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2537 113),Z3635⟩,⟨⟨(R Z296 u86 86),(R Z5821 u106 106),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1923,(R (R Z7470 u40 40) u104 104),Z1923,Z1923⟩,(R u63 Z2811 63),Z3842⟩,⟨⟨(R Z590 u28 28),(R Z6738 u68 68),(R Z590 u28 28),(R Z590 u28 28)⟩,Z2147,(R u127 Z3057 127),(R (R Z4814 u26 26) u29 29)⟩,⟨⟨(R u22 Z1086 22),Z6942,(R u22 Z1086 22),(R u22 Z1086 22)⟩,Z2328,(R u127 Z3291 127),(R Z5421 u26 26)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5708 u32 32),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1757,(R Z7263 u82 82),Z1757,Z1757⟩,(R u113 Z2575 113),Z3682⟩,⟨⟨(R u79 Z344 79),(R Z6040 u83 83),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1959,(R (R Z7753 u40 40) u104 104),Z1959,Z1959⟩,(R (R Z2882 u24 24) u40 40),(R Z3995 u26 26)⟩,⟨⟨(R u15 Z731 15),(R (R (R Z6811 u40 40) u68 68) u104 104),(R u15 Z731 15),(R u15 Z731 15)⟩,Z2219,Z3124,Z4859⟩,⟨⟨(R u88 (R u84 Z1225 84) 88),Z7023,(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,(R u14 Z2366 14),Z3328,(R Z5518 u26 26)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5733 u32 32) u106 106),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1808,(R Z7288 u82 82),Z1808,Z1808⟩,(R Z2673 u20 20),Z3725⟩,⟨⟨(R u65 Z434 65),(R Z6276 u83 83),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z2019,Z7792,Z2019,Z2019⟩,(R u113 Z2947 113),(R (R Z4510 u29 29) u62 62)⟩,⟨⟨Z758,(R Z6870 u68 68),Z758,Z758⟩,Z2247,Z3224,(R (R (R Z4978 u26 26) u62 62) u76 76)⟩,⟨⟨(R u92 Z1318 92),(R Z7062 u83 83),(R u92 Z1318 92),(R u92 Z1318 92)⟩,(R u127 (R u79 Z2443 79) 127),Z3437,(R (R (R Z5541 u26 26) u32 32) u62 62)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z5770 u106 106),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1866 u68 68) u104 104),(R (R (R Z7379 u40 40) u83 83) u104 104),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,(R u22 Z2769 22),Z3771⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R (R Z6644 u40 40) u104 104) u116 116),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z2122,(R (R Z7828 u40 40) u104 104),Z2122,Z2122⟩,Z3002,(R Z4548 u32 32)⟩,⟨⟨(R (R Z888 u20 20) u26 26),(R (R Z6901 u82 82) u83 83),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,Z2263,(R u127 Z3249 127),(R (R Z5022 u76 76) u106 106)⟩,⟨⟨Z1490,(R (R Z7156 u40 40) u104 104),Z1490,Z1490⟩,(R u49 Z2511 49),Z3495,(R (R Z5565 u26 26) u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5601 u32 32) u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7198 u82 82),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u49 Z2542 49),Z3642⟩,⟨⟨Z300,(R Z5843 u106 106),Z300,Z300⟩,⟨Z1931,Z7481,Z1931,Z1931⟩,(R u127 Z2834 127),Z3854⟩,⟨⟨(R u79 Z657 79),(R Z6747 u68 68),(R u79 Z657 79),(R u79 Z657 79)⟩,Z2151,Z3068,(R Z4818 u26 26)⟩,⟨⟨(R u30 (R u22 Z1096 22) 30),Z7000,(R u30 (R u22 Z1096 22) 30),(R u30 (R u22 Z1096 22) 30)⟩,Z2345,(R u127 Z3295 127),(R Z5425 u26 26)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5713 u32 32),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1762 u106 106),(R (R (R Z7274 u40 40) u82 82) u104 104),(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u49 Z2598 49),Z3697⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z6108 u83 83),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1969,Z7758,Z1969,Z1969⟩,(R u88 Z2889 88),(R (R Z4078 u32 32) u76 76)⟩,⟨⟨(R u15 Z741 15),(R Z6843 u68 68),(R u15 Z741 15),(R u15 Z741 15)⟩,Z2230,(R u127 Z3154 127),(R (R Z4952 u26 26) u76 76)⟩,⟨⟨Z1235,Z7033,Z1235,Z1235⟩,Z2382,Z3359,(R (R Z5528 u26 26) u29 29)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R (R Z5737 u32 32) u62 62) u106 106),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1815,(R Z7292 u82 82),Z1815,Z1815⟩,(R u113 Z2727 113),Z3735⟩,⟨⟨(R u65 Z446 65),(R (R Z6323 u40 40) u104 104),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z2028 u104 104),(R (R (R Z7800 u40 40) u104 104) u116 116),(R Z2028 u104 104),(R Z2028 u104 104)⟩,(R u113 Z2956 113),(R Z4520 u32 32)⟩,⟨⟨(R u15 Z763 15),(R Z6879 u68 68),(R u15 Z763 15),(R u15 Z763 15)⟩,Z2251,(R Z3228 u94 94),(R (R Z5002 u32 32) u76 76)⟩,⟨⟨(R Z1364 u28 28),(R (R Z7130 u40 40) u104 104),(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R Z2475 u40 40),Z3454,(R Z5547 u26 26)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5784,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1871,(R Z7387 u83 83),Z1871,Z1871⟩,Z2787,Z3797⟩,⟨⟨(R u15 Z518 15),(R (R Z6651 u40 40) u104 104),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z2133 u106 106),(R (R Z7832 u40 40) u104 104),(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R Z3012 u106 106),(R Z4658 u106 106)⟩,⟨⟨(R Z1049 u29 29),(R Z6911 u82 82),(R Z1049 u29 29),(R Z1049 u29 29)⟩,Z2276,(R u127 Z3253 127),(R (R Z5037 u76 76) u106 106)⟩,⟨⟨(R Z1495 u94 94),(R Z7160 u116 116),(R Z1495 u94 94),(R Z1495 u94 94)⟩,(R u113 Z2525 113),Z3505,(R (R (R Z5571 u26 26) u62 62) u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18390 ok18390)
