import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1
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
private def s21116 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1116978477548535836) (lf 90117) (lf 90117)) (node (lf 64325524332597) (lf 765702099425329160) (lf 64325524332597) (lf 64325524332597)) (node (lf 53332555702301) (lf 8560280145480326545468) (lf 53332555702301) (lf 53332555702301)) (lf 1139548160517701820)) (node (node (lf 14161207443) (lf 1080958476085526572) (lf 14161207443) (lf 14161207443)) (node (lf 1126002723126591642) (lf 1098993765584617480) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 15638241445) (lf 3391803)) (node (node (lf 270359) (lf 1116994970222805044) (lf 270359) (lf 270359)) (node (lf 1026937276495052932) (lf 747687704002871332) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 139104127590573) (lf 3441021)) (node (node (lf 1044936279962468516) (lf 122606686879752) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 64327135158293) (lf 8707908129171172032550) (lf 64327135158293) (lf 64327135158293)) (lf 16712130803) (lf 1135014321366990912))) (node (node (node (lf 7158066364012550996100) (lf 8264916056523206393896) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 101717107957927) (lf 91265370996744) (lf 101717107957927) (lf 101717107957927)) (node (lf 1008927827197329564) (lf 9002956971651933814852) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 8658067553)) (node (node (lf 1237127) (lf 9297996777246626889772) (lf 1237127) (lf 1237127)) (node (lf 68723839311917) (lf 8560027921910960783380) (lf 68723839311917) (lf 68723839311917)) (lf 16577781959) (lf 3457357)) (node (node (lf 1351843) (lf 1117010363385823284) (lf 1351843) (lf 1351843)) (node (lf 7047012361) (lf 6936804524210208047140) (lf 7047012361) (lf 7047012361)) (lf 1958095) (lf 1135014318951071772)) (node (node (lf 3020251173) (lf 1004406082002976804) (lf 3020251173) (lf 3020251173)) (node (lf 990909030104334484) (lf 891806190613872682) (lf 990909030104334484) (lf 990909030104334484)) (lf 113643749955258445950943288) (lf 981902379597906006))) (node (node (node (lf 4765048839) (lf 7822284270745919422504) (lf 4765048839) (lf 4765048839)) (node (lf 66524279136297) (lf 1062947375842476040) (lf 66524279136297) (lf 66524279136297)) (node (lf 12987084341976450695200) (lf 8707908146763358076998) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3375389)) (node (node (lf 1946378259) (lf 1116987273641558060) (lf 1946378259) (lf 1946378259)) (node (lf 864795044787617948) (lf 7748479269057321205780) (lf 864795044787617948) (lf 864795044787617948)) (lf 9150666052579048063144) (lf 3408225)) (node (node (lf 1026913085091496068) (lf 1008908577555447866) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1495245658989871172) (lf 882795692824231972) (lf 1495245658989871172) (lf 1495245658989871172)) (lf 16577880243) (lf 1080971124496269356)) (node (node (lf 15906218149) (lf 1004413780195098684) (lf 15906218149) (lf 15906218149)) (node (lf 8120901719) (lf 9002902918560800620594) (lf 8120901719) (lf 8120901719)) (lf 8255135803) (lf 8855193845887406506012))) (node (node (node (lf 1286283) (lf 8265105207707556298792) (lf 1286283) (lf 1286283)) (node (lf 33539064487979) (lf 909834881834975240) (lf 33539064487979) (lf 33539064487979)) (lf 1925283) (lf 3326247)) (node (node (lf 51131384569877) (lf 9150548925446248644652) (lf 51131384569877) (lf 51131384569877)) (node (lf 565315) (lf 9002920916466635718676) (lf 565315) (lf 565315)) (lf 62129722662989) (lf 3457393)) (node (node (lf 57727112241189) (lf 1008922871206674508) (lf 57727112241189) (lf 57727112241189)) (node (lf 120410953392339) (lf 8707854084876131860516) (lf 120410953392339) (lf 120410953392339)) (lf 139104933028069) (lf 107214598144054)) (node (node (lf 133603213631667) (lf 1062972121699680338) (lf 133603213631667) (lf 133603213631667)) (node (lf 9224371956933029609626) (lf 9003056044246666379320) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 68727329235005) (lf 981870486713958428)))) (node (node (node (node (lf 548875) (lf 8265105201110486532124) (lf 548875) (lf 548875)) (node (lf 33538661720085) (lf 882795691481792520) (lf 33538661720085) (lf 33538661720085)) (node (lf 68725718491165) (lf 7453376426261984362564) (lf 68725718491165) (lf 68725718491165)) (lf 1007735)) (node (node (lf 1220629) (lf 819749695282135084) (lf 1220629) (lf 1220629)) (node (lf 35738222026781) (lf 134148203937800) (lf 35738222026781) (lf 35738222026781)) (lf 16443547845) (lf 3375425)) (node (node (lf 188431) (lf 1080969471201902644) (lf 188431) (lf 188431)) (node (lf 118211393151111) (lf 7231889378995314442276) (lf 118211393151111) (lf 118211393151111)) (lf 1135039063399415980) (lf 3359103)) (node (node (lf 127555698237604) (lf 14965997576) (lf 127555698237604) (lf 127555698237604)) (node (lf 64327403610133) (lf 8707691958588081111082) (lf 64327403610133) (lf 64327403610133)) (lf 16577880279) (lf 123156241842252))) (node (node (node (lf 2483200005) (lf 864783491727261736) (lf 2483200005) (lf 2483200005)) (node (lf 100617327796375) (lf 846770192460890120) (lf 100617327796375) (lf 100617327796375)) (node (lf 1826911) (lf 1098986069003272260) (lf 1826911) (lf 1826911)) (lf 8658034753)) (node (node (lf 14429642899) (lf 7896071249239915102252) (lf 14429642899) (lf 14429642899)) (node (lf 68723570810909) (lf 8707628896098669903892) (lf 68723570810909) (lf 68723570810909)) (lf 8121098345) (lf 3457359)) (node (node (lf 1351717) (lf 1135030259721961524) (lf 1351717) (lf 1351717)) (node (lf 7047159817) (lf 8560118002699601379364) (lf 7047159817) (lf 7047159817)) (lf 16175194349) (lf 107213658423336)) (node (node (lf 59927477723179) (lf 1004418176631062564) (lf 59927477723179) (lf 59927477723179)) (node (lf 48934106587207) (lf 1044928579018358826) (lf 48934106587207) (lf 48934106587207)) (lf 113643749955257345633878072) (lf 1135024766928781398))) (node (node (node (lf 108862792450183) (lf 9150449844055423057960) (lf 108862792450183) (lf 108862792450183)) (node (lf 66524816023593) (lf 101160975794184) (lf 66524816023593) (lf 66524816023593)) (node (lf 106994141370981130044981282) (lf 8707908148962381332554) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3490077)) (node (node (lf 6107389979) (lf 8265069181109560524844) (lf 6107389979) (lf 6107389979)) (node (lf 1135011022429847708) (lf 7305793440084505690132) (lf 1135011022429847708) (lf 1135011022429847708)) (lf 1117024664621449384) (lf 3514795)) (node (node (lf 88859811120682653817520134) (lf 1008911876090331200) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12322920488879339945998) (lf 9002893903664964468772) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 2007157) (lf 107214597963828)) (node (node (lf 1392806) (lf 1004413780731969604) (lf 1392806) (lf 1392806)) (node (lf 8120967257) (lf 8707908135768241799218) (lf 8120967257) (lf 8120967257)) (lf 16980598971) (lf 7084324429206577840156))) (node (node (node (lf 1417373) (lf 9150593959243499175976) (lf 1417373) (lf 1417373)) (node (lf 103916399648923) (lf 1098986069003108360) (lf 103916399648923) (lf 103916399648923)) (lf 1876069) (lf 3178801)) (node (node (lf 10478164998020038606868) (lf 9150566939844758159404) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1630403) (lf 9002956945263654748180) (lf 1630403) (lf 1630403)) (lf 68726792233005) (lf 3277173)) (node (node (lf 57727112241161) (lf 1008923970718318668) (lf 57727112241161) (lf 57727112241161)) (node (lf 8929206034056162730178) (lf 8707664934791293583398) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 1135043461982863588) (lf 954870335869190202)) (node (node (lf 1089973376418857106) (lf 1062977062656868447) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 53332555817037) (lf 882808886963765308) (lf 53332555817037) (lf 53332555817037)) (lf 114852675792886373586534460) (lf 819740899189112860)))) (node (node (node (node (lf 1204357) (lf 6715389554328785485864) (lf 1204357) (lf 1204357)) (node (lf 93091568025198314593337364) (lf 90165859352584) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 139103053766869) (lf 9002902928456405270596) (lf 139103053766869) (lf 139103053766869)) (lf 2056431)) (node (node (lf 14295408787) (lf 9150404810258172526636) (lf 14295408787) (lf 14295408787)) (node (lf 68723570860085) (lf 1062977062656868360) (lf 68723570860085) (lf 68723570860085)) (lf 7047274535) (lf 3522881)) (node (node (lf 14899429526) (lf 119852807847988) (lf 14899429526) (lf 14899429526)) (node (lf 1035941177349128326) (lf 8707628904894762926116) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 7584211023) (lf 131954482479139)) (node (node (lf 90068884532266470469812234) (lf 1004400583371014164) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 134704470319301) (lf 8707709972986590625834) (lf 134704470319301) (lf 134704470319301)) (lf 9150697582724241866934) (lf 1008919579315667022))) (node (node (node (lf 1351813) (lf 981877083783725096) (lf 1351813) (lf 1351813)) (node (lf 1107986675685179542) (lf 1044928579017981960) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 778319) (lf 8117477228414757322822) (lf 778319) (lf 778319)) (lf 3162371)) (node (node (lf 12416376981) (lf 9150449846254446313516) (lf 12416376981) (lf 12416376981)) (node (lf 139101174472891) (lf 801722103438393364) (lf 139101174472891) (lf 139101174472891)) (lf 108807751488355205487820840) (lf 3424599)) (node (node (lf 88255274378863047984037892) (lf 981884780365316150) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 981897982089117834) (lf 7305757420083579682852) (lf 981897982089117834) (lf 981897982089117834)) (lf 7852679251) (lf 963877533915988008)) (node (node (lf 59927477723173) (lf 1099000915631702052) (lf 59927477723173) (lf 59927477723173)) (node (lf 1108007568553951430) (lf 846774592386596914) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 136905708437736) (lf 1080987068958376032))) (node (node (node (lf 2885804043) (lf 981877083783921704) (lf 2885804043) (lf 2885804043)) (node (lf 136901614297257) (lf 882808885621522440) (lf 136901614297257) (lf 136901614297257)) (node (lf 1876163) (lf 1044956066809086040) (lf 1876163) (lf 1876163)) (lf 3227941)) (node (node (lf 14698127515) (lf 7896161321232462676012) (lf 14698127515) (lf 14698127515)) (node (lf 516151) (lf 8560172037099036901396) (lf 516151) (lf 516151)) (lf 16040960235) (lf 3342691)) (node (node (lf 100616656707719) (lf 8855392024062220468288) (lf 100616656707719) (lf 100616656707719)) (node (lf 16040714439) (lf 9002902910864219226148) (lf 16040714439) (lf 16040714439)) (lf 66528306044981) (lf 117660831105076)) (node (node (lf 7583670313) (lf 1062972120760156228) (lf 7583670313) (lf 7583670313)) (node (lf 104576584825608357357895706) (lf 8560136028093227171896) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 16846250171) (lf 8043555121041219354652))) (node (node (node (lf 1204243) (lf 837764092583641132) (lf 1204243) (lf 1204243)) (node (lf 138001394393243) (lf 1062958370958917640) (lf 138001394393243) (lf 138001394393243)) (lf 7315693637) (lf 3162419)) (node (node (lf 12684861595) (lf 9298167914032467279916) (lf 12684861595) (lf 12684861595)) (node (lf 5704884293) (lf 8707854076080038838292) (lf 5704884293) (lf 5704884293)) (lf 110016824868412175078228012) (lf 3449251)) (node (node (lf 3825541129) (lf 1117012562409111628) (lf 3825541129) (lf 3825541129)) (node (lf 1744981) (lf 7231970444888118886438) (lf 1744981) (lf 1744981)) (lf 1135043461982748884) (lf 107215269232704)) (node (node (lf 64325255864371) (lf 882786895388639240) (lf 64325255864371) (lf 64325255864371)) (node (lf 68725718605909) (lf 891816086218522684) (lf 68725718605909) (lf 68725718605909)) (lf 139105067049149) (lf 864776895462899740)))) (node (node (node (node (lf 1597575) (lf 7600833269868454576168) (lf 1597575) (lf 1597575)) (node (lf 93696104730989123407855654) (lf 1098968476816801800) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 123709890928797) (lf 8707773037675025088580) (lf 123709890928797) (lf 123709890928797)) (lf 1958111)) (node (node (lf 954848892909928580) (lf 7822257251347178405932) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 35738221977645) (lf 6936714443421567451156) (lf 35738221977645) (lf 35738221977645)) (lf 15638257863) (lf 3260741)) (node (node (lf 303139) (lf 1117005965339246644) (lf 303139) (lf 303139)) (node (lf 7047012421) (lf 801730899531415588) (lf 7047012421) (lf 7047012421)) (lf 16040943823) (lf 963877533110681628)) (node (node (lf 102815948431499) (lf 1004418175557320724) (lf 102815948431499) (lf 102815948431499)) (node (lf 121510330671253) (lf 882798991359115306) (lf 121510330671253) (lf 121510330671253)) (lf 66528306077753) (lf 981901280086278228))) (node (node (node (lf 13221798021) (lf 8855256902879259574312) (lf 13221798021) (lf 13221798021)) (node (lf 31339772813353) (lf 891810587452260360) (lf 31339772813353) (lf 31339772813353)) (node (lf 1827023) (lf 990900775847395398) (lf 1827023) (lf 1827023)) (lf 3350935)) (node (node (lf 12349259924) (lf 963864884029259820) (lf 12349259924) (lf 12349259924)) (node (lf 106115557073053) (lf 6936804515414115024916) (lf 106115557073053) (lf 106115557073053)) (lf 132506789388457) (lf 3473755)) (node (node (lf 125905424130181) (lf 8043645209526441345082) (lf 125905424130181) (lf 125905424130181)) (node (lf 51132458688581) (lf 8707709969688055742500) (lf 51132458688581) (lf 51132458688581)) (lf 16846332147) (lf 107213927055404)) (node (node (lf 130304812884139) (lf 1004413779524010034) (lf 130304812884139) (lf 130304812884139)) (node (lf 9076798001593970114710) (lf 8560172053591711318066) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 136905574121656) (lf 756690502795198492))) (node (node (node (lf 1663115) (lf 1134999473396219944) (lf 1663115) (lf 1663115)) (node (lf 16711688377) (lf 990895278289027080) (lf 16711688377) (lf 16711688377)) (lf 1892547) (lf 3162407)) (node (node (lf 14698111115) (lf 9298113870836938735660) (lf 14698111115) (lf 14698111115)) (node (lf 12953551032) (lf 8560181044298291658772) (lf 12953551032) (lf 12953551032)) (lf 16846250155) (lf 3342701)) (node (node (lf 8486322021408760414342) (lf 9298239982621621616704) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1974497) (lf 8707773020082839044132) (lf 1974497) (lf 1974497)) (lf 112434676543674628493180980) (lf 136350381572148)) (node (node (lf 167133283975208) (lf 122609103208522) (lf 167133283975208) (lf 167133283975208)) (node (lf 138003407855771) (lf 891813887195267128) (lf 138003407855771) (lf 138003407855771)) (lf 68727732084797) (lf 9297933718055750565916))) (node (node (node (lf 10403094675) (lf 954857684640104492) (lf 10403094675) (lf 10403094675)) (node (lf 846779546229620890) (lf 1044946171204288520) (lf 846779546229620890) (lf 846779546229620890)) (lf 6778560549) (lf 3359031)) (node (node (lf 14832345237) (lf 1116992771199516724) (lf 14832345237) (lf 14832345237)) (node (lf 125908377182341) (lf 6789149506826970382372) (lf 125908377182341) (lf 125908377182341)) (lf 139104127639725) (lf 3219847)) (node (node (lf 128104447402149) (lf 1135030259721961548) (lf 128104447402149) (lf 128104447402149)) (node (lf 51132995625029) (lf 891803991590617126) (lf 51132995625029) (lf 51132995625029)) (lf 8121147479) (lf 981891934036115520)) (node (node (lf 29140480991253) (lf 1044916484389896200) (lf 29140480991253) (lf 29140480991253)) (node (lf 68725718605853) (lf 8707773033276978577468) (lf 68725718605853) (lf 68725718605853)) (lf 139104127525053) (lf 963856087936237596))))) (node (node (node (node (node (lf 155653) (lf 1134992876326453276) (lf 155653) (lf 155653)) (node (lf 31339638464533) (lf 801730896981164040) (lf 31339638464533) (lf 31339638464533)) (node (lf 68725987057693) (lf 8707854098070271393852) (lf 68725987057693) (lf 68725987057693)) (lf 1139544861982818492)) (node (node (lf 12013756563) (lf 1116987273641361452) (lf 12013756563) (lf 12013756563)) (node (lf 1548349) (lf 120952453791752) (lf 1548349) (lf 1548349)) (lf 16443613413) (lf 3440955)) (node (node (lf 270351) (lf 1135009369000722484) (lf 270351) (lf 270351)) (node (lf 1630279) (lf 8560036937906308562980) (lf 1630279) (lf 1630279)) (lf 1135039063399416036) (lf 3473789)) (node (node (lf 127554691580068) (lf 122608700391432) (lf 127554691580068) (lf 127554691580068)) (node (lf 51133264076869) (lf 9003074048749571244070) (lf 51133264076869) (lf 51133264076869)) (lf 16712130791) (lf 116561319460940))) (node (node (node (lf 1089541) (lf 8855211866882985787432) (lf 1089541) (lf 1089541)) (node (lf 101717107957911) (lf 1044926379994693640) (lf 101717107957911) (lf 101717107957911)) (node (lf 9298167940976811344028) (lf 990899676335767620) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 8658067521)) (node (node (lf 1499287) (lf 864785691555921964) (lf 1499287) (lf 1499287)) (node (lf 68723839311901) (lf 8707601874500905631764) (lf 68723839311901) (lf 68723839311901)) (lf 16577781927) (lf 3539277)) (node (node (lf 1368227) (lf 1008926169741606964) (lf 1368227) (lf 1368227)) (node (lf 7047159877) (lf 7231952429390097743908) (lf 7047159877) (lf 7047159877)) (lf 1974385) (lf 774711505823563816)) (node (node (lf 4094009387) (lf 1004410480049553444) (lf 4094009387) (lf 4094009387)) (node (lf 1098999269653364884) (lf 8560181056392919564330) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 113643749955258445950812216) (lf 1008923977362178134))) (node (node (node (lf 11208417415) (lf 7896071247040891846696) (lf 11208417415) (lf 11208417415)) (node (lf 35737953542185) (lf 1098976173398310920) (lf 35737953542185) (lf 35737953542185)) (node (lf 12987084341976450662432) (lf 9003056051943247773766) (lf 12987084341976450662432) (lf 12987084341976450662432)) (lf 3391773)) (node (node (lf 1946378251) (lf 1135001672419475500) (lf 1946378251) (lf 1946378251)) (node (lf 1135012671898730668) (lf 8560136008302017871892) (lf 1135012671898730668) (lf 1135012671898730668)) (lf 1080992019110461608) (lf 3440993)) (node (node (lf 1026915284114751620) (lf 1135009369000869946) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1495254456089550922) (lf 8117450188125295378468) (lf 1495254456089550922) (lf 1495254456089550922)) (lf 16846315731) (lf 1116987276527599660)) (node (node (lf 15906349229) (lf 1004418178241675324) (lf 15906349229) (lf 15906349229)) (node (lf 6510288981) (lf 8707773027779420438578) (lf 6510288981) (lf 6510288981)) (lf 16980599027) (lf 774704901304713244))) (node (node (node (lf 1417355) (lf 8855401018067335692328) (lf 1417355) (lf 1417355)) (node (lf 94905178124558541550665754) (lf 107758045659144) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1990851) (lf 3162411)) (node (node (lf 10478020867438799962132) (lf 9298122878036193493036) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 614467) (lf 945837291514511380) (lf 614467) (lf 614467)) (lf 68727060930637) (lf 3482023)) (node (node (lf 3825541159) (lf 1080980466318344268) (lf 3825541159) (lf 3825541159)) (node (lf 133605092925651) (lf 8707908128071660404772) (lf 133605092925651) (lf 133605092925651)) (lf 139104933028053) (lf 963877534855512118)) (node (node (lf 837769598262853778) (lf 1099000918718709842) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 9224371956382669815962) (lf 9003074058645175894072) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 68726792364093) (lf 1008892084880834588)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8265123215508996046876) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 64325524299813) (lf 891802890870751240) (lf 64325524299813) (lf 64325524299813)) (node (lf 123709890978005) (lf 891820484265033796) (lf 123709890978005) (lf 123709890978005)) (lf 974959)) (node (node (lf 46732801187861) (lf 7822239236948668891180) (lf 46732801187861) (lf 46732801187861)) (node (lf 68723839311931) (lf 1044956066809085960) (lf 68723839311931) (lf 68723839311931)) (lf 16443547813) (lf 3408193)) (node (node (lf 1269911) (lf 1116998268757737524) (lf 1269911) (lf 1269911)) (node (lf 127008023044231) (lf 7305676355290286866468) (lf 127008023044231) (lf 127008023044231)) (lf 1135037413930598572) (lf 3383707)) (node (node (lf 1400875) (lf 122610311200776) (lf 1400875) (lf 1400875)) (node (lf 64327135043605) (lf 7231970447087142141994) (lf 64327135043605) (lf 64327135043605)) (lf 16577880247) (lf 131954482479180))) (node (node (node (lf 4630683653) (lf 92364077432872) (lf 4630683653) (lf 4630683653)) (node (lf 135801968320663) (lf 882798990016725000) (lf 135801968320663) (lf 135801968320663)) (node (lf 794719) (lf 8707908145663846449220) (lf 794719) (lf 794719)) (lf 8657969249)) (node (node (lf 12282159239) (lf 8043645201829859950636) (lf 12282159239) (lf 12282159239)) (node (lf 68723570745373) (lf 6936777493816350752788) (lf 68723570745373) (lf 68723570745373)) (lf 66528037642281) (lf 3490127)) (node (node (lf 29140078370853) (lf 1117024657037197364) (lf 29140078370853) (lf 29140078370853)) (node (lf 1663051) (lf 8707691955289546227748) (lf 1663051) (lf 1663051)) (lf 16175194345) (lf 878307491728326696)) (node (node (lf 4094009381) (lf 122606553071652) (lf 4094009381) (lf 4094009381)) (node (lf 65426915254355) (lf 1062942977796276266) (lf 65426915254355) (lf 65426915254355)) (lf 136905775554745) (lf 1008926176385433690))) (node (node (node (lf 2751537159) (lf 9298023796645367906344) (lf 2751537159) (lf 2751537159)) (node (lf 12953526455) (lf 990893079265738760) (lf 12953526455) (lf 12953526455)) (node (lf 1892581) (lf 9003074068540780544074) (lf 1892581) (lf 1892581)) (lf 3522845)) (node (node (lf 10537361555) (lf 8855364991469339918380) (lf 10537361555) (lf 10537361555)) (node (lf 1135012671898615964) (lf 7748515297854340235284) (lf 1135012671898615964) (lf 1135012671898615964)) (lf 7315742795) (lf 3539297)) (node (node (lf 12282306727) (lf 1080969471202000960) (lf 12282306727) (lf 12282306727)) (node (lf 12322920488879339913230) (lf 891802892078989348) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 68727329415221) (lf 107215269134388)) (node (node (lf 1949866) (lf 122608700555332) (lf 1949866) (lf 1949866)) (node (lf 51133398278219) (lf 9003056040948131495986) (lf 51133398278219) (lf 51133398278219)) (lf 16846315739) (lf 774704902915325980))) (node (node (node (lf 94568470102148) (lf 9150666016837537234984) (lf 94568470102148) (lf 94568470102148)) (node (lf 138001394393267) (lf 909835981346619400) (lf 138001394393267) (lf 138001394393267)) (lf 7047258181) (lf 3211569)) (node (node (lf 10478164998020239958036) (lf 9298140892434703007788) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 1663171) (lf 1044916484390453268) (lf 1663171) (lf 1663171)) (lf 110016824881924623630630956) (lf 3252619)) (node (node (lf 3825541157) (lf 1135024762163740748) (lf 3825541157) (lf 3825541157)) (node (lf 8043744303020015894674) (lf 6936804525309719674918) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 1135043461982863572) (lf 963877535123947578)) (node (node (lf 8929061901273685835922) (lf 738671705165299720) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 68725987057755) (lf 8560172059089269456956) (lf 68725987057755) (lf 68725987057755)) (lf 139105067245805) (lf 7084387479601361141788)))) (node (node (node (node (lf 1597573) (lf 6862963506918730334248) (lf 1597573) (lf 1597573)) (node (lf 1499191) (lf 990882084149297160) (lf 1499191) (lf 1499191)) (node (lf 121510733455517) (lf 7748542345840383574084) (lf 121510733455517) (lf 121510733455517)) (lf 2056415)) (node (node (lf 10537312389) (lf 9297978762848117375020) (lf 10537312389) (lf 10537312389)) (node (lf 33539064438813) (lf 1099005860212703240) (lf 33539064438813) (lf 33539064438813)) (lf 6912794663) (lf 3547567)) (node (node (lf 4362346525) (lf 123151745384500) (lf 4362346525) (lf 4362346525)) (node (lf 1035945575395639430) (lf 6936777502612443775012) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16175194347) (lf 878307490923020316)) (node (node (lf 12550774955) (lf 1004406080929234964) (lf 12550774955) (lf 12550774955)) (node (lf 117112149942421) (lf 9002857878166480322602) (lf 117112149942421) (lf 117112149942421)) (lf 2039929) (lf 1080977173353726030))) (node (node (node (lf 1613957) (lf 1080956277062271016) (lf 1613957) (lf 1613957)) (node (lf 1107986125593821334) (lf 1062942977795899400) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1843423) (lf 8560199086184591867974) (lf 1843423) (lf 1843423)) (lf 3219847)) (node (node (lf 12349259924) (lf 9298023798844391161900) (lf 12349259924) (lf 12349259924)) (node (lf 103916399599773) (lf 8560090972305744085012) (lf 103916399599773) (lf 103916399599773)) (lf 136905372803303) (lf 3490135)) (node (node (lf 88255274414891845003001860) (lf 1008906378532192310) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1053955576127045770) (lf 7453331372673524531236) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 7852679219) (lf 1008913530189774888)) (node (node (lf 103915460059301) (lf 122606687289382) (lf 103915460059301) (lf 103915460059301)) (node (lf 999917328870719638) (lf 8707709977384637136946) (lf 999917328870719638) (lf 999917328870719638)) (lf 1121531563521933496) (lf 1117015865977405536))) (node (node (node (lf 5033517067) (lf 1008898681950797864) (lf 5033517067) (lf 5033517067)) (node (lf 16711622839) (lf 891816085010481160) (lf 16711622839) (lf 16711622839)) (node (lf 1876131) (lf 1062977062656868440) (lf 1876131) (lf 1876131)) (lf 3260709)) (node (node (lf 12550627475) (lf 8265096202707324796972) (lf 12550627475) (lf 12550627475)) (node (lf 1581121) (lf 8707745989688981749780) (lf 1581121) (lf 1581121)) (lf 16846266603) (lf 3211625)) (node (node (lf 12282290311) (lf 8855401031261475225664) (lf 12282290311) (lf 12282290311)) (node (lf 1071978770998051014) (lf 909817290588504100) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 66528305913909) (lf 123158389325876)) (node (node (lf 7583834157) (lf 1004413780866187334) (lf 7583834157) (lf 7583834157)) (node (lf 121510733439179) (lf 8707709980683172020280) (lf 121510733439179) (lf 121510733439179)) (lf 16846119099) (lf 8264916049926136627228))) (node (node (node (lf 5570207763) (lf 864785690750517292) (lf 5570207763) (lf 5570207763)) (node (lf 102816351084699) (lf 1098987168514752520) (lf 102816351084699) (lf 102816351084699)) (lf 7315693605) (lf 3227955)) (node (node (lf 14832345243) (lf 9150666019036560490540) (lf 14832345243) (lf 14832345243)) (node (lf 5167947781) (lf 8707908119275567382548) (lf 5167947781) (lf 5167947781)) (lf 110016824881924623227781164) (lf 3506553)) (node (node (lf 7046897705) (lf 1135026961187029068) (lf 7046897705) (lf 7046897705)) (node (lf 48933972369477) (lf 7305793449980110340134) (lf 48933972369477) (lf 48933972369477)) (lf 2023543) (lf 927848738507571264)) (node (node (lf 33538661834789) (lf 891794094777597960) (lf 33538661834789) (lf 33538661834789)) (node (lf 51133398294557) (lf 8117459208518689669180) (lf 51133398294557) (lf 51133398294557)) (lf 139104664527069) (lf 9298023790048298139676)))) (node (node (node (node (lf 1204363) (lf 7822194198753371848744) (lf 1204363) (lf 1204363)) (node (lf 93696104730989123407855638) (lf 801731996492808200) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 139103322218653) (lf 945863679793578052) (lf 139103322218653) (lf 139103322218653)) (lf 137455464202462)) (node (node (lf 1237015) (lf 8043618180232095678508) (lf 1237015) (lf 1237015)) (node (lf 35738221977629) (lf 7231862348601457147924) (lf 35738221977629) (lf 35738221977629)) (lf 15638257831) (lf 3293509)) (node (node (lf 319523) (lf 1080980466318344244) (lf 319523) (lf 319523)) (node (lf 4765294601) (lf 8560090981101837107236) (lf 4765294601) (lf 4765294601)) (lf 1958123) (lf 981891931620196380)) (node (node (lf 12550758539) (lf 1099000914557960212) (lf 12550758539) (lf 12550758539)) (node (lf 134705007206549) (lf 8560172049193664806954) (lf 134705007206549) (lf 134705007206549)) (lf 66528305946681) (lf 1008922877850550356))) (node (node (node (lf 1105927) (lf 7084387486198430908456) (lf 1105927) (lf 1105927)) (node (lf 66524279136309) (lf 945853783786012680) (lf 66524279136309) (lf 66524279136309)) (node (lf 12987084341976450695256) (lf 1044943972181147718) (lf 12987084341976450695256) (lf 12987084341976450695256)) (lf 3211529)) (node (node (lf 1507478) (lf 981879282807177260) (lf 1507478) (lf 1507478)) (node (lf 139101174472877) (lf 8117396136133673811988) (lf 139101174472877) (lf 139101174472877)) (lf 136904835899561) (lf 3490139)) (node (node (lf 774711505958748292) (lf 8265006138411358617658) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 59928551710789) (lf 9002857874867945439268) (lf 59928551710789) (lf 59928551710789)) (lf 16443662547) (lf 1080958476085461027)) (node (node (lf 15906218155) (lf 1004418177570586674) (lf 15906218155) (lf 15906218155)) (node (lf 5973401685) (lf 9002893911361545863218) (lf 5973401685) (lf 5973401685)) (lf 2056315) (lf 7084306414808068325404))) (node (node (node (lf 11476885643) (lf 8855364989270316662824) (lf 11476885643) (lf 11476885643)) (node (lf 16711622825) (lf 1044938474622779400) (lf 16711622825) (lf 16711622825)) (lf 1892515) (lf 3211559)) (node (node (lf 14698373275) (lf 8043744281021662281772) (lf 14698373275) (lf 14698373275)) (node (lf 1581244) (lf 9002902902068126203924) (lf 1581244) (lf 1581244)) (lf 15772246187) (lf 3285391)) (node (node (lf 1384489) (lf 981897974504865868) (lf 1384489) (lf 1384489)) (node (lf 16107962574) (lf 1044925280483475492) (lf 16107962574) (lf 16107962574)) (lf 139104933028083) (lf 136347495456820)) (node (node (lf 1466419) (lf 1062972121162809418) (lf 1466419) (lf 1466419)) (node (lf 9224371956933029675210) (lf 8707755016679445807160) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 70926889558077) (lf 837755296490618908))) (node (node (node (lf 12013707411) (lf 963864884029063212) (lf 12013707411) (lf 12013707411)) (node (lf 1126003273486450858) (lf 1062960569982205960) (lf 1126003273486450858) (lf 1126003273486450858)) (lf 15906709733) (lf 3424567)) (node (node (lf 14832607389) (lf 864793387331960884) (lf 14832607389) (lf 14832607389)) (node (lf 125358554259650) (lf 6936723459416915230756) (lf 125358554259650) (lf 125358554259650)) (lf 139104396091621) (lf 3375485)) (node (node (lf 128105521160359) (lf 1135043453861691468) (lf 128105521160359) (lf 128105521160359)) (node (lf 51132995624981) (lf 8707755006783841157158) (lf 51132995624981) (lf 51132995624981)) (lf 8121147447) (lf 1008913531800387648)) (node (node (lf 64324987412517) (lf 1062930883167813640) (lf 64324987412517) (lf 64324987412517)) (node (lf 68725987057749) (lf 1044938474623008828) (lf 68725987057749) (lf 68725987057749)) (lf 1139548161054703836) (lf 981870486714155036))))) (node (node (node (node (node (lf 90119) (lf 8265096193911231774748) (lf 90119) (lf 90119)) (node (lf 64325255864357) (lf 828752495148040200) (lf 64325255864357) (lf 64325255864357)) (node (lf 51132995575837) (lf 8707908141265799938108) (lf 51132995575837) (lf 51132995575837)) (lf 1056891)) (node (node (lf 14161240211) (lf 1135001672419278892) (lf 14161240211) (lf 14161240211)) (node (lf 35738222026805) (lf 127550328864776) (lf 35738222026805) (lf 35738222026805)) (lf 15906676933) (lf 3506491)) (node (node (lf 221207) (lf 105558217064500) (lf 221207) (lf 221207)) (node (lf 5839118407) (lf 8707610890496253411364) (lf 5839118407) (lf 5839118407)) (lf 9298240007368016167084) (lf 3506557)) (node (node (lf 1044936279962468516) (lf 122608834625544) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 64327403610181) (lf 8707664936990316838954) (lf 64327403610181) (lf 64327403610181)) (lf 16712130775) (lf 117660831105100))) (node (node (node (lf 2483101701) (lf 9150359772062875484200) (lf 2483101701) (lf 2483101701)) (node (lf 101717107859607) (lf 1062940778772611080) (lf 101717107859607) (lf 101717107859607)) (node (lf 1135030266232520860) (lf 1044942872669519940) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 8658034801)) (node (node (lf 1761431) (lf 7600923344060025405484) (lf 1761431) (lf 1761431)) (node (lf 33538661785629) (lf 9002749779680795328532) (lf 33538661785629) (lf 33538661785629)) (lf 15503777959) (lf 3359055)) (node (node (lf 1400995) (lf 1117012562409111604) (lf 1400995) (lf 1400995)) (node (lf 5973254153) (lf 7305739405685070168100) (lf 5973254153) (lf 5973254153)) (lf 7584194665) (lf 774711499381112872)) (node (node (lf 7315234859) (lf 1004411579561197604) (lf 7315234859) (lf 7315234859)) (node (lf 1098995421161226388) (lf 8707755008982864412714) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 113643491687329514818043960) (lf 1080981571400237142))) (node (node (node (lf 13355901063) (lf 8043645199630836695080) (lf 13355901063) (lf 13355901063)) (node (lf 66524816023605) (lf 882806686598234120) (lf 66524816023605) (lf 66524816023605)) (node (lf 15101313244) (lf 1044946171204403274) (lf 15101313244) (lf 15101313244)) (lf 3440925)) (node (node (lf 3959660571) (lf 7822347323339725979692) (lf 3959660571) (lf 3959660571)) (node (lf 1135012671898730652) (lf 8707709960891962720276) (lf 1135012671898730652) (lf 1135012671898730652)) (lf 1117020816129425576) (lf 3473761)) (node (node (lf 1368103) (lf 954868679756578880) (lf 1368103) (lf 1368103)) (node (lf 1495254456089550916) (lf 8560172045895129923620) (lf 1495254456089550916) (lf 1495254456089550916)) (lf 16846315699) (lf 1116999921515298860)) (node (node (lf 1062952877763674276) (lf 122608163684412) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 66526963769429) (lf 1044932977064869938) (lf 66526963769429) (lf 66526963769429)) (lf 16980599019) (lf 6715389547731715719196))) (node (node (node (lf 1286277) (lf 9150548923247225389096) (lf 1286277) (lf 1286277)) (node (lf 94905178124558541550600218) (lf 1044942872669356040) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 1597603) (lf 3195179)) (node (node (lf 85837127663781805736280084) (lf 8265123224305089069100) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 680003) (lf 8117513229723985657876) (lf 680003) (lf 680003)) (lf 68727060930605) (lf 3506545)) (node (node (lf 2751782921) (lf 1135023662652096588) (lf 2751782921) (lf 2751782921)) (node (lf 133605361361107) (lf 9003056033251550101540) (lf 133605361361107) (lf 133605361361107)) (lf 136905641205973) (lf 1008913531129298998)) (node (node (lf 1089973376620322978) (lf 127558314950744) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1810525) (lf 7305793462074738245692) (lf 1810525) (lf 1810525)) (lf 114852675792889672658288700) (lf 1116978477548339228)))) (node (node (node (node (lf 1106053) (lf 8855446047466539712540) (lf 1106053) (lf 1106053)) (node (lf 64325524299797) (lf 909817289648668680) (lf 64325524299797) (lf 64325524299797)) (node (lf 139103322218715) (lf 8560181070686570725444) (lf 139103322218715) (lf 139103322218715)) (lf 115457138689183988937637950)) (node (node (lf 10182981046450943836164) (lf 8264961094718503436332) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 33539064504365) (lf 1062970465587003400) (lf 33539064504365) (lf 33539064504365)) (lf 15369543845) (lf 3440961)) (node (node (lf 1826971) (lf 1135012667535654964) (lf 1826971) (lf 1826971)) (node (lf 1035945575865442498) (lf 765702102512386084) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 1135039063399366828) (lf 3408255)) (node (node (lf 10994736881380184383522) (lf 127558314950664) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 134705007206611) (lf 7305757423382114566186) (lf 134705007206611) (lf 134705007206611)) (lf 16577781943) (lf 136352529055820))) (node (node (node (lf 4630814725) (lf 927833887449972776) (lf 4630814725) (lf 4630814725)) (node (lf 1107986675685277862) (lf 891806189405683720) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 778331) (lf 9003056050843736145988) (lf 778331) (lf 778331)) (lf 8657969217)) (node (node (lf 14429642887) (lf 8265006130714777223212) (lf 14429642887) (lf 14429642887)) (node (lf 106115557187757) (lf 7231925398996240449556) (lf 106115557187757) (lf 106115557187757)) (lf 7584161833) (lf 3162451)) (node (node (lf 88253503491431971867082756) (lf 1135039055815114804) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 50033081294923) (lf 9002839860469435924516) (lf 50033081294923) (lf 50033081294923)) (lf 16175177961) (lf 107213658619944)) (node (node (lf 7315234853) (lf 1004423674189283364) (lf 7315234853) (lf 7315234853)) (node (lf 103367511432038939215052822) (lf 8707908131370195288106) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 136905775456441) (lf 1080983770423492698))) (node (node (node (lf 2751537157) (lf 954855485617045544) (lf 2751537157) (lf 2751537157)) (node (lf 136902151184567) (lf 1044936275599491080) (lf 136902151184567) (lf 136902151184567)) (node (lf 1925349) (lf 1062964968028831826) (lf 1925349) (lf 1925349)) (lf 3178789)) (node (node (lf 10537361547) (lf 9150512896649229615148) (lf 10537361547) (lf 10537361547)) (node (lf 532543) (lf 882786896731209748) (lf 532543) (lf 532543)) (lf 7315742763) (lf 3162467)) (node (node (lf 11342766215) (lf 1135012667535753280) (lf 11342766215) (lf 11342766215)) (node (lf 13893198023) (lf 8560181053094384680996) (lf 13893198023) (lf 13893198023)) (lf 68727597867093) (lf 13086851124)) (node (node (lf 1949862) (lf 1004423676336767044) (lf 1949862) (lf 1949862)) (node (lf 104575551798932480008470554) (lf 9003074055346641010738) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 16846315707) (lf 7600833263271384809500))) (node (node (node (lf 5301723147) (lf 9298239969427482083368) (lf 5301723147) (lf 5301723147)) (node (lf 103916399583387) (lf 108857557303304) (lf 103916399583387) (lf 103916399583387)) (lf 7047258149) (lf 3244337)) (node (node (lf 10537361557) (lf 8855446056262632734764) (lf 10537361557) (lf 10537361557)) (node (lf 1728707) (lf 1062930883168370708) (lf 1728707) (lf 1728707)) (lf 110016382146554406048989228) (lf 3375481)) (node (node (lf 2751766537) (lf 1008926169741606988) (lf 2751766537) (lf 2751766537)) (node (lf 8929188018558074372242) (lf 8117396146029278461990) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 1117027414004498644) (lf 1008913531397734458)) (node (node (lf 33538930286643) (lf 747678904554258440) (lf 33538930286643) (lf 33538930286643)) (node (lf 53332555816989) (lf 8707746011679214305340) (lf 53332555816989) (lf 53332555816989)) (lf 139105067245789) (lf 837755297698627612)))) (node (node (node (node (lf 1138823) (lf 7084324435803647606824) (lf 1138823) (lf 1138823)) (node (lf 31339772796967) (lf 1044925280483049480) (lf 31339772796967) (lf 31339772796967)) (node (lf 139103053766813) (lf 909834882774548548) (lf 139103053766813) (lf 139103053766813)) (lf 2023663)) (node (node (lf 14295474325) (lf 7084387488397454164012) (lf 14295474325) (lf 14295474325)) (node (lf 68723570860077) (lf 1099008059235991560) (lf 68723570860077) (lf 68723570860077)) (lf 16040927463) (lf 3195205)) (node (node (lf 6509830173) (lf 136347495530548) (lf 6509830173) (lf 6509830173)) (node (lf 8486466157489704943750) (lf 7231925407792333471780) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16175194343) (lf 107212853313564)) (node (node (lf 11611234443) (lf 1004410478975811604) (lf 11611234443) (lf 11611234443)) (node (lf 134704470319253) (lf 7305793452179133595690) (lf 134704470319253) (lf 134704470319253)) (lf 66528440393785) (lf 1135020368882270286))) (node (node (node (lf 11074183301) (lf 1116985074618105896) (lf 11074183301) (lf 11074183301)) (node (lf 1515577) (lf 1098971775351734280) (lf 1515577) (lf 1515577)) (node (lf 1827035) (lf 8707773038774536716358) (lf 1827035) (lf 1827035)) (lf 3285391)) (node (node (lf 1228948) (lf 927836086473424940) (lf 1228948) (lf 1228948)) (node (lf 139100906021037) (lf 8707664924895688933396) (lf 139100906021037) (lf 139100906021037)) (lf 132506789404841) (lf 3359067)) (node (node (lf 88255274414894044026257412) (lf 1135007169977614390) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1053962173196812426) (lf 846766895805202468) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 7718199347) (lf 1080971124227833896)) (node (node (lf 11611234469) (lf 1004418177033715754) (lf 11611234469) (lf 11611234469)) (node (lf 1108007568553951382) (lf 9002857882564526833714) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 136905708437688) (lf 1135030264486920288))) (node (node (node (lf 1269899) (lf 1080956277062467624) (lf 1269899) (lf 1269899)) (node (lf 12953526441) (lf 909830483788398600) (lf 12953526441) (lf 12953526441)) (node (lf 1925351) (lf 1099005860212703320) (lf 1925351) (lf 1925351)) (lf 3309861)) (node (node (lf 14698111123) (lf 8855392013067104190508) (lf 14698111123) (lf 14698111123)) (node (lf 4362575929) (lf 9002893894868871446548) (lf 4362575929) (lf 4362575929)) (lf 15906726091) (lf 3178861)) (node (node (lf 15503646887) (lf 9298167925027583557696) (lf 15503646887) (lf 15503646887)) (node (lf 1843407) (lf 8117477209723059650596) (lf 1843407) (lf 1843407)) (lf 68727329169461) (lf 131954482479156)) (node (node (lf 7583834153) (lf 122608834773062) (lf 7583834153) (lf 7583834153)) (node (lf 138003542139091) (lf 9002857885863061717048) (lf 138003542139091) (lf 138003542139091)) (lf 9298289549712696230074) (lf 8855211860285916020764))) (node (node (node (lf 5570453523) (lf 94563100688428) (lf 5570453523) (lf 5570453523)) (node (lf 138001260109979) (lf 111056580591624) (lf 138001260109979) (lf 138001260109979)) (lf 7852564549) (lf 3309875)) (node (node (lf 121508719730843) (lf 9298239971626505338924) (lf 121508719730843) (lf 121508719730843)) (node (lf 6778560517) (lf 9003056024455457079316) (lf 6778560517) (lf 6778560517)) (lf 139104396091627) (lf 3539321)) (node (node (lf 7046766601) (lf 1080987063388209228) (lf 7046766601) (lf 7046766601)) (node (lf 64327403610195) (lf 882796792335859750) (lf 64327403610195) (lf 64327403610195)) (lf 8121147507) (lf 954870336271843392)) (node (node (lf 33538661834773) (lf 909808493555515400) (lf 33538661834773) (lf 33538661834773)) (node (lf 68725718605901) (lf 8560181066288524214332) (lf 68725718605901) (lf 68725718605901)) (lf 139104664527037) (lf 927827290380402716)))) (node (node (node (node (lf 1597579) (lf 7895981175048344272936) (lf 1597579) (lf 1597579)) (node (lf 93696104730989123407757334) (lf 828753594659684360) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 139103053717661) (lf 8117513256112264724548) (lf 139103053717661) (lf 139103053717661)) (lf 8658067577)) (node (node (lf 5838921751) (lf 8264979109117012951084) (lf 5838921751) (lf 5838921751)) (node (lf 68723839311925) (lf 7305649324896429572116) (lf 68723839311925) (lf 68723839311925)) (lf 16040911047) (lf 3342661)) (node (node (lf 352291) (lf 1117009263874179124) (lf 352291) (lf 352291)) (node (lf 7047159879) (lf 8707664933691781955620) (lf 7047159879) (lf 7047159879)) (lf 16040911055) (lf 1008913529384468508)) (node (node (lf 8633913990596238000266) (lf 1004393987374891044) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 134704470204565) (lf 8707746001783609655338) (lf 134704470204565) (lf 134704470204565)) (lf 66527500640313) (lf 1080980471888609364))) (node (node (node (lf 2617319431) (lf 864783492532666408) (lf 2617319431) (lf 2617319431)) (node (lf 35737953558569) (lf 97862440861704) (lf 35737953558569) (lf 35737953558569)) (node (lf 12986944728738600517664) (lf 1062958370959065158) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3293449)) (node (node (lf 1507476) (lf 1008900880974053420) (lf 1507476) (lf 1507476)) (node (lf 139101174472861) (lf 7231970434992514236436) (lf 139101174472861) (lf 139101174472861)) (lf 136905372803241) (lf 3318163)) (node (node (lf 1026915284316102818) (lf 9298023806540972556346) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 59929625469003) (lf 7305793448880598712356) (lf 59929625469003) (lf 59929625469003)) (lf 16443662515) (lf 1080958479508570156)) (node (node (lf 12684992677) (lf 1099000916571226162) (lf 12684992677) (lf 12684992677)) (node (lf 6510288983) (lf 891810588660383794) (lf 6510288983) (lf 6510288983)) (lf 8389615707) (lf 756690504405811228))) (node (node (node (lf 13624369291) (lf 9150512894450206359592) (lf 13624369291) (lf 13624369291)) (node (lf 1116998273120780456) (lf 1062952873400696840) (lf 1116998273120780456) (lf 1116998273120780456)) (lf 1990891) (lf 3227943)) (node (node (lf 8043618171440365453450) (lf 8265105209906579554348) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1581240) (lf 8560199058696801173524) (lf 1581240) (lf 1581240)) (lf 1941613) (lf 3408241)) (node (node (lf 2751782949) (lf 1008919572671742028) (lf 2751782949) (lf 2751782949)) (node (lf 1728595) (lf 1062939679261392932) (lf 1728595) (lf 1728595)) (lf 136905641320661) (lf 136352529055796)) (node (node (lf 32439284441139) (lf 1099000918181838922) (lf 32439284441139) (lf 32439284441139)) (node (lf 8191345281055680184474) (lf 1062950674377670712) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 68727329366109) (lf 864776894657495068))) (node (node (node (lf 14161191059) (lf 981879282806980652) (lf 14161191059) (lf 14161191059)) (node (lf 1126003273486450842) (lf 1098989367538040840) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 16443580645) (lf 3506487)) (node (node (lf 990895282651873428) (lf 102259682132020) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 116561454579844) (lf 7231871364596804927524) (lf 116561454579844) (lf 116561454579844)) (lf 132507057823917) (lf 3391869)) (node (node (lf 128105521160357) (lf 8265123246295321624660) (lf 128105521160357) (lf 128105521160357)) (node (lf 64327135158341) (lf 909818390100131878) (lf 64327135158341) (lf 64327135158341)) (lf 7986896951) (lf 1080971125838446656)) (node (node (lf 64324987412501) (lf 1098959680723648520) (lf 64324987412501) (lf 64324987412501)) (node (lf 53332555767837) (lf 1062952873400926268) (lf 53332555767837) (lf 53332555767837)) (lf 1139548161054703804) (lf 1008892084881031196))))) (node (node (node (node (node (lf 155659) (lf 8043744272225569259548) (lf 155659) (lf 155659)) (node (lf 64325255864341) (lf 846766893925957640) (lf 64325255864341) (lf 64325255864341)) (node (lf 68725718556701) (lf 9003074060844199149628) (lf 68725718556701) (lf 68725718556701)) (lf 1056887)) (node (node (lf 14161436819) (lf 7084369473998944649260) (lf 14161436819) (lf 14161436819)) (node (lf 35738222026797) (lf 129749620555784) (lf 35738222026797) (lf 35738222026797)) (lf 15906676901) (lf 3350935)) (node (node (lf 221199) (lf 954868679756480564) (lf 221199) (lf 221199)) (node (lf 47834057990151) (lf 6936741473815424745508) (lf 47834057990151) (lf 47834057990151)) (lf 1080994218402152620) (lf 3539325)) (node (node (lf 127555698237606) (lf 122609103093768) (lf 127555698237606) (lf 127555698237606)) (node (lf 48933972254741) (lf 6936804527508742930474) (lf 48933972254741) (lf 48933972254741)) (lf 16712130743) (lf 119859854393420))) (node (node (node (lf 4630585349) (lf 9297933724652820332584) (lf 4630585349) (lf 4630585349)) (node (lf 135802102669479) (lf 1098969576328445960) (lf 135802102669479) (lf 135802102669479)) (node (lf 1135030266232471708) (lf 1062957271447437380) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 8658034785)) (node (node (lf 12282159251) (lf 7822284272944942678060) (lf 12282159251) (lf 12282159251)) (node (lf 68723570810925) (lf 8707610881700160389140) (lf 68723570810925) (lf 68723570810925)) (lf 1908841) (lf 3440975)) (node (node (lf 1466531) (lf 1117015860944044084) (lf 1466531) (lf 1466531)) (node (lf 7046995977) (lf 7453313358275015016484) (lf 7046995977) (lf 7046995977)) (lf 13577380161132323242088) (lf 878296496611885096)) (node (node (lf 59926403964965) (lf 1004413778584485924) (lf 59926403964965) (lf 59926403964965)) (node (lf 1098999269653250196) (lf 9002902914162754109482) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 113643749955258445145505848) (lf 1117010368419266646))) (node (node (node (lf 13356032135) (lf 8855301938875533361192) (lf 13356032135) (lf 13356032135)) (node (lf 66524279119913) (lf 909828284765110280) (lf 66524279119913) (lf 66524279119913)) (node (lf 876645) (lf 8707854105766852788298) (lf 876645) (lf 876645)) (lf 3473693)) (node (node (lf 6107144219) (lf 7896134299634698403884) (lf 6107144219) (lf 6107144219)) (node (lf 9298023808194401632412) (lf 9002857866071852417044) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 1117024664621465768) (lf 3490145)) (node (node (lf 10847144904496058220550) (lf 981890277923455040) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 61028197556295) (lf 8707745998485074772004) (lf 61028197556295) (lf 61028197556295)) (lf 16309182643) (lf 1135014320024813612)) (node (node (lf 16040419495) (lf 1004411581708681284) (lf 16040419495) (lf 16040419495)) (node (lf 8120901717) (lf 1098976173398622258) (lf 8120901717) (lf 8120901717)) (lf 16980599003) (lf 6862963500321660567580))) (node (node (node (lf 1417349) (lf 8855419032465845207080) (lf 1417349) (lf 1417349)) (node (lf 103916399648939) (lf 1062957271447273480) (lf 103916399648939) (lf 103916399648939)) (lf 8929278100447367282850) (lf 3244331)) (node (node (lf 10478164998020239958042) (lf 8855419034664868462636) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1614019) (lf 8707809040083765051412) (lf 1614019) (lf 1614019)) (lf 62129722466349) (lf 3178869)) (node (node (lf 7046766631) (lf 981902372551442508) (lf 7046766631) (lf 7046766631)) (node (lf 133605361377491) (lf 9003074047650059616292) (lf 133605361377491) (lf 133605361377491)) (lf 139104664461525) (lf 878307492936286266)) (node (node (lf 1089971177395601554) (lf 1062977062656868415) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 53332555817045) (lf 7748515319844572790844) (lf 53332555817045) (lf 53332555817045)) (lf 114852675792889672121417788) (lf 1134992876326256668)))) (node (node (node (node (lf 1138821) (lf 774711498374479912) (lf 1138821) (lf 1138821)) (node (lf 64324987297813) (lf 945846087204503560) (lf 64324987297813) (lf 64324987297813)) (node (lf 123709890977949) (lf 8707755023276515573828) (lf 123709890977949) (lf 123709890977949)) (lf 2056439)) (node (node (lf 10537312403) (lf 8855256905078282829868) (lf 10537312403) (lf 10537312403)) (node (lf 33539064504349) (lf 1098999263142838280) (lf 33539064504349) (lf 33539064504349)) (lf 9003074085041038983332) (lf 3506497)) (node (node (lf 1826967) (lf 116553870311476) (lf 1826967) (lf 1826967)) (node (lf 963883583311200390) (lf 8560054952304818077732) (lf 963883583311200390) (lf 963883583311200390)) (lf 1957999) (lf 3473791)) (node (node (lf 10994736873683535806474) (lf 1004392886789505044) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 121510330785941) (lf 8560136020396645777450) (lf 121510330785941) (lf 121510330785941)) (lf 16577650871) (lf 954876383787122766))) (node (node (node (lf 1220741) (lf 954855485616848936) (lf 1220741) (lf 1220741)) (node (lf 1107986675685277846) (lf 93464394285064) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 778327) (lf 909835982286176326) (lf 778327) (lf 778327)) (lf 8657838145)) (node (node (lf 14429905047) (lf 8855301941074556616748) (lf 14429905047) (lf 14429905047)) (node (lf 106115557187741) (lf 7305712375291212873748) (lf 106115557187741) (lf 106115557187741)) (lf 8121032745) (lf 3359063)) (node (node (lf 88255274414894044227608610) (lf 1135043453861691444) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1053962173398212802) (lf 7231970443788607258660) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 132507124990184) (lf 927848736896958504)) (node (node (lf 7315365933) (lf 1062972118612672548) (lf 7315365933) (lf 7315365933)) (node (lf 135804116164807) (lf 9003074050948594499626) (lf 135804116164807) (lf 135804116164807)) (lf 136905641238713) (lf 1135026965952036954))) (node (node (node (lf 1188972292462395396) (lf 963862685006004264) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 12416639145) (lf 1062950674377408520) (lf 12416639145) (lf 12416639145)) (node (lf 1990885) (lf 1098993765584666706) (lf 1990885) (lf 1990885)) (lf 3195173)) (node (node (lf 12550643867) (lf 9298086849239174463532) (lf 12550643867) (lf 12550643867)) (node (lf 516155) (lf 8117450179329202356244) (lf 516155) (lf 516155)) (lf 7181262891) (lf 3195235)) (node (node (lf 15503532199) (lf 8855365002464456196160) (lf 15503532199) (lf 15503532199)) (node (lf 16040714443) (lf 8707755005684329529380) (lf 16040714443) (lf 16040714443)) (lf 68727597867061) (lf 113262784528436)) (node (node (lf 4362444841) (lf 1044957722250641476) (lf 4362444841) (lf 4362444841)) (node (lf 104576584825608357357961242) (lf 7231970454783723536440) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 16846250203) (lf 7895981168451274506268))) (node (node (node (lf 5301723143) (lf 819749693805723692) (lf 5301723143) (lf 5301723143)) (node (lf 138001394393259) (lf 1044943972181000200) (lf 138001394393259) (lf 138001394393259)) (lf 7852630117) (lf 3326257)) (node (node (lf 121506572230805) (lf 9150593961442522431532) (lf 121506572230805) (lf 121506572230805)) (node (lf 1613893) (lf 1098959680724205588) (lf 1613893) (lf 1613893)) (lf 110016824881924623630434348) (lf 3424633)) (node (node (lf 7046766629) (lf 1080983764853276748) (lf 7046766629) (lf 7046766629)) (node (lf 8929206034056095482002) (lf 8707691956389057855526) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 1135041812513980628) (lf 105564055633984)) (node (node (lf 31339638579237) (lf 801722100888010760) (lf 31339638579237) (lf 31339638579237)) (node (lf 51133398294605) (lf 9002893916859104002108) (lf 51133398294605) (lf 51133398294605)) (lf 139105067180221) (lf 9297996768450533867548)))) (node (node (node (node (lf 1204359) (lf 774711499985092648) (lf 1204359) (lf 1204359)) (node (lf 93694038668630720082395158) (lf 1062939679260966920) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 139103322218709) (lf 8117477227315245695044) (lf 139103322218709) (lf 139103322218709)) (lf 2023647)) (node (node (lf 14295408773) (lf 837764093791649836) (lf 14295408773) (lf 14295408773)) (node (lf 68723570860061) (lf 6567779561946705330196) (lf 68723570860061) (lf 68723570860061)) (lf 16577798375) (lf 3227973)) (node (node (lf 6510092321) (lf 138546787221556) (lf 6510092321) (lf 6510092321)) (node (lf 5973270597) (lf 7305712384087305895972) (lf 5973270597) (lf 5973270597)) (lf 1974511) (lf 954870333855924252)) (node (node (lf 15772000427) (lf 1004413777510744084) (lf 15772000427) (lf 15772000427)) (node (lf 134705007206597) (lf 7453367404769078444074) (lf 134705007206597) (lf 134705007206597)) (lf 66528306077785) (lf 963886881576763476))) (node (node (node (lf 13221666949) (lf 1134999473396023336) (lf 13221666949) (lf 13221666949)) (node (lf 35737953558581) (lf 882803388063301640) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827031) (lf 945864779305205830) (lf 1827031) (lf 1827031)) (lf 3293443)) (node (node (lf 12349259924) (lf 954857684640301100) (lf 12349259924) (lf 12349259924)) (node (lf 139100906021021) (lf 9002812830075578630164) (lf 139100906021021) (lf 139100906021021)) (lf 136905372803301) (lf 3391835)) (node (node (lf 125905692598437) (lf 7822284280641524072506) (lf 125905692598437) (lf 125905692598437)) (node (lf 8634058124478159274122) (lf 8560136017098110894116) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16577896691) (lf 878307491996762156)) (node (node (lf 12684992683) (lf 1004406082942500914) (lf 12684992683) (lf 12684992683)) (node (lf 1108007568553853078) (lf 882803389405626418) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 136905708339384) (lf 6346436651858344083484))) (node (node (node (lf 1400971) (lf 1116985074618302504) (lf 1400971) (lf 1400971)) (node (lf 136902151184553) (lf 103359999082504) (lf 136902151184553) (lf 136902151184553)) (node (lf 1990887) (lf 9003074085033454960744) (lf 1990887) (lf 1990887)) (lf 3326245)) (node (node (lf 12550627467) (lf 9150539918246993887276) (lf 12550627467) (lf 12550627467)) (node (lf 96718788228421268288241696) (lf 891794095985967124) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 15906726059) (lf 3244397)) (node (node (lf 127005875298439) (lf 9150666030031676768320) (lf 127005875298439) (lf 127005875298439)) (node (lf 1974479) (lf 8560199067492894195748) (lf 1974479) (lf 1974479)) (lf 112434528969722038816768052) (lf 136347495333923)) (node (node (lf 167130062749736) (lf 1004423676470984774) (lf 167130062749736) (lf 167130062749736)) (node (lf 138003542139035) (lf 882806687940509752) (lf 138003542139035) (lf 138003542139035)) (lf 2072701) (lf 9150359765465805717532))) (node (node (node (lf 10134659219) (lf 927836086473228332) (lf 10134659219) (lf 10134659219)) (node (lf 138001260044443) (lf 990902974870536200) (lf 138001260044443) (lf 138001260044443)) (lf 7852564517) (lf 3424565)) (node (node (lf 12684861589) (lf 9298276000423524368428) (lf 12684861589) (lf 12684861589)) (node (lf 97926681115943859833552900) (lf 9003074038853966594068) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 132507057873069) (lf 3187075)) (node (node (lf 101716168335525) (lf 1117015860944044108) (lf 101716168335525) (lf 101716168335525)) (node (lf 48933972369429) (lf 8707745999584586399782) (lf 48933972369429) (lf 48933972369429)) (lf 8121147495) (lf 963877535526600768)) (node (node (lf 64325524299827) (lf 81369766199304) (lf 64325524299827) (lf 64325524299827)) (node (lf 51133398229021) (lf 8707755018878469062716) (lf 51133398229021) (lf 51133398229021)) (lf 139104664395965) (lf 954848888547278876)))) (node (node (node (node (lf 1597587) (lf 8043555127638289121320) (lf 1597587) (lf 1597587)) (node (lf 93696104730988573316399126) (lf 882796790993436680) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1135030266232520916) (lf 8707809066472044118084) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 8658067569)) (node (node (lf 1237139) (lf 8855274919476792344620) (lf 1237139) (lf 1237139)) (node (lf 35738221912093) (lf 738671708655091732) (lf 35738221912093) (lf 35738221912093)) (lf 16040911015) (lf 3391821)) (node (node (lf 417827) (lf 1008923970718318644) (lf 417827) (lf 417827)) (node (lf 5973270537) (lf 9002812838871671652388) (lf 5973270537) (lf 5973270537)) (lf 1958119) (lf 1080971123422527516)) (node (node (lf 1417261) (lf 1004400584444756004) (lf 1417261) (lf 1417261)) (node (lf 1098999269653364932) (lf 7453376411968333201450) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 113643749955258445950943320) (lf 1135023667417153620))) (node (node (node (lf 4764803079) (lf 7600923341861002149928) (lf 4764803079) (lf 4764803079)) (node (lf 66524816023607) (lf 1044932977064558600) (lf 66524816023607) (lf 66524816023607)) (node (lf 106390194929471084095537184) (lf 1098987168514900038) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3277077)) (node (node (lf 1269787) (lf 1080958476085723180) (lf 1269787) (lf 1269787)) (node (lf 139100905906333) (lf 7305757411287486660628) (lf 139100905906333) (lf 139100905906333)) (lf 1117024664621465828) (lf 3375457)) (node (node (lf 8412490009117514285188) (lf 981886979388571706) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 59929625468997) (lf 7453367401470543560740) (lf 59929625468997) (lf 59929625468997)) (lf 16577880275) (lf 1080958476085649452)) (node (node (lf 130304812884133) (lf 1004410481660166204) (lf 130304812884133) (lf 130304812884133)) (node (lf 66526963769431) (lf 8560181060790966075442) (lf 66526963769431) (lf 66526963769431)) (lf 8389615675) (lf 8264898035527627112476))) (node (node (node (lf 13624500363) (lf 8855392010868080934952) (lf 13624500363) (lf 13624500363)) (node (lf 1531963) (lf 891820483057057800) (lf 1531963) (lf 1531963)) (lf 1925315) (lf 3309863)) (node (node (lf 1286173) (lf 8855401020266358947884) (lf 1286173) (lf 1286173)) (node (lf 1597507) (lf 8707773011286746021908) (lf 1597507) (lf 1597507)) (lf 68726792478797) (lf 3441009)) (node (node (lf 22542605918217) (lf 981901273039798348) (lf 22542605918217) (lf 22542605918217)) (node (lf 102158438002440724053245970) (lf 1098968476817227812) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 139104664576213) (lf 878307492667850806)) (node (node (lf 92487031319405306755432466) (lf 122609640079442) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 9224371956933029675162) (lf 8707908139066776682552) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 68727329366077) (lf 85767007666204))) (node (node (node (lf 12013723795) (lf 1008900880973856812) (lf 12013723795) (lf 12013723795)) (node (lf 1126003273486385306) (lf 115454627168264) (lf 1126003273486385306) (lf 1126003273486385306)) (lf 15638241477) (lf 3359035)) (node (node (lf 270363) (lf 954865381221548084) (lf 270363) (lf 270363)) (node (lf 125357547602052) (lf 7453232293481722200100) (lf 125357547602052) (lf 125357547602052)) (lf 139104396091565) (lf 3416479)) (node (node (lf 101166412513444) (lf 9298276037806919712880) (lf 101166412513444) (lf 101166412513444)) (node (lf 46734814781461) (lf 1062940778773020710) (lf 46734814781461) (lf 46734814781461)) (lf 7986667575) (lf 1116999922857476160)) (node (node (lf 33538930286629) (lf 747687700647411720) (lf 33538930286629) (lf 33538930286629)) (node (lf 68725987057741) (lf 1098981670956761148) (lf 68725987057741) (lf 68725987057741)) (lf 1139548161054572732) (lf 1080949679992700956))))))
set_option maxRecDepth 524288 in
private def p21116 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x46c0a441478236051a10fc2d1043d08661688218842f0b4410b4133823204ca097c119025d04d608c813483bf047c0ef435f859a316216bc2cd05ad0bde17082f685cb0b941af43cd885a0f321e8c42d07a10d2621883488d231a4c34846498d921922355c6c90d551a1e36486ba8cdf1a1c33746578d0e195a005c6bd00151b8637186e08d531b8c35446778de219da358c6f10d611ba637f86fc8d6f1bfc35b469f8dfe1a7a340c6ff0d011b3e38586ce8d6b1c2c35a46af8e161aba352c70b0d4919fe385867e8cf31c2c33c46db8db61ba2336c6eb0cd919ae37c866a8d9b1bdc36646318dee18c2356c6f70d591836387860c8da31c3430646cf8e121832224c6cf08911b3636684488c6f1b44224400b8c6e002a318c6310015190e08a842b08821b0437f8643018a039437e85bf0bca1afc385867f03fa098e167826284cb0b3c13243cf885a0f3a1d6c42f07590d2e218834a887710ac21d443d885610f21c1c38707052b361738acc8713045c1c44cf185ce33c2669c43719a5330e0908cc2998b04846624ccd899e3332652c2eb194932a62a38ca8991b0b3c646413d824204f264cc2eb19310bfe17382fe992b10d464a4c71891a31c2631c48118c504ee090813a86a710e41a943db886a0f6a17ec2e705f90c06173830085f70b9c17d433785d60cda198c2eb06610cbe175832e8ae3049c2b8436985da0da20acc12302b10676092819c83c7049c0f141e7824e079a1b7c2ed06dd0dae176836a86270ba418943b9886e0ee21dbc437076d0ed621b83b483d7049c0f541e5824e07920f4c12703d10c56174831486230ba4188430d85d20c32187c2e9061d0cce1758332866b0bac19a43b1886e0ec21d9c43707650f8e21a83e287bf10d41ef43dd886a0f721f0c43507c110fe174843e8717094c1c54cf7890e33e2677c2ed19dd33860928ce088cb119467b4d198916050263dc43718f5320e0938c8298d300cc63444ef824613ba1cec0370739345e15689009a2b11f42b44d138dce155a688c3ff1229342e04d80a3014a342c47c449f82b2127c0e5444587f2100c4928927086a1112687c90b1a1b073c4414d0b924215fc10e4d09814a02d2359c6c90d6519ee378867a9a0f145c2974ae385b60972566c48506012b2e27a84fb08cd10fe02384a5062904fe0098451027d0e2e2c380a3045d0e26215862f087d0e0620b844486eb0e041ba8389070a2b2a1c0c38b07020df4566438b95c60e2c60d408785da021a682c1150d960394325c6930c95340e2e4827a888710ac2214d018936131267fc5150a26119a2cfc11507fa10ac3138cbb0b3e33f636186ef8de21bba65fc48d197d308656a8c2906ee3082043c547010d33ee17682e707490db627f85fc810f021c1b64cf98062070409f4cf788b200640ac4cf588661112679c10b016533c601c830099df10d421b836899db128c24f861a99d70ddc1bf8a6299d3172413e4ce785da0db231ec6bd0c793396051823099c7172413f4ce189b6017c0ce4cdf8c3a153c2f241438242122c0a14cdd8a3e146c2334cdb99b630941908c0a99b70c9c18d8c3a99b3183c2db4cd7944a059c5484cd58c3e1792669c0a50769334629c853d0501333e08580b4999b04740298190999704840de8cc2999311c417b469b8d7a1a6a663c10b01753316018813a998700c40a14cc1890617d42b44cbf807204fa49cc4a5127132f604580e499770f1421f4cb98dfa1bfc36e4cb7857a0b6a65ac62305ad32ce331864c9963170c30d4caf8b5a186a656c053031d32ae205840d11b119c637b86708283048401a81409953021c1b7421b85a2086a34ac63b0d29329e018813e994b01641984ca3886e02a401080cb022132863608c9f8dfe190a64ec0a50175170e2e285c308cd326e3e583ed117504fe090813e993301641994939824624e264bc24d05b932562e5836507bd324e34786c78d921b1a648c02f00ee0082647c0a3049602ea646c5c10192098a2e8c5d11917144c30d4c89886610642224c87886a174c30d4c858ac617fa641c547010e079a640c64f0c771be431d4c7f8b92186a34cc19f00d518fe36b86508c6b13b422486d50dee1b32046c6990c6a18fc04646978d2e1b5e37586d698fb163c057822e98f7163c05783b485ff00cc17f4c758a2e073209ec481027913ce1758c7489df126c0bd822500860562223c4f3088e13ba63cc0b1022131de265833d09e131d626d805f066531ce2e8827a80ef01e403b811098e311fc2428b6298df10e4290835298c3049c63046619276044231cc6390cc131b6090814098d7028c08846a18dc61a821cec2e70739198e37b8662972f029408846d3899a132c5cb46338c661b4a634c47f18c9319e246850c8cb71be432d4c6585ce0bfa631c47d08fe2d221cec489073a0c02332c65b0df2199232cc6f70cb119ce33986678dd6199a286c121028502a605480ad00411426286844d0a11029e05580a7004124ee050809f004124e60238158913b0abc16d457180f6079a2b5c571089e15aa44dc93905320a1444d889d07ce226249ccc6312720a3445583e7115924e649d83e71271318e4538937851a24da630c07b0a7a079a62fc0a30175317618c8327064629b2098c1190261316e02181108173028c05c4ae5805e02621c1c37307062b9262cc11705ad) (ReplayFast.packedGroup 6 0x24ba68dc2890b7e10242f382e51a710136495804b09ba1494271892f1a36013430086031802184423e81cd029e12fa026c04b07ca0fdc0264d3b925634cc48581d3110634ec03487e49a7724ac699890b03a6220c0ea8835124e045c48a862b080211043608c9f1a73012c3ae87590dd634de4808cf9032618440e4827f029a034c6874d3580ca328a699c04b05b534c606580cd004134be05283b69a5b033c6714d2b812a02da694c60f0c01349e2c4861a995b150430d470f806a1432385c68f0d8e110a375c0c50512039a04dc4030c421102026c6010b8e2492025c09b009601341ac8357124e2464375892f056e0afc480851718ea072c0a5818b19c203ec3858d270b761704656470b809a026c375892f0e16242c1ac8927122a0afc07d82b70a2e072c67081170c5e11041f4892501e21c3a693c8f905061b0c35f86b10cfe342c1328d25924202fc5cbc437172d1bae04d8359124e1c2c4858117122a0d5c02682830bae349444182c30dd6033c2dd85bd124a145c0e584f301f60f82692c0690099348e374868a9a43129c6834093927602ca047c093011e008204dc04d12561c2c04d475b8d620eb204dc90b03a601a4441404d8eb6249c04d804c9a3f00cc17e409b8136220c38581d31215347667a8d1b818a0f9420680e7124a190435a87569a2f05140c1475b8fca0454141870b121618bc48a840108821b043658c9f0d2203ac1af80890def08d405e469d8392073428d819c8caf195c34e409b8dee026c1ac892681371f9404d82b50576242c48a84010c5e1d6c4804cc9881a33d23abc5c1065a0f4237bc757124e1bdc3ab89270fca026c21982bb121624ac31682b512020314025875d0eb2044c141806700c606dc073893b0392327c0a6868b1a1e0b5c03b823501651d5e495809b056a240415d87e50eae242c316875b818a044c141875a8137012c04d8cc89a27174c1f1409b813624ac38586ad0589344627e84669a1f019c03180209a1b0d842134d0b877a32e6182857f013a0eb204dc7e5125e32e449389150806188408a804b0506138c22086c30d8219ec37485e70c1216ec2de85bf124a240421a80db03260a040e481db028a052c47c809b043d32e61ac8cb899f3064c0e54cb99256012c65c8cc98dfa0b2a65cc92f0fca1c2c162891500960a0c1aa89191842249406d85d30326072c0e482810a36052c6418c9907c53086271861f0812031c2de832d0bce30841e8470b80961bf612a82dc8c0b179c172c64b0e0d012e0258835122a0b943f282bd057e343a172c70b1972249c41a8283022a1004172890b0c5e11040b586cb0d220d7a172ccb9124e100408a804b0e160a0c15d82b11106240406280e70c82327c33f86c1088218140d08264809732e449382e51216045c4978621106a0a0c48a83ff08821b2c348869302d6012a04dc09b02211bae31083ff09d21b8e37e844085cb1c2c65c8927125e188414182dd122a0ffc17282b9055e220c48081a1035a16fc2f387050df61b1c33f844101fe0992172ccb9124e24bc1ff88350dd61c2c0ae816b0c420a0c3f2811508821b0c36082e50cf6327c374888305921b8c0d680e70bce041406385170c122494643821d044e23e265dc48505f532e61ac86ea996b121c6534cad924a322e06883e098b312941894c218d0e1c12381c5f5074d1bae49588350dd620d449584ad122a24bc271861f050607440ea888312160ae415687e51202102406285bf0bce1bec381867f0dc20994293818b0a1e072a509c53708cd1c2e025870b057a242c41a82bf1a19283e20d8cf4923b159c2fd470b8fca1c2c4938757123926b66498440923b1f943858927022a012c41a82830dd624ac48e8883039e242c15885171202072c062818b01ce190464f867f0d8209943028440923b012c3f2870b124e045414182bb056a242c480862f018a1d6e22086c1193e039a3abc40112291c3e2e383e08e1b1444182834a8e1720d4025804d0dd707540e8890b0576220a025c04b125e1bac37b804b8e16242c025883500d23432385c04b05721d743ac80f100ca03ec030893b198a26b4088404b8096242c16582c50e1620d2025c04b05b91c2e0ea892b0d5b064c33ac5170395111629081ca80971f94497804b121611141418113046a24bc31182d70d1e1b1c33a8441124d19d641a857d83aa01361ac892a80971f9449784450e121f943568927049608d4497862111f220d4141804b022a24bc310828308821b0464f804c85cb1b0464f8283055a240406280e6809b04545098a1107860ef448e8921014a02d4044839b071e0e6407280c105c9012e08a81650096013422082d10eb61d5c36186c10cf6327c68580b50112039408280c50182030c10b821d001615f433a81de8e1306f466246ad925e20d41418359125624540e88709110616fc68b42e59432283c504853105ca11d43568d128e130d641aa892b1232187c25684e30a22149c65c85e68dff025405a46fd8bce1be637486c08def0f9467a46f1890231b2222c3e508891bae68889268dc7074463a892a8d9319fc131449f8246127a2cfc3c50b3d1af61ba8c208d77189c65d438188660e022e2c5c519151a4e1668cb485c30b8466444cf899e32b2096c1190259063608e818c832304740c8418f823a063a220c42b08810876168821c8293)) (q (ReplayFast.packedGroup 6 0x375603b80988eb7163c3ad4497892a125c30d4dd382fe12040c34dd180ae072a3f2c4410fca0d2a6e7c45908a212fa6e6c045061d2f2e24e8310978310dc056811082a305441184af58b66122c56dc17114992abe55781fb03f22b6a557caaf041e2f02559caf51796083c5594af583f607e457a415f82be3206640804e98b733b462d81589b97043465681e8842307741084dc989b6017c20a83349b8f0aec16d45198a32119a6e2c06500c224ea09ac02d0269370e02b819c9b8318442fd409380ca01840494db5818e259e08a80e68dd7044c3754809841e07f44cf4807886e10d420083ed12cd1fe62198437086a1fe440383e9101133c62fa82ca887f36d4678843e936710dc21a853b06dd107e65d841e933b10dc21c899c887f10fc19489b2930332cc666443f886e10e44c2843f1301366e08e81a3099d0de61bc83391b350e561ca807c83cb08840f24cf1863a0c644e549e183ce0a02258c9db07962782224c449096105a62468cf0828f124401e8169028d269626b819c933b267421f89a4959b20041f68976936710dc21c89b3087e275201bc037159936fe219843507e60ff44b64dbd8a7a36ee03d81e89b7333f42d34db7849e02ea20fc613086610d420f842101f617f21c8c39119dd36d6087839d016935de2258d769b63244c3ef83ed1221195e1bc895e826b0bdc32b8134866f11741b74331886a10e46524301886a10e402f84db066d01be21a843906620cbc007844d060101b6036806f0c6135662458cc293cb10dc21a8ca8939f00b46ac82f692d710dc21a896707d625aa0a1c035028526366d68db11b66273c4c6832513c936ce24282fe9b6318642974daf821e02d26d6c43308720d6a6d5c5a919fa10ea696c5c11a5a1d726aec1170c5e16f41f5829d1aba348c2f24da9864e0c844e589d5061e0c34006844b18c901f621b843500f933be29d8cee80fb01f41b54ca985da32a265ac1bf1969369e243870e9b4b135419745d38ba6036c13f4697899611c434b4da384b20b726d0c1230242060262cc04718b1280e127823093df01040a349eb93de07ec0fe89ea93df27bc1078a029b3f12641884d9d8b8e0f6a6cdc3cb12bd366626b81b90a15365e26b85069b2b136c19a4d9381a20f8a6c8c3211695363e1908c3c9b1b08840ac43b3814a0eca02ec05d00be09fa1dcc58f077104d601681348333066406b82789b17051c0ec866d0cb9362601780991b0f006c035465b82ba04c2278c65b0c9d077e19d84cb09e1001e00381de9b0b19640a34d83899a13b234bc2f70d2e13b26bcc47b1af1360601e804e9aff05140bf4d7d825e18fe31f84ec9af703dc0354d798a5a12fa6bbc4550a1535d622a85029ae716640254d718a7601f41ca8ce69adf026415f856e9adb1acc1d64c81990204c2339c473026a18fc63b4397838a01aa001c489072e0bea000c0010006064433981de9ad7068c13088a09ad3121c0e08cc292070a244814005800a013a6b3c47d0ad92b9607c8ae49acb1f743ed828b0fcd358e24c83129ac304d42ab86db0ca5357e2458c6c9abb0a743494d5b851602742bf81dd046e086c34986790d11356632b81309aaf12f42974cad8a8a32b26aac57b03ba08ec10c45e78b7e179a6a9c48905fd35462af856719b9353e67e85a89a9b185429746f98d8e1a1c22080ff07a1026e1f585bd0c42045404d82a90df10f7e06d85d307bd352e2b185b49a9303142df826299c70ad46714d478b1a08ca6a2c2b905b5350e2bf809d0439350612b82dc9a7f227434e4d3d8806039a69dccdb150d34e633d86829a6f2ce40b68a5c9a67284c0354d2d8d021b42692ca9102da2d8a302c2970c0934761f58970949b29340ba816d16512936526816f140920d614b88349923015c0928c909a37015c0354be397c62f7c2cd8c5697c7165c2ce8be2877302bc1dc4085810a0204088480d89ce138c47b47d386a60d6a3dfc7bf0fa607444064ce989ca138c4604ca3801a00540354a13819e0442497c0cf04fd1d6604e875892570adc6964927819e33a2492c53d0ad9132606383f31979131e263844b099124860a981cc9233024404b802086c30d841da4915890615a2485c5210399136626c819c9203025407e48f9822a026a441c5bd0bcd190e32180e4906b138c30247e58d521b123aec1dd19191d6e05783b68df31be42f246e38c421b8a1eec2ed05d60f723acc57f04351a9e3ad86a68d6f022c07546438c921a12302c0c50b7e181407346338806190a224c63308911abe0a581c88cc303cc33046ad927602ea2bec6b70d81065e073804d8c921a3a025c04b0eba1d64026835906ae249c48c82db121618bc08b81971106073c41a8c75029a052c47c857d0fca01840328ca31242342c1de86af0d7e110a2bec04d00960b6c4858197110631d40e78835029623e41ac8927022e18bc1ab8919122a100414f84410d861b043588c9f1a163494073419780d201341ac892700960b6c48581170c5e0d5c48c89150eba1d643f2840108821afc33f86b50a2e1ab463a81cb1202062c0cb80c505121d5c13289250b7616fc21a892f09fe0db430d8ced1a0e11f4509404d9a66242c49581d3110601a43f281131a66242c49581d3110634ec2be8835122a0d5448c804b0eba1d6469b87e5121624ac0e988830c5a0a240268d1b1a3a) (q (ReplayFast.packedGroup 6 0x4e42cb81a3175a166654a8dc28b2f04e416d854b952a199201ac6110bfa017403d8451089a00d40d18cc516ce2c446e18521125a13ce0d18b1100ae184430c81d303a2379c16d80cf107a13cc425883f04fa2d6403285e1065a04445b0884501520f8c2098086806b017403d80350155112614e8880815731c40558b4683031b140b9c6e10a4d02ae50b832516b900d630885fd090200d462b8af3041a22042408df303aa02ac5c08165152102ae24081c712b22eb40f582db112a09845e4407b980a120459c405d894e017403d8525089206bc0d280ab09162c845838173038e06046f740ab80f6017422481a5035e149425386110c2a17f42d9854b16762c84583859902e602ac435454b834a06bc246854b1ba6071c51483271715152e25386150b6606940d7852505b2152c0b9884710d608fc2cc88391726028c0e382308a9706940d78525170e071c5b5816710d9112629284a70892122c2a58b210b3a165c0c0459d8916152c590882302ce2be42cbc1c715fe137c440454b8916129c0b981891045112629282d9115e129c30886150bfa16cc47a88f308920b542ef8de91659112629281f19102051e2a7824517a901ee03d8489091637e203dc14700ba0b6425386150b6601ec59c8b2b16ce068c0b982d50b322c4442480ab838e060203dc4a70c2a16cc03d81a3015607c4103c1c71ba507c65c48baf040235ca055c07b034618442fe82d9015637b40b9854b038e2e22055c6110bfa0b640e981d11bed01ee25386150b660b64228844f0c22301c5e9859902e60d3c09c804b03e2081c5d98ac500f636ec0f380ab0042035c0cd827e869f21ac0e98848828f017416c84a70c2a051c59c8b2b05aa16dc5ae859d1161051e16c84a70c2a122c2d981470b2e374c30885fd0cca0d3c224829d0e7d112630888850546071c49787c2869f18442fe887311660aa439d87c8828f129c30a848b0b6618442fe82d9028e0d3c224854b102a209416a8be317b91cfe14d87d90e77071c497466595fa199414e82851141199644a82911165165e6038bd30b3222c402582371122052c672454b82ce05cc5b744498916129c30a85b3028e18442fe81c704fe37d40b98175149d0d3e6f0828b09560754458428b902a209c1458812828f301c5e9859902e6209202ec4a7069e051c02e81af034a11245538b0688930d3c0a3805d091a04e454a81a5035e11342248dc3064e28a2224cdc31715017629284a700ba2c7422444df8c2224bc3ea82db053622ba224c8bf089a11242448aff165e0cec6fd8b328893129c30886150bfa37842cb405d8a4a1cec39f88bf02b611342348611091a122c0bb8de90bfa220447a84df08922a8c02e84690a4a22fc39f873b0c2217f447a84df08921994551444997de2dc42a5854f09221122551c33b064e29520a3c34f094e051c551848b1672068c5888aa7838e060a551c147069e129c2268aa31672123c0d18b111b862a9c0c14aa382722a54246844d1bd6068c6e18b9d064e28ca0a3c34f094e051c56f8aa3163b25640c14aa3828e129c0c18b39089e18440e38b1103ca2c741308b6910e218042b381f515462e0e07c8d8896d3098457e8d6b053a0b6c44a4aff91022bfc44f4adf869e051c2538183028e2d9c30885fd094e123c2278aa716722bf40fb820d163a36ec5514aa78c2200cc0e38b68828f122c0bb81391bd62a9c0a38a95889e184430c8e00828f18442fe844f15fa051c54a81f7041a29046dd89fa8ccb33840e44147889e11346e18dfb15be051c5d781f7041a2e146dd8aa8828f366c332814695bf312c0fb820d178636ec56f4aa78c2217f4227861917062a9c700cb6900ae01ac067827d1426088c6f8c07f03cd2da613f892f01ae01aa553cafd03ee08345b48dbb154d2bf6442887105160b6c439434f998a0d3c2928def02ce05d46ff8afd035e069457d81c7160d2bf65038df1091211344408aff113e256457e4aff850a372a57ecafd0676017457f4df18c2217f447a85df1431165e59d85b1166a165c4794def889a18446fe882310aa17f40d781a509122cbc583833b1b860174599434f998a37bc6628611069e37c42fe84891bf32d1c1938a169be333146fc8b38869f33143088df11c0217f42b084a910490176308834f00ba0cca700ccc51be62ce26ffc8bf039e0b6c4a54dfd904621b642a84e910d937ee1a78c989bf324b40e982db1bef212c15388289be7209c407829d1be537d64138df51026033c16d8de49beb0a2c6f9c2db102937ae2468dea9be3208c6f7c175142d37b643682a1108d25662278611038e36d413f82210106079a496c92d054e0a8416d8908925b24b414c82db12b137ae5f6832714b937a6308848b0bfa378e6f08de311e9379e0e982db10960aac3dd4035806a04ea6f2c8270f6e0a8c40a4de391020a7415488af113a1f526f0c8f5113e0a2c6e5c2db115d36fe2ef88f49b6b18440e3827a83d7113c22582211b1a005c0f5415f804a057a6bec4731af91a5e19d86969a7b045469e4633852218ca3abc0831b9504d623c81348d770fb46da41df88e2077a215c0c90ead054621586ba815702ac0a84d49880a36fa501c0a31405133e14b8d48823b0474267435f8c5e0d7a6efc1ab03422e3a6eec2cb019e0a026edca4d02d605cc50a4dd9899a063a6ebc3d30669) (ReplayFast.packedGroup 6 0x60c0a288af046a18440a681c701ae044c08b87d511da283c59540d78af622bc31488810506114416b868d0d1e19ec32482191aaa076c44f8281019e035c06d80d305961f5447380210992235417c8567091d058e244854b006a112c290870b02c611fc57e8b3f1b3e054c49c470b915e08d4141861911e6097431480a3022202fc07887d50582044c06d82d711ce1a3c32488bf07ee039a0b1c0350c2a094c0b185610b61058e228844f0c320b0c1658163142601944f3448989120b7401a854b09122b7c30a8b67097605fc57d870b029608ee11d8891046e22c25b3c48916c3114422580bd017600bc05089e701460562591c80f03aa21ca579cb2315e6281256fc18915be0b7430a8b5703aa21cc12385b70b312d5e30c8615102a203c12282370b3228342d9856101460b0c50982ca96ab099c6e14b53901a23025a1c6110c32316c5968158963b1f2c27187d889132c742448255166709642634b2d801a2c9a590cbcb061a00545e0869d04da072258ec48904aa152c01a84510896186458e8525142a2c845a28033164e044449d801500ae0724112c22502b1122624480350a962cb40f8c17b08fe14840f8800d1b3e2bf2596c47f08962ccc59f8afd95fa2cb4504831714152cb618f8b2c967f0724290830d1b3e005434e826d17812cce290861509de2c941db8afd158a282c596c32516792cae2278162923b247440d4489806a152c2258b1d0a4a28542448183164a2d3418f8b5a9653045c2ed4b2586a2011c1884489963a149450a8619164a122412e80a300660444593c05501e201aa244cb1d0a4a2854592848900b92c965a28b21864a2d6a58ecb63142e0ca45ae489796c6225c50b4b05860a34bc4544afd94222d0418d8b4a95f711fc591817f140a14840a68d9f15e70c6c5924adf965614945944ac595460754452830511512a8e55188188b3b18942ce492d925a080237ac6ed0dea19e4348821d02020b5a553c26d00b61a72551c3051039225e1908b4e8b2f184444b41398272113c2cb4a0d910e0754408423b847609144434a03910a138c43a49e9822a137a4f3c93b125f015c0e4492d89c622ca467c305075922862578822912f154c2a788d50bb223d2436c1170792176a424c881048a1bf4457473b84920b74457470b809621cc11f820710dd1996331811c8bc30c6c62043898712324c1af45db8c5e1c2c1af45d9882e17ea2a5c0350a96122c16e844f00621c242cbcdd30c22052c0e381630bf603ec160859700d5166645881d51049165e00d805513c1058e0e386110c320b0c16580cf02c604422a5ccc5089304e40bb81f188a2113430c81c91b86015c0358dc51425058e6f88280828f02141b740ab914a22ac451807b87ea0cb4623405d8c2a16c201ac61100ba00d4055807b035e06940f88b3716422c1c23e85fd038e051c6e981af034a2c1c0e38afb02c637ba0f8c1a5035e12045c781c71ba633120a3cdd30b3101ee02e803501560b64308814700f622bc0f882d5165211f42fe8dbf165907c616c88af0c222cdc23e85fd11ea112441184bb03e223ca224cb2105b222bc30a82490b6a23ca03dc0ab05b21134308859700f611f423f85fd089222cc16a8b230a42230c19d8c99164d137e1e48db90885112623e84e30bbe1124596407b8b2e02ac16c861116520b5403d88b30bfa15844588873048e062440a407b96520b5416c807a840f052c501414785b2184430a848b090217f42d98147115e23d4479820705aa177c5f04207891607c20a3c48b0c2a12042d982d90c22051c26f859511662214332829b0fb2081c49744df8916185424085b3028e0b642ef84e317c2112616a88a2828f120416c8bd1028e22cc47b82451109051e271848b19d2228c0a38874815702ac23e848b166e06bc2ec8dcb091611f459b8489168a184422488f50c02220457f84df05361f546e4854b117d17662ec82550bb202ac23e848b166e06bc2448b45089a37ec5ab833b1146060c43a8959050a225a2ecc0ab08fa122c59b81af09122d1416d844d1bf608042a5c33b16ad02ae30885fd0bb2176c12a86110bfa02ac2ec85db035e17842ef854b08fe12ec39d88f68e7f15ec2d3473b835e1484467844d1bf6230c1ad873b10920cec39f8a0c90932cfc5a0832d078e32ac475473f86760c945a9473b8e762d0c19e8b3e8e770cec19f8b548a9718442fe848f035e00cc2a545e196ca2864631832516bd176e0d78de305b606bc27985948bb302ac2cbc597166d166e00680451a6516660e984e503a20b6c425459788fe2cbc50383251669165641381d505b622ca279c4e30403228c0ea881682e716c447940ab998a05dc09c81c9089a166203dc4e3114500d602e807b015600d416c817316c62cac16a8201097613cc0d18207162113ce5958b671162166c5ae420180ba01ec055803502e62cac16a8b6705b218442fe8451089a08040d18b111b86071c582852102c613cc423420196562d9c10082d505b221ca0b9c2d90902315c5ef820105aa05cc43981a3040e2eb20b9cbdf05aa18542d98c5713ce27a416c86110bfa143c2cb81a3175a071c5c081631096212442385db0bb216540b9860c8b2f2f7c16a86150b6622c45f18c52815711f42458b62806b017403d80350b2e02aa2cec57b0a4e169c37786de8b2f18442fe844d0902)))) (q (q (ReplayFast.packedGroup 6 0xd4040816f03aa05b40ae816b025202a43e481d50a42229422680ab052e22546fd820109c6289453d81c7065a174c45540ab89e634da054c61f0a42114422686190a1e018403280cb0402326450684e30a4e1b7c33d8d43115202a408880f301a202aa075c035010205bc0b580eb079a22bc47681170c5e05441418b2b0bcf0b5c3ea868f0d8e1104245c61107ca0ff42fd856711a9054630885fd0c0215242b3856107ca235447983c51a9e05421e6c44d0c22075445685210c560d041418b2b0f9204541008c99080211043608c9f01d2259c35d80bf11560f841dbc4111646022c45343418c5618442fe86010a92159c2b083e5114e16641e28daa81d700d4040815d02d603ac45788ed11ea045c31780ff05060b5c34786c716560cae47c87d481ff18bc08b88f508a203fc3ea82a308060a2e4d682d681ff18bc08b88f50c32018403280cb1bfe223c1ff84410d861b2c33d86911a860d7c46f8de10152284a075c15d02de05ac22881d5115a22cc06087c90a1e18ac061c8f90d8a1b8457d40c18a422294315850f0c2a018403280cb0402283427183ff0a4e1b7c372867b0d8e1aac6a184411152040c05483b6810300d4226882301d60b7440a85211032020406082011932283c3db811301fe030c1418b23051617dc20684170d6e207c40d8d890c82191c063832d01161ad4350834115c20df41e6428b9646030c10087b701fe18442fd847d0ace2d5c40d8d8901162aea061c7b7102a18442fe8b230ace158414d881b1b12166404582451571030601a882301d60b7404085211032113c22686110c32209c06087b71bca030c16382011932308440f80db07c60f84042840b172e339a061c8230d9220540898521103218b4227844d0c2218641008c9909c630843028c03103e204c20580db07c6044404280a519cd030641382dd0a422054228844b0c32018403280cb0402138c061828b01e20302145c2dd00ca01840658a0d17a608dc59140c3902a114422582d50516284c054830d158a2f6a040c8150c5a208408b808101861edc3198b090d821b2c64f869106560a0c074835f04062c8a195c8150c2217f459185670536206c04580e881871144225861900c2019406580c301e20adc088830795be1a72061c4510896184430c860101e603060888adf13cd020629088191042205408b862d0e4a04a408c84690c22143c41380810f6e379420188f910721afc36080290d4a327c09886bb1a7a193440f8107017e030406187e5069218c4195830707c60f84686881c8103148440c8815022e18b4228844f089a184430c850f00c201941008c9909c60ffc22086c10d8a1a7c37083450686149c177832d094e207c24780d107c604441f08081071a02a467340eb904600d42268b1705a60b6c2f387b701d6209c1588dc308d2112c0e481d7156a19ac593864f004604c207fc61107ca101448e40eb901e0b4c411846901d604c4328866d03ad03ae36482db050608d40148259104a122c074c0e901fe03aa245c54f0c3e191432486ef0e0a337c2f4860909151b2620488168c6718441f283fd1239179e16d8283113a32dc07d80f71026209c40788170c66138c30f85bf07fe1b8c2f38af101fe1bec0fc86c8962f08d441188150c5a2c5c590828316560b2c3db811305ae1a3c36386491612208435b85f719e91ade6e085d90d6d2c262208b0907fa159c40d4b2b88a2112c30c80f100ca2ad44f3811096432c5c41188150c5a08d401a84510c222c843db811305360b5c347868b0c921ba41008b2b0b2a17f430085670d6f0f9435b881a9657138c20485e9041e03aa590c61900c2019449d811101da333a58bcb2310452c2622088f907ca37044134afb89e6149a065c619014e284c088869d0196054c01045978a92165a1dbc3b706952bde0fc8a3e876f0c0c1db4ab58c3208940884aa995262bec5134a019402083c0fc8baf16aa2f32500caf7155207ec6e18267156920e620188f9194203aa319ccf51041122e29285a0889318843194163808e14845e54139908e08fc41c403588920b742248163006a2c246e9813908962c94240847f038e280209cc189091604e2584c44916c12b7e02181589403280456f831b16112c366fc8b6292af336c517434f869e073c0e88956953b2d4454e81fd162d2c2e2058cf495bf2b7c5a34b09961606945a74adf834a2c22224cadf006a11245864b0f8c4e137a586c47f08962bf4580cb2509112b7e01a816308922b7c42484510c322c04088803313cd27fe4ff816714292b7e22581c715bd089602182249603112c2448afc90b31394273885895f718640f84af5942205945804af396ba06945864adf964a225e5008897034a2c3c1908b0a9403285c0d28a00943327ac50c45d98c221762553ca8518ba298a424caa703911cee5398a93063229a2385c0db01a20b22224c03508921c222a5ca8718a60c9c61344c999b62a12244c52116410be6290835a82c700d42a5848902c6112c17c818902fe12ec23f88f310922c9457942f99046112c17c88f30e7628140b28af918be2d0a17cc61505f211f42da42f98c2a2bd46ed42198c3a153c2d141f189de04420b1c4890a9600d40b186fd16661bf412c88f30496208c22584af142a05945a18b0282c7152c0b181f1006a152c244816304b623cc06bc24f111e) (ReplayFast.packedGroup 6 0x12ec23f847d02b600d42348619004a04c432686550ca2196431e869b0dae0eb41db83cd063e0c1c5ba43cd9b022dca1dbc31b064a0edc19d8c2e876f0c9418d88c105c230fc617854d03bd0546226802902f607246e1818b125e148423f815b08d218641db815114ce00b4098864d0cb20c1c1d68a70876f11340e48dc3125e148423f861905920eb62cd8d9e805304a40c1815b089a37ec2258b2508d214840e382170a4a00a401281310c9a198c1d68ba3063e2ea21d6c11d18660c7c6224029946229e408e86630c9a04c4011802d005229944fc82fd06b60e6467a4217889a37ec234821714e22a4418e8a86842f0094098864d0cc60eb408e8216875b31241908c3486830d0409842cf860e13c40994009899a0024275418f9b0a19320c6cbad173a0c645d24051946a0eb451540098cc610c408e818f031a002402882cf0b7e0d24354860d0aea15dc36643ad8a9a0b821c6c54d05ed0d7e54885e118550d06332864c860f124c4f741eb95d607e45e240ab82260a8c349408782120eb2040c035010206b40d0808702ba05b40a84087810e0b6c16e8035010206840d681ab089a112c30882f901560d54111800d006600bc5e581eb1b8609b413382b106820c1c4194341889a32641a0835f059227ec0fc8a4086bf20b43dc8837184220c41f0840b105e0b241788a66868311344158307940211f4126c2c9060e152a0f5c24d039102a618b8a70810f00d40408087039e07440f5408785f2020401a81a1035a06ac22580870682114430c80a8868309340e4848900ae01ac019832b85922a1c183ca71062e299a164c2c9181e0c7c61342c986360c9461e40ff96ee03fc512424d889605140e380e9164a054423f8217974a0c845d640878a42113430886191722370c02b821710b6326442a8bf9065a219c06d83e107c609f4088840b014a021a10bc521089a18440e9883f14ba326441e8bf9065a211406d83e1081e01ac5fe8033064a2fb20f5c12b1211054651981c7144903fe18d8b7a81d3112c065c1c7164a28cc5ce831b174902a60788dc50221020601a844b010205bc0ae816d01520b7416d80cb015603a4111800d001e00bc0a882b101fe1a720a8c881059203fc18340e981560b6c16e8129089a112c29080e90bae0ac46e18c9904460724006800f0022008c0178ab503d6056406e824d081a131c5458a7913f2349451f81f90ce503a629080ab05b60a0c16e844d08960b2464c8151042e088c006802f060e05646c6824d098e03a2183c1c913da099c0fc8a1a844701ac5938057156a072210bc521110a280c43b8875144a308455a80db10f9054629087cd163a1f2c5128a7b156a0cb406d87d0819702a416d828305ba032c4768151057a0ac43ea889f022a122c0628967193e1b04220862704b223ca0a8c0cb006a02040ae80a905ba23b444082db050605ac47a80ab0faa045447c88390d861b040fc867b193e34f41258105042d02ae16d844b0155032e05480cb089a0b6c1588dc305ba112c0e48ab5164e003407fc24b02b103ae09489eb13fa07e452140e995ee27e2065c081015200d40b6815d02de112c06082db05060b7422686110a1e148464c80eb01fe221447888c30c56045420084410d82327c35d80e701d223ac05f808b041e0f8c06588d9071a2aa207fc44d0a423264225861101fe109c212870b07c62ad41c7838d144a27b4513820f140503fe2268c990506032c07f88bd1192308447240ff880604545458a8d107211f4501820f151d03ae3e187bf0fb22c743e5862b07fe149c36e86e90bd2153c6d187d681971c2c1f040c185b602ae03080f105ba2ad469f40a9806a02040b6816b0252113405480ab0a4222fc64c8a4f149a291c23f833b148902ae05580a9006a02040b6816f02d611340ea8521114a0304507820119321f241e6840d11560cb452340c1806a02040b5816d015207544968a4e815702a401a808102de05ac05588af11da045c31780c102a20a0c06185e6818322bc0ae816b11ea03fc141835f0d1e1b1c195845108961864030806501e203ec08880cb117e2b7c1ff8b6c815705b40ae816f02d60754456862b01560a0c06080c30f92045410084010882292c3608c9f0d7603a41db88aa81871144225861900c2019407882b70222032c18340c188a222cc06082ca81570754315815d02de05ac228850f068222cc06080c30f9102a601a808102da113407580a90a42232c0558b2b0faa0b2c45f8c99110233d4206841711ce13cc46a40ab815222bc0758035010205bc30880ab0bfa1804440847d0ace106c46a8b830faa022c14d8ac2815702a404088af006a05740b586110c3223d405587d502260a8c349868d0d1e19ec3248dff08121bac073889f020a02fc13e811103b6088c10bc217111d02ae05480810a4200d40b6812908a2113430c806100ca37fc64c866100ca02ac54a8de0815734dc52a833d14b102a60758035010205b40ae816f089a075429088a501522cac3e480ab0402326459183cd081a105c45588a709e72e0c196808b13e90f3630885fb08fa159c4538405151502ae3e482830a42229422588b3058e08042718c211156036c55a8a24815302040ea8521114a03ac01a816f089a184405485950bfa18041008c99164611f42b3840d0836229c5c188ab0f92022c1968adc8153)) (q (ReplayFast.packedGroup 6 0xb7416d8b01194e092c11a82d30a1e18540eb84ad1a5e0f34145c28b11de0ef4470428b87920f0446e41d7904220640eb880f104a20441e48627051619a4337859d0af61cfc32c86d909be1bcc18381030d8e1aac2a78551069231dc21d441585ba092c11a82db1b46145c002851f0986105446a888111e6223c2a9859d078e15ec2cb86f30d8e167c4768cf50ad631522cfc3c70c4e167c21d87d507f632dc47a4415800a329c28f82db1602368c28b84c30a42185469782fb0bc216fc20a85e78bce0f041dd88d68bcf23441e388e08bc3206c4128aa30b3a0f1c61d45bf895a05b42d4cb4d06362d122d2c59d0aa6165a2d1c3b905da0d8c66e459d895222821e6c3cd0829166e09281230391165e2d486070b4915ae2fb856a8b2b1c8c3938cdc8aef0014283457595b6376a2a6ccdb14d903be30a830d0622334c684801717820e3c07780988a970c14620430386062c12279c3ff114511fe2a7862708fd13c61ff829d135a1a4a183c6270af6168c37986ed0d8e1aac33c8443020604041a583070439001628b800489771bcc182809d1ad9122e2bd84898c4e27a223fc43b0d861b0437786e90b46182466f441b88362bca065c09d019510c62de80c705cb179417280e4885b0cb42de842791061be438240cb860a15fc065441b834206b45d54415942205bc54243e182de057451143cd82da2d6a1dbc66b0c9d0e360ba816502da2c0a1a2c41519150b4621682d082a302bc119405182a203fc19080ea800b014400282f885170f241454139925e1a72002c2db02720012168c2d11a5905ce682844082a32acc0a8817316c903ae0758a18851712a42ce417383fa083c58d41398a1217e467a40e7942a07ec51f40cb8d4e0d2a061c40305460e22028c005090a121c23d848309ba185402880cb071a0be42848173039e215406187c1076e0a7c08981cf0c3218a41c0885f080a0d14351864b0d22039c09c82d68187114c308841b018505ce30a8823117e05cc25783810516235209cc0bf18d604e21c6c0cb00a20014242848708f6120c30a88af108e0be4284894b076e12bc1c0895105170bc4074cb4502da2992065c0510a420014242847b0906113422586190c2a032c0e4828b05f214244978dc301d216c40e981d50b3212a41c64385801a0c42145c05101960724290800508f6120c226844b0c3218541c281d105f214244978dc301d20a2c1dbc5b1069d0a2e242847b09520e041458840870b001423d84830c2a16c41c243ad85e230321c2c051019607242908005090a11ec226844b0c320be4284892f1b860e14074c59b0621030e06185fe8197071c002847b090618540b185b100a20014242847b09ba143c07481d303aa166425480cb104214241c6c3810516206a065c4a9022e032a074c051000a1214243847b05f214241c281d1069e20f4254838101d221021a2c2f1080a0d121c2c8150b3212b41c088a705170f1c264421785322ca20f2c62f05150146002848708f6060c0a68521179601440e3848505f2142467a85f915fa06ac0d08ddf171a0c744ab41818c56110a0a8cab3154103fe5578a9c81d30bc45cd81a116890146002848708f6060c0a581450312120c30a805105f214240a885b11102223c457823511e618a42bd86f5070223541e385530b450146002848708f6060c0a681890a421214241844f1796096c284835b01022bf467a84170bf201445c1895903ca03a402588cd11c20c1455740e989520f1c55988788103336c5534035864e0c8459e400588a600d40408005030207242268dc3125e04a40c1847f08fa06b40d080e90a4206ac0ad84690896186410b8849091204440588a0101fd085e23f8a5d17da0c6c1d68bf681970f240654181835a0684074817b038e0602074c129031205fc23f80e88303112c5198bad06422c945d240ff81fe0b245338a71005a0b3a06bc2730221032e31581810885014622984510c322e5c6848055005e023c6ea4029863a303a004c8e309c622e2002c4530102001412d80050052114c01a808111e6002406588ec801300a44798051000a114c040815b006a04a408c84690896143c1aa88cb0dfa076445786690cde19ac31486d90c9e04bc0988597005a077c0c18151164a071c10b800901ae28a20efc47d08fe29a2065c23502520f2437e88af022e2ca406584a703060546141895915fd032e1e4862708861b0c37782350b52082c440405188a602040ad8029006a11a401281310ca219b40ec4029800a114c01440058896114c01a8129010205fc5928189097611fc23e82dd02b611342348dfb038e052c0028051148a2984515823b023a32cc0974051838e112c5928469005a04c432686550ca2198c34d86d702a20c5c02880cb023a29ea028ca750676077c08e805111810546516811d14d500160ad80250262193432a86510cc618f434d86d7000a0544171cc09023a2e52002c15b06360b2417180051bb10b8e5cf8ba70676077c1c688c082a300fc0274029889a00d40408dfb005205ec23f847d02b6046423486190a4207244978dc302a20edc1d68385143e29845348a5f05c6132c18384930cb218e431b864d0a6604c451b802304ce2a521c2c02d0262193432a86590d360e1418b830714410e165368a7314d60e1419d82e0876f1134040817b0392370c49785211bf6) (q (ReplayFast.packedGroup 6 0x2fac1928a5a85f32fec5f4832714ad0b8e67a835a858f12741864223850a0a6c14e87ee824f14f40934197832e088c3d941978792065a111c3bd0f4d065e1e087a2809b044c14d83ad009a038a0b8c1130536065c1d640f380aa0442060c08304d2078a007c009001e0b4c0b880050a2e0b8c1a780050a2e00240e781d30a42216c28f835b01e60c341638862801f0be40b88009000a148428b851f0a3603cc1718ca7061a141c17f838505ba0b6c060824b04462d0c007869d0562147428c88590a8e217443282c9060a29c22a3c859059212a454845198a3221aa28ec38d19ae06b44ff451990c637f41e08d3a870b148428f830d000a05c428b82e300120d3c28c81d7108e253c4a981c7070914660e8883f108612a41828b4d035a31020ebc897034206b45d68ba5064228ca0c6c869077a21920b8c009000a145c17c81710a42147c28d80f3061a075c17f85071986071c44b81a1035a0632077c6151a5e33d424e80ee8a1f03b403544df85da0b9c1cf4127824e0e92264c3ff07d6244225dc0050211030628f80c0895f13942738916892b0694583443b88761df40e78734887707440e9872a8813125426143b58246060a1d8c0a31b6d0e16182838d095e29ba077c38501dd0eb6089829b05ad0d8e091812102fd0d7e0b68a2085130d7c3e1828910e10d7e14d82850f8d0d7606187c486970d8c1da42e5880e0b92183c0a101750bee062828f19790b8e24a84c08403133c14b80c50c8505c624a84be8213134428340878a3a1462004c0050a2e021c004873d0e82337408482010a2e1cf43a08cdd0a42232c28f861511e612fc0b888df061a0b1e18283c105fe1532084c087058e042417c42c78a2e002446a808702b607643348663000a1484465851b0a3e0b1c46f8dfb097e0c3445f82fb060a075c17881c705c50b1e28b852101e60d6a100c61504010026043851b0a3e001430a82f900120c1c644859b04020b1a183c00905f20424043430395ce0dcc5694109821233d2163c467040f004c00e806a8213096c5c180bc815f0aa43e4400985f2145c28d851f0a4200142cd84bf0212081c67a8507058e105c05784a9078203cc17f830d00120d7a163c0f30bcd081e08485170a3e001417c84bf0b36081c05784a90a3e148407982ff061a1322057c5170a36141c28f8521119a1d1405788c1060e2d4c64488f711621f5c1518c21081223a42058c951806036c1634207840e235c002851f0a36145c25f850705f62304178834b0a4a309a103c1090a2e147c002808705f212fc17d86250a421854254835d0696228c45a820701e6222418188b886bb18942908615114e231410380f311162344181c57b09760c0a1a5c2f118490c1e6a885d8860712a42a842f98a2e0be2100c25b0aba16d20ebccc3030505c61b180ad876a0ec4056831082c70bb417483b0824f049c176854708cd042637e8086815f1d0c3a28466810f145c28f8521000a18540eb859b0986021c3a088cb115e337405788ed01e60c3446f8305021223cc2d8855d117e0bec46a82f10776302a084c5210a2e021c46581d7000a22bc05788ed01e6237c182851f061a130c18340af8b36145c3a08cdd0a42232c28f84c30a1e18543178117015e237c1de830508861b0c35f86b10d4a342c1a5888f0212233c2bc855311e502be08b862f0a2e166c3a08cdd1046147c26180a5015e23cc2ce83c90492110c26f86c30af61bbc44781630b4623542d28880810f145c0eb80050a3e130c28d8521010e03cc1868303158a075425685070402310427188b3070205c445343038a3e148428b808701e60c342a5800509861854551881d087616c41ae855d0776206a0b8c2fb075903ce28f85210c2a2e5c6978cf50622003400a80f300d5021e2a58517000a147c26181d70a42185404381d5095a22b4452817111620c0c057830d11520ef461d41718a42075c04381d5114a22b42568517000a147c2618595061a22a4562859902e229ba2ccc579079218ac26f85a702061bcc355870c8b2b075c04381d5115a0f2431584ad0a9618640528b970b2a2834120857b0e7e137c3768101022a19e43e4821d142603340a2869c8b2b02940b1875a810f075c2a58517000a147c26185210c2a20544108819022e021c057881d077a060436186b11a1628342a9c253071614f42d940af8c2a02942d8853b0769021e41081d7102a045c31685211032152c28b80050a3e130c2cd850f0b3216741e481810d861afc35886ef0d4a1ad42a88a0d0146058c05785a3154620741a58579010d02be41081170a2e148440d80af0875154611f873e8a97075c2cd851b0a3e00142ca846703aa1cda1aec5170a36001461d85250a0e30f2057c0af02c60ee41ae8547050631f411a85da82c7146c28f85210c2a058c18881c9046600540f0819c882b028c12980ba879b0914407436783fa2c621aec615015e0ee41ae854706ce08cc40f8db507ce204c2e080c9079d075e28b851b0a3e148400286150986368c16d8b010506329c20a81d71a5e0e0467a8c890a0a102c21d83cd119623cc46f8305060d0f3625683cd0aa20f044668b530a95154646388b90f9e238c61088da8877209440e8aa3060f16741e08c3a83af00146538da30a2e147c26181d7104623cc476859d07920f320ebc5210a2e001428f84c31b46) (ReplayFast.packedGroup 6 0xbac22881ab19862d6214ac2af0efa01ec228845f0f02141415785850ee61cdc27282e705d20bac1768427052a1d9c06d87790ee20cb40838c3506323062213c2af0b0a1dcc00e845f05d60bb45fc8685033a072c3088d93084d1a162c282af0ee6007c00c801d00260bac17680db0f9a1de2232c737003a117c17582ed08ca2ce45fc81a10d0a2e42232c2eb05da06ac14a8b5908ca1d9a342c19d08cb036c213c7cf0ef1033e21d873680f70a0c15787370b0a1dcc00e845f05d60bb4067819d01b60adc3bc87810b7a01ec1ac87710ef613a41fa832d0c42109a03dc2af0f021cdc2c2877308a2117c3be850509ca03ec175807b0ee1033e231801f0396184407d8465019e2782232c2af0ece0bac17681cb0c22364c3bc81c9028a19d4141875f0b0a1dcc3a582c30eba1a0c342867b0d0e35543bf84650ac61dd43b883ef08551196228845f0a0e17ea157c01d08be01a469f82af08ca22746a08726855f01a400e845f192e0b6c1578727833a003c0e547258e4e1c923f2c22702b11ce627184e50e710b6615e82d88faf1ed41f687ae8fab007422f86110b9206740e547d185d60bb46ce47778eee0fe420187aa8eef1c741f5871a880f1ddc20384030f351dde38b83fb0e3915561788c09060a0ecc3bb440f85da0f241de877f0d4a1dda172c08b0aaa0b92081c3e90205034620780d08f9f007c00c801d00261f3619686e089bf158c26f45858a420ba4175835282c716140b147b385d20bb41d943dd85da0f0c1e383bb0f661a943d140d181a20f723e3c20b16311f16225845709661b32339c25301710f361e6882489a723dc06187d684470a8c375420d8dd6088c48141f583ea082c39241f583ea2a940fb8a9683eb07d41068b1e8453120c11441298ce604a2268c4d109a6186a3e0c44b1ae91efe00781cc8edf2bbc54f81fb156108a666e876f08cd035e11480d68f77161c6a547b789a21dbe26b81ca8eaf136430d45618ab615842334745855224f2130c19f0a1906466e8806a800f098400381908e87135c0dd8dc28e7b028c56f458f801214ba0a8c58f02a104a60948b4885230a440ee875d1a721d62275c20109d50d361a684a48e6b115c22784be8e4f07ec105820f15551c9639281f904122ed2392cac703e62ada386c14b039919062c386408e170d3c04046f986720cf461346eb9aca088c14787ea8d73115c22784c48d5310fc29b4503886e349a1e8c40505f50d26227850282070cb42e080c908560f4435c81030d520d222bec3a71bae0e921e8c4410afa0f42372c98f101226c2371c1c90396044428f8ade8dc31dc43b780208dbf116c22984be825304a43398bbb03f22b5223ac47108d611d462b424988d6092236ec80d11e613a44bf44c188aa1134260437d86fa302a36cc45f08a2140a368c61104f91b3667f852e870f0094027430386062bb4613837f18990c0e181838706ee307a13ac0a30c3608cc13a87568d97123401c8c648d7710cc21c86bb06b51b2621b843901b11aee36489cd00661aec3648c6913991b264c5843708720c9c18d898d01b2275a362c02f1af51aee30c84850a5d0df661f837d186d063e0c781308d6f15942ae846681b3126418640d581b2035223ec47d097d1aae2f28d230a95173e36a8d8281ab035401040db81b6344a2e5c5cb0b9e119a353c4550a0d1a962c28cd28cb711e432d46a38072319a350c13d09021c3c0be80bc8c5718ac22041e5822e079234dc5870c351a4e27b8d1080bf017c6ca468186ae31d4252c047094919ce339820f03f62ab22d4cb9517360c8451540358d0200d42d444a5894a0c42340ca1514120c6450544d984de1362339ca9b03fa2c52337c455089a1312336c4771ac119ae51e8a39062e28da0f8c1f118e919a600a815918e914fe2a1853f0c3512162428c648a73126c0ac45378a7214dc30d466582f63402330c5c90501192e23d84be8c8f160c2c084668b3313e42cc464585b6190e0db86748c83094c67246398ac616c231bc55b0b610b1e18682c70943128430d4497892e12fa2cacc290b2a2a22319cc59039a148416340cd8222033404743698a760da230ec61d0c6621e414288988c670a6414388fe8c3b229c49b89068437112c22a8504820b1a34344867b0cfe041410d460d8c2214ba304c60f0bda16c2303c4b70966170a293c4b50972170a21fc43f1319041e19685110c3e138c1fa85bd0a4e1b9434386ab07a2041c1a4458998aa0c8461f45538f76212c14b883a883f189c2a9434b8b120d2a001c003083d0d162e383448c0b0adc49345f3959a25c21b9c6bd06ea0e1c1b98ae88bd311ec28345e187ee10044be43e1864e0c6c621438d871a0f844ff424988ea2d92120c2490482221a2edc5310a6628ea008c0111b0d17661be86968b7f0f041e38796831b06341e083c910c1169e1f6895e86d702141b540ad8c2a127405682c68b4b064c15a81c486a317cc67a42638c2a0d42082c10504c5168e0ee86d10d02133a0a4c04102910a3e14782910fe5154e314855285f30d3c17c459f818e05c2221c11708851666280846689e3045c31784f08b2b0c6c61f435186a234ba2a9c61d12a915360ee89328a9718a416b454787da251a18ac49d0629147629e81e68a33308c541831b18710e161648a8683d707ac5ad434f869e0c8c1948a50869f))))) (q (q (q (ReplayFast.packedGroup 6 0x32e005831b05d20b9c040806d08a21164261817d17b200645f8804188a2332a00cc2d500f5002e036801905d20b9c040845100260bac5368a7500160bd417982fb02b605f40bc8a491442052432e86670dae01046e7850d0266332c065866b03da295a020c2e905ce020422880130a4614b41c284cb0081002e1758a7505da29fc03682e905ce020422884590016056c261813f0a4614b40cf8385023e1a5c68c8ceb13ed002e1748a6d00da0b9c04082ed001605e41af83b90b0a1cc4182872e80170bac53a82e914da01b400c82e7010211440098a210292197436b800b0a4614b41c2847109960cec020c26109d9002e1748a6d1442052432e86670cbe010408d82eb14ea0bb453f82e70102114416f84590026130c6e7817d1492143406581330cd601d40f6800b14ae014c0d98a2e82671144009850d033e0bac53a8463003e07a412f8ccd036a28ba065c463003e1d242c3822d03d2064c357406d80320ba4173808108a2117c57e834300da0b94065831b1442052432c864d0cb6067c0d683850a5a141a065c06d05ca0b9c1748afd08f20d0c1758c2f03de032c0bf8bd902661ca20f7c06d05d22de41758c2f05ce2bf423c83430102114422c84bf1af2148c1c281ad09960cec31f865a81970b9c1748afd00da27541768c3705ca0d0c0408463003e114422c85af187e14c406581fb04162ef45f881e703d2094413584c30a561a6a036c34305ce0ba457e808108a2116417582ed00da05ec33284c30b5e148c2968385035a047c18d8c2f06fa1a5a08fc2eb05da29fc53a85d9151101b617382e915fa11e41a1801905d6047c18d816d185e2f640368133840608140f781ff15ae30fc5de8bf11b7a099c12f81331741047e17382e915fa11e41a182eb14ea29240b5811f040608140f781ff13ee2a243358a571b7a099c12f8a2f026706844c08130823f0b9c1748afd02d60064036c72902961d2200cc2e905ce020400c845905da084c0998afd00da29b408f815902f6161403d8a49046e08fc3a7804b060a1a943a8411f85d20b9c2318213003e079c0998afd00da19ac1758a7508f20d0c040845108b20eac16781fb023e2a22099c4630426007c0f382e905ce0204228801318da0d7c0be83aa80db0bb4174831b186e118c109801f03ce2ef429a82eb185e009c173808108a211640b6806d0756032c0fd8c3f023f16bc25f856d1af2148c1b88385035a1a5a065c47905d20bac61782e701020bb41a281331b9e194c2c985af0db60f3a036c16d08f20bb4174831b186e118c109801f03ce2ef403a811f05d630bc013801905be11640ac817b0b0a01ec5ec8237047e012c3a7834502661d5432686a50a2201b40658750879f0df42ab8c3e859f0ba453682e5059e28821d5c2e907560c6c5de8bd9042a2de21d5c2e705d219ac524821514410d7e00c845902f205621a2c5230a5a30f40d684cb067635f21a1c027005a284217dc451002631b2172caf502ba0d7a157c479026106fe0be81bf17ae0b545f4414989260522067caef06fe313a04dc3ab079d01ee03d82af0e9601ec06782af0e260bb417582fb01b61de406387810b7a0d0c3bd862105520454172877507f205cc04d80890a9233ea1a1c35900f6033c15782ed05d60bec06d87790e261e0415485850ee6007c00c801d00261df461086e085f701ec06782af0e261e0415482c505f6033c03d82af0f020b9c17483590ee21b643be84e317ee2ff418b8bec85f701ec06782af0ece1e0438984490ef50abe103801908b2323c37e8159039206dc16d42958eee1f5c39040cf80f6033c6e38206819f007422f82eb05da033c157877901b60a543be867509fe067214ac2af0ef21f443b882eb05da10443ba83e501b61d9c03d8713052a1dec08a862b0d82327c1e8874a855f01ec38982950ef6045406785850ee60fb4207843d0d821a7c26e8771065a0d0a14accf50b0a1dcc3b880d70ef20cb415740cf80f61c4c2c28773019e1dc406b8779065a0fdc14a82af882e1dd43b8877305ce0ba417582ed0aa90a5617382e905d6305c618831b14ed035e20687d0819f0074009807b00d6007c00c801d00261b843bd807b0e26100408a80cf0ece16143b9840f087a1b0464f86bf0d6a10ac3bc87d108221dd417d874a819f118c00f84510026064c15a85a50392340c636814b03cd01ee0348585055e1dcc228801d08be0bac176873700f6035c3c080cf0a2e19d43868359033a1dc4285813f0ef6036c274846507fe18843bc82830859033e15780d70f0201ec39b85850ee6114400e845f00261df428284e5019e052c0e481cd0d3a1854286846504ce08b4128800e819f0abc06740d788a2117c14a8507055e0bac1a2877900f61cdc2c28773003a117c28b8c750cea1c340ce87710e5604fc302832d01ad0a5615782eb068a1de403d87370b0a1dcc00e845f0ee20cb414a851718ea19d4386819d0e5604fc30280d78e96035c09589a6852b161415787730ee201ec39b801d0efa139c21382b70876052c34e407b855e1cdc2c2877308a2007422f82e705d20bac176807b0cea06743b880db0ef20cb414a87810a1613a461a8c19063629ea14ac07b003a117c33a819d08c6007c0f3860480f701ec15787370b0a1dcc228845f0efa0a543b8850709ce109e17583450ef21cdc3b8832d17f2) (ReplayFast.packedGroup 6 0xa6c103864304260472054c4bd0309022e3d983bd003101d63d98019077a00a43d8808b00521ecc0cb83dd0f36096c116861500ea02f2045c1d50e6500a61ac808b0f66006417382e90052105c20586d906aa02a405f87af0f5a0c1427182c914e102a636c82e705d207fc0f782c9015102fe17482eb065a047c18280d68053022c3d9801907ca0ba4175802902c601ec08980bf0f3a080c316830501a2057c196811f01af0c9453540d185d60bb406d80d70ed220d43cf40bf8f660eec00c40298f6600641dd808b141e1b643d9801901a2037c0df879d0f3e138c01481070405022e231845105ce0bb4045878b017e03e420c8a0f03da1e0a05fc7b300320f9438a83bb082a1e0c03d8761081618b43c3874d018e08dc0b8408b8f1a1ecc1e0801980f60f943a880190f4618bc04582510f4e091408d8719017e05c411187a88237118c22880f9083a0522045c0190f461d441f28463003e046c0c781e70ec6022c142829b0ed6181438c418f84a61eec099411b8f461d441f28463003e0bac17687a9053a022c3b1838b03d2036c3d080ab0e32046c21140ab81f219ca045c23703c900663a883e505ce0bb40c7808b015603e420c801906e61e5a055c7a90f0a1d44231801f05ce0ba438c83590f4a1b6420a84e303ce1d8c16480ab1481022e3c28751003e0b9c1768a0f082e1c641038ae50f2e0a6c1ac808b06e606cc1788abc831f0f943d38629048a063c50780d70e32167c3d0418f8f4e0f943d480bf0e3210640c740bf853a153c122862905d60bb408981710d5602fc06385bb07c61e8210ac451002631b412d82e705d208545e742518f2e0f143d3422d85d20bac3e94223818e10443d04215862e084e1928a5283ab075403d420d859a01ea102c5110b0a1e42101c3550f1d07fe3ca84e30f25047e17382e905d60bb408f41ef85ce0ba41768c1f0752303a014c2e705d20c8c01441ed8ade0dca0dfc71b0832057a0d9c7a50f2e118c00f845105ce004c1768d6f0bee1ea436c84e3060502ae31182a305d60bb40ee82370ed602ac06d868f0d161e8432486e90b7a03940fe85e4831f16fc3d341798f6a1d4c14e807a82e70ef43cd416387761c5a0afc3bb0f3105262b48cfa823308dc08c413f85d20bb455f83a9158104ce1ee87968263036c210411f98260ea4604411d85ce0ba41768be707522f9208dc2a30c5e04540638173088202243608cfb0dd2152406540e58226031c072411987ca357406587010e0e19ec348875901561e8c20c8718819716f431185e480eb0e6c2da4073821a186a036c46b0a4a047419d86630b9d014e5a5831916b5010623c89ce807f02541d0401d8446083200cc46308a232242b7400b8032002c22882e708b2004c17480811af2309c00e819f035a14345a0401d85ce0bac0058c1500320ba404084591af2309c2658451097e148c029815b0082298c1768c1b18160b7c01f8b4102f22dd408d8493003a30a4298846f0c69007600582e705d202040298a630082056c00c84591af2309c22884bf0a460bac60a84cb007e2d040bc8b75003a302c231801f00da175c22386d50cb20524109821503ce2eda036c01908c611442b4403f804a00fa00ec01900a6056c02082e70016298c1758c1508a211645eb801d097e05f42918b41004a35e461384cb035a00fe239863f0261007617382e90101006617382e901020b9c00580731682014c25e8463003e00645eb85af04a201ec61481e708ee2edc0fd875503a601b200cc2e7001601cc5a0801d002600645f486f701ee1a6400582e700322fa4531802500a6056c1748c0b007e03dc6d1804f0c76193c098847308ee309c61481c319e101ce02982e7001611440be8bd70032332c5f4405385ce002c53184510026014c0b68c6d1681014e396804185ce002c1748c0b08a21164040804100a613140b1807305d20b9c22880530016298c009816d18da2bf2039c731060a0d5c397405380160b9c0ad805300e62fa2029c00b05ce0bac60a82e90102010429683850df214645318c0b007e0bb460d8463003e0b7c07d8207033e06f40db8afd17320464012847300a604c432686630c62333403a825f03d22eda039c07b00820ba41738081001614b41c28a63181600fc0d782d517ae05f40bd8afd16ea11cc0af40418082067c228845905d20b9c04084c302b6002c5318c0b007e0bb460d82eb182a0b7c03d80cb0e22047c1c286f9099601a438f811302662fa40de81b715fa2e64012847300a604c432686510cc618c436b8ccd00ea01cc275413385361d5208fc0cb00820ba417380811b9e114422c84c3001606fc0e18afd17d20b545eb85af0eaa082c61440cb8082067c17482e70102373c22884590986002c0658385037e2bf40e18be905aa2f5c2d7806d08ee30a2065c041033e114422c82e905ce0204261815b0016298c1758c1509c201b45eb801917d206f40db8afd173200941a0406d82b60ba417380810016298c605803f02fa05ec57e8b75004a124c0c7404185d20b9c0408dcf08a2002c4e582eb182a007422f80130a0e0e1437c851900d603ec5f4807b035e0b543a0800917ae1ce465787d50e8d002e231845105ce0ba417582ed010201b4005831b004e30bc61b80cb0a4614b41c2804117e206bc34b837106fa0dfc56b8d19097a15b2020c04100d9)) (q (ReplayFast.packedGroup 6 0x32e0f78617086a037c16483ed100e046445d80cb128e0a7c07189711a9608d408ac3bd1651038e21a83bf122210d445d8245042d032e21a81ef07da22ec06f8119100e0b24087861705e21bf4174897110a20efc09580b5018b025c09d89aa811307bc21a8daf0112032c06f820702320bb4174824b02860fb44b788bb054a074c4a381150c2e10d41788971077e06043608c9f01c6031449f82b11389092e219861712ea0af417889770496263425586fd10a5092e21989750c2e22f41528511057a0bc44bb8625086e25a42bc843512da0b7412a824b04d6214c499812b05a22684158894083a307bc219843505e625b44bc83f112c1032e06581d085f710d44d489a306f2269a065cdaf012a07bc06582bd05f622dc4b181d312890bee0f7843507ce25bc45d81d3128d0bd603e89df086a10e41ce89cb06f232944ec42bd886625d44a4843303a622f2065cdaf03de0f943098433086a0af44b6809512c20fc40658978857b36bc0f783e50c2610d404a82f30197032c15e803f05a617fc241856c85e70bcc1fd83e712e50bce4b283eb12bd07460f787cb0ffe074c3f881d10dfa1ef2178c2591a95047e08f87e885db07bc219843505d625e44b683f90ff90bae164880307d61fea164c3ed080625ca133c1ef086610d41648916834f07bc219843505820ba40fc89bb04ce26d40d38c9b11790ba60f78433086a36c2173c9e3041e26a2172c3cb06f6257a16fc435132e26641bc899485b30b544cd898f03f6264216ac809137a07e44d8411983de10d408c82d507fa169a16ac7fb07ce1fda169c45d089e141a103c1ef086610d421c895b12ba0fb43fa40e183de10cc21a896d0ffa0f2c07089c283df36b430c82070a5e0b4c21c843503de0cbc16a8db313910b561698439086a07bc1978207131a0c9c4c3420785a610e421a81ef065e31a4103852d13b50b4e19e833905a614b463489d085a70ce430c852f131a36cc4c186810642271a0f7c45503de1354169843708720c346d989d3130e0c6c4e442d383de36cc0f7852d131a115419c843708720c344e38321130507be19881ef040e276c19c89d0840f0cfc19e89c883df1134230845d18d2081a08cc433086a046440287fd07de202a08cc433086a352408c89608287201c3fc40db897a16dc2dc80db031202f40a185830b0218540f78d5683cb0ffc0f242cf924a1904630426b890209aa003c53308de177c26685590dce198c33880068593132448983f51245036e25e80da855f05e405a4045808a044214ac55f06ca0e7a147c14519da126c21f41fd967607f4589427180c201940bc426b82fa0502131c45b09361264024802084c3331c0bd8c7484af09c41624251841a09dc06e42498b8e17f211cc0550a1d08b630a85b284531274250400b801608a2111c00b0ac1085600585988427002c3e2421180161ada106c00b0b95081e00586cc81ab002c06a4205801634d2101c00b1a610806005852683ff002c30341f58016191a066c00b019907be005869283db002c35640878016021a049c00b0125023e005808e83d3002c48c41d5801632420dfc00b19b906ce0058d0e834b002c5654197801633fa0c7c00b1961061600585c2814f002c0534179801624ea010c00b004105ce005846682e304f465a852e82c7150c1ea836e811714cc045411b889e046a00ec2d30039057e14181f4829300b4157413f8c5e110a099c5170e19049e23c8248823f092c05c411d8b0218da00fc057003d046e22b812681df098c0774119880a1782083c285051d03e6314855081cb16bc2b440db82420ed206bc6610581034624a8b38819f189c39f40cb857a180205fc1a51b1502ce294853681530dd435e8373019d026e14e88028133176c52185351501022e0fd866c80f70a5c4864075829a012201fc25905b100a612b80a8803f06dc26c4019897a16ca009c3271745002e00587b300320b9c17680290166026467a871d00260e7c1d0808b0a9202243a987b50552007c14a87ab007e192438280cb00f500fe072807a803f02cc00c809919ea00fc3d8801301161ed4014871d0ea60aa417682e7074202241cf854908c6007c17580db07b61db40f4838b0eca077426786830cee084411a823919b212f4399403f8166006404c8cf50026022c3da8753041a00a438e8075085e118c00f82eb05da081430f803f01b60f6c3b681e90b760e2c3b2857f0b4500fe0598019013233d4009808b0f6a187c10280290e3a1d4c15482ed05ce0e7c2a4820d00ea10bc14a87ab018e16f466a87050df61a1c04d86ce8027004c014801f0166006467a879b007e02fc3da403f8166006467a879b00521c7400f80130fa21eac1f9803e817f101c01f40b3877a01d2055c2530165022e00c84de80eb00a400c82e705d60bb438c80750f2e0e7c1d0854901121d4404587a3022a02642b187a90806188415484310f42036c3b58dbd04020e2c0ee87628133065c045c01919e901d600c83c319ea1e8a01fc09900320b9c1768383159e0ddc60e40298052006467a81330776006467a81730053006417382ed007d00663d98029032e0064174808b07ba1e6c3a9807b00ea03ec07c80ab083a104c67d87650f6a05e43d58549046e046408e813f042a0c5c0fc8b3080eb00a404587b300320ba403a83570f220c143a9807b0e3a) (q (ReplayFast.packedGroup 6 0xb3421b843312d215e412286290a9600dc3444017886607bc00c8949122600a44a08285002e10d44b683e50c2610e44e18601079636944e04029886607bc00c8949002e244c21a896d0022043401482ed0ffa0ad4671829b0602270c1e589c0805301a40084017886607bc00b89490033004416d8d4505760bb200bc43303de279400c8941122610dc4b48011059a005c142802912ee15e431480370d120eb403487fc806f10cc21a896d0192170421c895d085219fc36782650a22062c33a89748053279400b81ef086600644a0891307ca184c21b8435005225e401b85ff190a0da201bc43303de004448989e50032250400b802912f20f9430c8613057e0464015c5630bf606e40e54029886610d44b6843712d20a441c5893280330044309810d04fa0ad415982ec802f07bc08784330c2e08d41178933046e244a008c1ef086600fc48980171ab210d421b80111952006421981ef007e25b445e8439194a12c40d680ca802f10d421b80111952006421981ef007e25b41f28613087217ec4bc8ca5096217744ee83cb13c5004600c861307ca00442fd81d105da02240628619198612042974011803210cc0f7803f086a10e44ae88bd086e25a404486190022037c6ac80291ae20da44d9839106e201c400b802b0256214c6ab830f12ee0c141e089d4805726bc4d1898f0056023417040298022356400c8433086a07bc01f896d117a10e465284b1019606c401483cb138626ec07b81f9133100a64e089b901ee07e44cb40119ab210cc01f81ef02320bb42b18977086a10e40088ca50051004600889b2805310cc21a81ef007e25b445e80cb0256214c37e8433086a07bc01f896d003212c43fe80c70c260f94176860112920914314804d03f2069c1e589b8803310cc0f7803f117a02241f2810d086a10e46d28019090602dc0708d6901c62504146802908ba14ec28585f50abe03f401b8114805310cc3c4809d005224ca071c613021a181413e8d99050102762418613021e185c1178233028a0a3c21f81a501c900a621988bd12820a3421a896d086e25a42bf809d0eba0774341899f136e19ec09585f51982087c42982c3028a00a2070c0b7003210cc0f7803f0f1222f40448613021e043430b811905da1ff42af85f5034a0a944db827d051e2504119854c816f006421a84391b4a10cc0f7803f12da22f40448437195202dc6d38c61019604ac0998852816f10d421b8ca9016e006421a84391b4a10cc0f7803f117a0bb43fe85f5054a264c07089c0816f006429e843303de00fc45e83e5021a03f405b8cc08197269c1e589a8816f10cc30b80b70b6e096412d80cb1291006621a83e5086e006417681d11ad2031465480950745031604a82d8803310cc0f7803f0112031411a801905ba252200cc2350866185c121824510a600644bb40c5886607bc01f861307ca17fc141808909f6038c08f87fd02c2214c37e8949022603120b0c119086607bc01f88bd0112056c0958ca7131e025c03580570ce9047e30983e5057a17fa071c03f086607bc04484fb086a10e46d2896d117a10dc07189490dfa214c653812b05aa269c65483cb05cd038e01f843303de184c1f285ff0506022406281130ffa0adc3a18674818b10cc45e843712d20314346867b18ea05146a189330266032e0e78852818b10cc30b854b12ee073c429825b0031023e2a387f080fb0e54037c9d90796277a01fc06f03a601f401f80cb011207bc30c84350872081c3e587bd039e1fc417482db194a05c40e6812b028a269c1a3899c80fb01bc0658089021e1bfc37e81ef07ca1864219843505da1fe43fd87f101c62b341df8133039a1fa40a2823f1a8619f4363813e80df02240f783e5086a04641798247086a07bc08f82f3087205840378cc500fa329417d407d886e10d403e89e506d21b92037c1ef07ca184c21a806e807f07bc1f28613086a085c179811f0496058401f806f80de05a465d89a70bf633bc1ce89a905ca263a01fc43503de085c06282f3023e092c01f813d011d05860b083e7117604ac4284161916e04ac426408f87ca18643098433086a10e4652816100fa03dc08a859b0bfe0b6c44d892b0c0a015c6308921011d058621b843502c20b641358ca905bd05860f7843519de0bec16f81f9016e359c29e89bb05ca26e205bc10f0b5e02da01fc43503de085c06282f3023e058401f82c91b5d09ae0f78437086a0b6465482fb05ce083c13542c9886a10e4652808907ca184c219807d01ee045430085ff113613ec21f8605028a0b3a0b0c0890c3214bc2198437042e2634125810d07ca03140f7843505e6022430984391b4a13ec65382c90bfe03f4677843f05ea0bec0b0818c8593031415ec0f71b5d09ae17289dc84970224062821707ca07bc21a82f3048f184c08780b501ee18042ff8d690a5a345c21f4217818a074e08786fe830334744bd413b928e0fac4a6411f92220f9c4874115886a27044df83791385031606581ef07ca046417687f901c6200406281150fe20914174411583de1bf417482470f79031606587f903de0f9408c82ed01c620042bc8627077e10d43fd87cb022a1fc437e82e90f7a04ac06282db05060ac43f682d1023d045608a829905d104563fc81ef07ca046417680e310020efc59440e38c26185c6428d4b05e20a0c11a81150fe1) (ReplayFast.packedGroup 6 0x3ec6b48d0680fb1bf40c1814d029e05140c480fb0a2e166c068819f03a6341c26b807d0bde06942fa80b70a0603340718c5919760d6402881470101038e28b859b1a0e07540d285f901c501f628b859b09f601f2071c0e3074503ee0cf80fb029604240e5414b8dfa03ec068819f03a6075c16080310295075e15b81dd1995074e0cf859b01a200dc1654085810a339a0d0c1a115a227e418d8ad883430684193831913e506864f883211591066e2c6858b02e5052e2cd819b04da029a098c59b0a3e146c108805c81f7062412a81830296075c0a6818901a2067c0d08131038e166c0198057003e00840ed81d301ee03ec17e80850745075e22284a503ad074e0198d1a826306840cf800f0b36374409841a18306052c0f7819f01a206840a681d318b2166c6e88205058209b45cb41ef806a06b412641dd889a370a098c0330261076e2d5804c8297062412d814a8343111425281a083a7071c2908bcb034300d40d080128297067c00781830296053c06881cb03562e5c00f81d283ab1aa466041d3809a0b4c2c840cd8b3602c4066803f039f09b416041ab84da016c4d240d1835603440cf8cc4835f121c3db850a8357067c0688cc3000a374422680310b3607340e5814d1b86008406980a6834f28bc5d483271731004e2d481a7002628b20d3c319063628c20d1c1f50b65065e1168d56831f128c3f2418b8a5e001400781970ab608b2053c179007d010e0188ca7089611340028dd1039601ac0ce80a7008602aa084c00519850346084818b033e03440e6800505fe063c0d781a3140d063e0cf80d1039a001417f81090316073c50b40a782b2080c053803e81a3042406880570316067c0d58a07031e31a40d1c1a3165d063e503859b166e069c1908b2f166200cc0c741ab8212034402b818b0b36067c0d78a17035631a40e7cb4703470c940d141ab942e2d8c586832100662d3c0c7c06b18b2011c1024131806e01aa084c19f021231d40d541098b36067c098847b0a5a063c08481ca826304c40c58db30d0200d2098c19f097637442848db30316166c3db81cb039e141c3a1848303a200d41a68c59094a0d542e4804d0bfe0ebc1d281308347062c5ae81af166903460c581a301a1074603281d0835712ec0e6418f88f6135c0e9418b83aa06b40d5818b031d07560d5818b035a301452e832917f9073e017809d047204620c5c1cf0a5a076a059c4fb016617ac0c541cf839e135c2cd819f03aa076c23d81d383a614120edcdb30356076c1a78be883b706ac1a781db064e2fea0edc34f14ad074e0e3849b03a507562bb81cc83a712fc03ec1f500f907460bc80aa839f19d40cf87b70aee072a0d1c1a3035e2c420dcc4a30189063e0c78a5c836303146bb41a7940e0c9c59b418f98d22fb41928bfc831702340b94181847621bc439823f0095051e0a3804a82e302dc0f3416987b201ca0b0c277033900a61068028828f0f241e0891e82871dbc10781f9178d04ee051803e826715cc6908b0e8257377413d411f8e4a07f454c4119808600fa076c0c901da00fa088c39b15c9011628b82db05ba31d4022803f01e60894297844b08aa02342f7850a808b19d416e82db0a2e09b402d8111134a067468385ad0cdd000e0018044822b000c11440b3800602ca089c00309a104460018756821f000c371410d800609d2082c00306d503f60018496819b000c06640f3800607c2072c00301e5038e001853e81c3000c29b40df80060b1a065c0030d3503260018dd4818f000c62d40c5800631fa05bc003195902ae0018a12813b000c0ea408580060212047c0030b8902360018cec8113000c657407d8006063a03bc0030ba101c60018c7880df000c03b404d8006186a01fc003022100de001806500c205e403481111426080c0a681388053000c29f8146802f000c02283108023115c22784c28007000c4c48437087200446d4898c802331a40144003806e005c026801100061aea00bc0110d76043c00b803f1305005e1778016809b260c00bc317002d00fe1cc80b4806f0ca418f898d18d2005a014c6c90052275400bc017131a1b244c28325138d005e19180168057120466540298052262418d89ca80530c7c18b89828033126c261401793960ca44c140118022005c0348118802f0f9400c80290c26043464289010056005c0f78433086a050c1df85f2805710d40f78017005600a4309801907ca180417484391b4a17fc08789c505b6023c05a829b00fa1fea015c02b00320f940868900805710d421c861300320f9401486011b4a17fc0f78cef197601bc4ef8657139500a600c801703de0f94086843505d624040e84019802e00440f78435003200a415982b9057e04ec0e8896b04ce045c0158973127e356c498810f012a02aa015c01100520afc0e8810f005608d4695402b802e0fac0088029057e07bc1418435057204ec4b58267022e18bc15989430b8200ac49a801905ae1a2433f8c8d03b60e2a015c57f046e077408282d68053006400883e50c32184c08c802b05d900661418017002207bc219843500520bb415d808f0be6005c1748019028500a61418017002207bc21a82b9057e04ec4b58267030200661df82451651005e008806903de10cc014894100322524489801107ca1864309811905da1ff40898017006e00ac4bb4037850a)))) (q (q (ReplayFast.packedGroup 6 0x8c16e8005011e0024253804306ae0d640e883b1006e23bc45688c900d6223201bc0050012010c011808f06b207441b184b9094e0b7401b88b1110e15ec0678b0f09121bb408087c90cf20874049870f1afd00de0028023011e0024021835903a200dc1ab813f16521b0c14186b10dde05ac46688911a163274470403786b2010c0028037016e0ec444640b786ae0d6400280371192008c16e88ad011e23bc00481d1094e01ae07c86f30d6632e464e88dc806f010c1d880050012008c047835903a2129c16e8037035a01ac443848b0f9101ae09f8cfd00d500de021802306c600da035c1ad019e02e2021c009094e023c01182dd001a001440a88250c5201ac1ab83590a5614b440c881710420f2408b886d027e2c3c14186c30ae6182c37780c50b2e204c2a481030492207a004c08f00460014004818703120d5c1ac86cb03a21294040400980460034002872300d600240c584fb09ea0564051819b00860554118408f804600340028359011e12f44108357193a207455180d9077a2f62047c02301b6023a059c1af0311023e011808f00d7008c16e8142808b12f46d0806b008a061a035cda100d5023e63a859b008a341a035cd4d0426065c0478222808b13ec27a80b30345008e00680050a4608d463a8123028a0d5c1ac84a5008a05dc0bd825b04aa093c03586750a2e053c0a68d07034a13d40598db3013a034405b8023006a0144096406b81e6057401b83c900d602bc06140f390fe23bc456888d11e2107c2bd829d0a9e1bd42d082190652058416581d2808b0114002800d06b2208463a8123046a205408b81b90cea145c0d880f30a5a016c0df88250cde04cc0ce41bf83fe02220d8c1b90a2e31d40918d07036205660ac8c74837308d40a141b182aa010a096c1d9076e04b20aec8b102ba23da0d6c4d31161058614580a502c105ae2cd84a70a5a08040eb859682c31bfc0df415d809613c4460414386b20034002880f104e2054410829d001a00140f2881681fb22140ed887281872ca40f081ac815f075405788b281730d7444940ab83ea18e2035c0c310fd00360ad80fd00d602ac24d800d0172050c09ec73d007d02ae035815b01fa04f416e816b000a02ac62f81ce81570574502816515f101ae07e816b02b631d400682270cde14ac026867501e6015c0b0400d81fa05ac0ad8539001a005433a806b0156340207ec15b036207b40dc80a3044e19d428b803f01fa341a0d0c0350342082438540fd81fa1d0a0dcc16b02b6011412e41598a2e19d40ac8d7703721d0a0f7c0050011077605180b482d7056c63a816b09661cf405d815b18ea05ac259873d04a602d429c8143023105ae0ad816b036315d467b8d0682d7145c129852f02b631d433a87b71b8605642c181b082b305640ee8ca282bb05740b6816b143907b6002838d02b6329c243858e833b03140ce41e189e622ca055c44b089a19a456f80ab0339077633a8c750cd22b7c05589a4837f06fc1e183c711dd076e15187c283af15242fe41d5853a0a6c3ec41d394b60c7452940c390e6221406187c283a3327414540d781ae0b2a0e7c241116208f444841bf91ae0f2446941ad871222c4439847f1165045608a8002835703343ee82a10fcd05fe14987dc82c70a1c14f87da82a3166c11185fc825300bc064402b805607b2085c0bd060e027207ec277009903c60a884a50eb503ae5438d8f18a5038e0b183a481a31d0c02b81d10321033614c82a5054e1fca021c4f509f60614078401781c604a419280ea801f13bc0e64005819a067c021801701a2042c007800501f9003e00784c10f7e072c6e184ef04da00fa085c0cd002e010c068819f0cea145c079805701fa09b4337819c81fb072c00f808881ef34046a340cd802e010c068819f019a126c39e80ba819b166c424892f014e00ae01780bc800b001420440178dfa03440cf802b002e02c401780f70239005e00b802b0086096c0be80b51a120284634804301a2067c07e8d63019900ae2cd804301a2067c05e802f01ee00ac0bf814d013a01bc0e580210c2a001400781bf0582015466885b481ff03fc094831b01d5005e00b852d0085005e068804318d212e46658357096a06ac0858017019906ae130803e8227044c28340fd88f6192c10d85ef01f9052e01f8143805e08e2014c0290099033657e81ad065501de0268077019904ae0fa85b0823b039403540e181c22452001c00306250426070856d0896164207dc03f01ca037203ec5f10099010e0218c8f00f903c60cd804c808701f4021859b01a2067c0e58611000a003c0df811d05860784095407d833e034403e80430392127c596810e8087010c64780d1003e015c0cf80431b46003c03e80f1039a328c0464043833e03ec068805701e201ac65180330062042402181cf027504260cf80d1121621240e68b97062a07ba078c59b01e20194053404380fa24e40cf859b0086015c07d806b006607ba07dc07d01a203ec2f7819f0356042427d859b09ae145c026819b018e31d2084cd970896001401f81cd02762b7a07dc19f00fa03ec022850881f7067c06881ab00fa0b0c13785091aee145c63a803f02320564115804c811b02340ac407d81f601f433a40cd8b9a05ca029c0cd00a5038e3b7814306ce2d7a066c0cd167a0c745a240cd86460c5c5a6407d80fa) (ReplayFast.packedGroup 6 0x3d604b80910b3602c40c180e5023a00841cb40e786aa046c18640e1829a07a200cc051003101be0708a0a80a303d4073831f023d006600c805100de2d6a028c05103f628f41908bbc824f00e404b8399016204740db8cf501a700240114035806a034a071c26900e1016e093807100b6038a093c3df1b76113c63240e781ce2a4a08fcb4d188607ec5df40f5863a0ca402880e1947207ec539406f83f62f12009c829106e0a8c0094039807201a605a809f0b3602840d9403998d200e42cd8033055e015c05a80a1013e333c09d8d091aa601bc12a86a301ea038413c806900663194225831301d2024a037c0391aa632fc667813b016a027c2cd8033055e015c07a80e101420014037880e81eb04c408040d18b3a2092028c0f506520c745054039816a028404f8051091a00e4068405180a2095405a80a1013e333c09d82ff0066113c229810103660abc02b80d680a3354c0284013905a20ac41b80131065014666780b50276027c0508d0905fe31a4225844f08a61cf4189810103660e3402880788227215c1e0884e81db001414540e983a60ca418f8bf481a71f8c49183f71225034609081b30a1902e605c8bea8193032407440c394ce28dc5288007145502e66168bb91736001c61540ab81a206aa03fc0bf0b22030a03cc005101d01be24f838c807b059401e40078352001a01ec525007901ae01780ec80d301e447d817f10e5010e002887880430654010403780fe078a01acdb107d210043f040198b122a22009cc211061002e005847b003204b2005c013037600d43e080b90396002c02e40358b36004c28084f9006a0d4409540358376008e222835a8027070c16d81c30046166c00981c1037601a4031806702f2049c385803f006a097400e8221015609ea01ac06900920e340d980d3006d004e2cd8023033e056c12781c1037601a40318067017205e448a803f0202049c38580350026044c00e811f025e097c0698c730086193432a81b30cc618f401d8ccd070e04da011c0230b3601a403381bb00c6072403582ae804704fc2cd802300ce018c037413f8376049a00cc17b003104de5358a790632298206fc0df007e095c026413394d207ec51b413183c6151413f412d83760722010c14d004103260ba816f1411017e222805f18dd02ae30881ca80df06cc03782ae80d7019c27c85010386166c03780c9036602ac12e822102ae340c10a806b01e5049e22284a5039101ee09881ca8087174c0cc8334803b01ec375801d008501ee00e807b0dd5044e089820b0069047e093847708da30b208dc6a518f6097208cc9170fbe0a5c47e4117822e04640fb87c682332f1c0f98b5e822f2ffc5d881fb1669044e39d83e118220c846164111830a17f2087c5f90e0504362af856702e5042e1e0881c820f12b447941038bce0202080c07f03cd03e607c810b060e02ec051849f0f7d03e60858cc7082a043a07bc499000503d66c88a1081e7005406e811881c709cc06e40a7814e220204dc09b120a1f7c151891681c3057c08f409b8136253415487f081370a6c04d40df81ea00fa041c1ef039901fe03f808281b70e941d3857d07a60cda06ac6090add032e065808c81a30aac14f890c819f11146708c6e819b115422684c2808b011404440c588f6130c22a85e88187120c08940bf88961a9a05cc45d069102de1d383a508160dba059cc5302ce2dfa057cb7d02ce3112029c2ef00a5001e0fb800680db0014036400b8b36002a053c4af140501e603c8288811f033405740798532058a039c59b04e101ae20882948053117408d4023814201d2004c359004602dc1c580230146002401f806b005213fc05a807900e618341b681110c0101ce004859b0046028c01f80b500f206cc29589208053166c01180a3007e0d5c004806700d202dc05a80f100f206cc07680a709ee13f42948db30336038403980b3011e055c014839e814f00242cd8023014600fc05a8079036602dc0538d4d02a608ca053c00900d6166c01180a3007e02d403c81b3016e0d5c0788cc700ce029c29580d9017202fc02440b9817212040e286b90cde166c13b85d51242035205fc2270a5601ca05cc0f7098902de01180a3007e331c1108c74816714a4086803e814f0ec40114083810600fa011c59b0012018c011802a807b00f424880be81272fec52b832117e1023e1eb842480f701ec47d4043820e1d12006c00d14b1008e035859b00460024034806300ce010c0bc80b506ae023c0be8177036a04dc6a6860d01da07a402480df00de166c1a58361061605cc2b88c7301f5023e011806b0012018c03380430b3605e405a81c5007e0274130814d030501de6288c3906422a0a011c0090046371c035807704ba166c0ff85af06d901de00484ff1b8e14bc306825d0a2614540a8406b8c860022011c0230012191412e40238b36008a022c0e3074d008e6d18009008a12dc25985ad004614ac2968077058a018c0338c6d055e07140648091014e094402640459a0e010e00481bb0ce900de00e8552804701a4004400d98020c845f94009801a0ec4006800900460b740028037008a060201bc00500460b7400481810046003425e80b31a0d0036006800500460b7440a8009006e0f3405180230c8219d40a9803f013a33ca01bc00d000a008c16e88150012204411b880e8013)) (q (ReplayFast.packedGroup 6 0x33d400f85ed03de002a00fc59b091e044200dc0b51a12006a00ec0010252342405a83b1002a0064319809f04b60954165801d1992041467a856b0152010c07f81ef02e100760008129002a342405a863304b6006e004835b121613bc01240198252333c684825502421a846ac8cc30062113c1578101010a015c05480d704f2187417c4015816a028404f825b001206cc09181210035004e00982f8800b0014081400d805e0472005c1090099001e319805e800701940308038800301440008009000610542638001191e000405180bb003e0e0400c8009001a005400580670006000405180e506e20d542cd81e9003a06f40da81411abe0be4226809b0666008400382210391008601d8081008e00f401080af067602ca00ec0090016008c17c81c503260072011c2c501c603c4019401f8032002400680150002105400180a301ca0d6c2cd81e9003e0be4011800906b600b40158026805b0c243ad402b831a051c1c680c90442011c029832503e619aa013c00906b60204023890a803f06dc22240158002028c00a801983ba0002001c3b10003000c03180010b36019c0bc800d001200ac157800b012207a400c801f0de2131c03881c50b5a009c024819301f60d8431940278b5e16b40c981c701e602240b483d7073d007e00180190002166c0338063055e0024006802b00160be400f839b15c6096402d855d0aca0074171808719f1007e000800d05f2000c00c859b00ce018c15780090056002c571825900b6017408b40198b36000c031802b003206d40bb81c8800f007c191832514622a445498007147d007e05c8329018629a200cc0030002166c0338063055e024400c8355005607a4004800d001605e400f817b0092034407781cc803f007c0e24019800600241ad8019004706d42224021807a013c23a8327004e314c19d8c448033000c2cd806700c60abc004835b03d205e400c830900e900660008009001a000c2cd80630056002c0e2825b00ce0abc04881790032007c131847c803f166c010818280330004004800d0006166c031802b00160714033817904b60d6c00c817b1215006601f8183003e316400c401f84e600da001c003017a025c0f781908027023c04a40038006331400980a5002a3422009c01f00020b6c000800304ba02d4050809f001a00240f78083008a1cf449c818f017e18e401140038026000c052814b1a11000e018850d089e112c6ac8003005302c40a540038b36003400480b5199e0abc04f800300b202dc0f787d28027007c009402581da0202009c25b000200340048d09016a027c3198013070202ac01187351a2a02da011c1a1065600140534013846a004c27780228027002400940238012046a009c18318b20684002804b10f6220443f87c310de15fc25484888003000400980630b3600aa009c00100261bf407c401380260b2c000800d060e331c04e80d719060404630839f0a8207bc03e4013817a000600680090002002c009801f8162005604b811c802700240068001001601fa000c01f00e2007c00a8001055a02440db80630012037458580228003007c0388013003e030400a802904ba164c04880b1036e06f40338063033e00341b8800900aa03342d685af04c6130c069838106aa33d406f82c519320e3c12f80ad15fa0cac0b6866b013200940008135005a0cec3368a7c8003077c3698a2b0002022a012c66b15fa04cc03781fb062e1652009c01f01820054014825d012202c40db81bd00ce018c0cf800d06e2002402a80cd0b5a16bc13184c308d2114c0f4803b01a60e041aa8cf50816037c64c838f015a2bf4195802500261ee2012c0250292010419d86550c7a0e1c33581fb14f901560db807a8053007c00a802902f606dc0e44029837a018c0c1812301c1007e034801480371b7c0c14015803e0154038801f00aa003400d870900ae005401480d704b201e200dc05700aa006c006825501ae0b0428e8c8301c60e9200fc6c5003d013e0d38a75150a01b45434027804e0bdc34a804e807b30940d38a63184e00f45ba4025826600946404019810200640a3401f816a0284667800d1a1203643848029018e0964049801f011a1a74158800d0012131c08a838d00ee0cac06d8080812702d40508079893e02d4684800d0012131c1c68079012606341c083551b9a01dc19580db800a042c36e4093898e106c04981ea818f0b2c16085c9018e020a06cc25505820b2c0068009016a333c014809f0cc204941c0835b0c66242c0e3835301b6136c0a7810c81a3316406c8182815700241c08508812b02ac07e409381a21674083407f821e142203bc1130101016e31c860f1a520e6c2fe4029816a028c0148100808b16bc022403585a601fa019c1531a8e00d2006c033001a319c02d400d801a02ec050809f0366114c17f405b801a03e40068c6903110036006805180c2019404a80398b360aba01ac30d0091003601c83930732024404b80b1090a049c365800d00b6071408e400d8072025c093859b05fe112c3658c691aa60e642428603072602c407a80e5023a07a402880e70766003467a83b3006a0f7c03b80e9028e096400e407781d6024c2f181190fce1004494400d80ee33d40a3825900ba003408bccf90039014617f844b0d9631a408b805101cf0024023811b05b6039a08dc90b06b5) (q (ReplayFast.packedGroup 3 0x1aa002c005017a000409440058002347c007800b0002002400284c7002210542d78101018a04a43508d09199e005c07b8085065602a443c891b09ce243a002c00f0016001c1aa8ca3005200046848ccf061e001467a800103de020c09e818f0196112c22b80d50b61001e007800701620032003c00b001e342405a80a1001207bc0418c59031e0d6c0038c87019d003e000806300ce04a401c400b8002347c00081291a12096c1d88009002a0064319800b05a600d40808085015203fc021400b800204a468480b50762005400c8633199e096c12a8009003a006c005817b0e6a003c09c81010da1002e0c18013029e) (ReplayFast.packedGroup 0 0x28001000e000c002400780e6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21116 : (runProg 6 (evenMask 217) (s21116,get4 s21116 0) p21116).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3962 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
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
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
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
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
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
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6701 := (m.poolC false [51, 53] [30] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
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
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h68 h72 h76 h87 h88 h90 h102 h108 h128
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u79 (R u76 (R u72 Z789 72) 76) 79)
  have u23 := (R u87 Z1129 87)
  have u100 := (R u36 Z1818 36)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u71 := (R u87 (R u79 (R u72 Z334 72) 79) 87)
  have u70 := (R (R (R u72 (R (R Z400 u68 68) u71 71) 72) u80 80) u88 88)
  have u104 := (R (R (R u72 (R (R Z404 u68 68) u71 71) 72) u80 80) u88 88)
  have u95 := (R u127 (R u87 (R u79 Z1599 79) 87) 127)
  have u40 := (R u104 Z2030 104)
  have u6 := (R u70 Z247 70)
  have good : Claims4 f s21116 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5163 u102 102),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1301,(R Z6749 u68 68),Z1301,Z1301⟩,⟨Z2363,Z7727,Z2363,Z2363⟩,(R Z3227 u128 128)⟩,⟨⟨(R u65 Z447 65),(R Z5337 u90 90),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1499 u95 95),(R Z6873 u68 68),(R Z1499 u95 95),(R Z1499 u95 95)⟩,(R u113 Z2571 113),Z3591⟩,⟨⟨(R u15 Z727 15),(R Z5530 u90 90),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1763 u102 102),(R Z7183 u108 108),(R Z1763 u102 102),(R Z1763 u102 102)⟩,Z2797,Z3876⟩,⟨⟨(R Z1018 u88 88),(R Z5968 u68 68),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z2146,Z7395,Z2146,Z2146⟩,(R u127 Z3045 127),Z4552⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5204,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1369,(R (R Z6774 u68 68) u108 108),Z1369,Z1369⟩,⟨(R Z2396 u102 102),Z7758,(R Z2396 u102 102),(R Z2396 u102 102)⟩,(R u63 Z3267 63)⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z5362,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1515,Z7050,Z1515,Z1515⟩,(R u113 Z2634 113),Z3675⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z5575 u90 90),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u36 Z1828 36),Z7227,(R u36 Z1828 36),(R u36 Z1828 36)⟩,(R u127 (R u87 Z2852 87) 127),Z4188⟩,⟨⟨(R u24 Z1077 24),Z6192,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R Z2184 u108 108),(R Z7456 u108 108),(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3093,Z4676⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5261,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1403,(R Z6816 u68 68),Z1403,Z1403⟩,⟨(R Z2478 u40 40),Z7794,(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3451⟩,⟨⟨(R u15 Z619 15),(R Z5388 u102 102),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z1547 u90 90),Z7122,(R Z1547 u90 90),(R Z1547 u90 90)⟩,Z2695,Z3759⟩,⟨⟨(R Z914 u90 90),(R Z5676 u102 102),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R (R Z1946 u6 6) u40 40),(R Z7252 u108 108),(R (R Z1946 u6 6) u40 40),(R (R Z1946 u6 6) u40 40)⟩,(R u113 Z2953 113),Z4304⟩,⟨⟨(R u70 Z1121 70),Z6504,(R u70 Z1121 70),(R u70 Z1121 70)⟩,⟨(R u36 Z2250 36),Z7604,(R u36 Z2250 36),(R u36 Z2250 36)⟩,(R u63 Z3140 63),Z5070⟩⟩,⟨⟨⟨(R u72 (R u70 Z275 70) 72),Z5299,(R u72 (R u70 Z275 70) 72),(R u72 (R u70 Z275 70) 72)⟩,⟨Z1452,(R Z6840 u68 68),Z1452,Z1452⟩,(R u113 Z2536 113),Z3506⟩,⟨⟨Z690,Z5406,Z690,Z690⟩,⟨(R u49 (R u1 Z1669 1) 49),Z7151,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2765,Z3829⟩,⟨⟨Z974,(R Z5798 u102 102),Z974,Z974⟩,⟨Z2110,Z7288,Z2110,Z2110⟩,Z3002,(R Z4436 u102 102)⟩,⟨⟨Z1274,Z6668,Z1274,Z1274⟩,⟨Z2345,Z7686,Z2345,Z2345⟩,Z3196,(R Z5110 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z5179,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1305,(R Z6754 u68 68),Z1305,Z1305⟩,⟨Z2368,Z7733,Z2368,Z2368⟩,(R u63 Z3237 63)⟩,⟨⟨Z459,(R Z5343 u102 102),Z459,Z459⟩,⟨Z1503,(R (R Z6877 u68 68) u108 108),Z1503,Z1503⟩,(R u113 Z2575 113),Z3614⟩,⟨⟨(R u15 Z735 15),(R Z5539 u90 90),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1809,Z7192,Z1809,Z1809⟩,(R Z2803 u102 102),Z3880⟩,⟨⟨(R (R Z1022 u68 68) u88 88),(R (R Z6012 u68 68) u108 108),(R (R Z1022 u68 68) u88 88),(R (R Z1022 u68 68) u88 88)⟩,⟨Z2152,Z7432,Z2152,Z2152⟩,(R u127 Z3056 127),(R Z4606 u102 102)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5224 u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1381,(R Z6782 u68 68),Z1381,Z1381⟩,⟨Z2401,(R Z7762 u108 108),Z2401,Z2401⟩,(R u63 Z3271 63)⟩,⟨⟨(R u79 Z551 79),Z5367,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1519,Z7080,Z1519,Z1519⟩,(R u36 Z2664 36),Z3684⟩,⟨⟨Z864,(R Z5583 u90 90),Z864,Z864⟩,⟨(R u36 Z1838 36),Z7235,(R u36 Z1838 36),(R u36 Z1838 36)⟩,(R u104 Z2888 104),(R Z4200 u90 90)⟩,⟨⟨Z1085,Z6212,Z1085,Z1085⟩,⟨Z2191,(R Z7480 u108 108),Z2191,Z2191⟩,Z3097,Z4692⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),Z5266,(R (R Z139 u68 68) u71 71),(R (R Z139 u68 68) u71 71)⟩,⟨Z1412,(R (R Z6824 u68 68) u108 108),Z1412,Z1412⟩,⟨(R u49 Z2524 49),Z7815,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3456⟩,⟨⟨(R u15 Z634 15),Z5393,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1551 u90 90),Z7128,(R Z1551 u90 90),(R Z1551 u90 90)⟩,(R Z2699 u100 100),Z3763⟩,⟨⟨Z941,(R Z5721 u102 102),Z941,Z941⟩,⟨(R Z2001 u40 40),Z7256,(R Z2001 u40 40),(R Z2001 u40 40)⟩,Z2965,(R Z4372 u90 90)⟩,⟨⟨(R (R (R u87 (R Z1176 u71 71) 87) u88 88) u95 95),Z6540,(R (R (R u87 (R Z1176 u71 71) 87) u88 88) u95 95),(R (R (R u87 (R Z1176 u71 71) 87) u88 88) u95 95)⟩,⟨(R u36 Z2259 36),Z7630,(R u36 Z2259 36),(R u36 Z2259 36)⟩,(R u127 Z3154 127),Z5077⟩⟩,⟨⟨⟨(R u72 (R u70 Z287 70) 72),Z5308,(R u72 (R u70 Z287 70) 72),(R u72 (R u70 Z287 70) 72)⟩,⟨Z1479,(R Z6847 u68 68),Z1479,Z1479⟩,Z2541,Z3545⟩,⟨⟨(R Z696 u6 6),Z5410,(R Z696 u6 6),(R Z696 u6 6)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7162,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2773,Z3847⟩,⟨⟨Z980,(R Z5803 u102 102),Z980,Z980⟩,⟨Z2130,Z7330,Z2130,Z2130⟩,(R Z3013 u90 90),Z4488⟩,⟨⟨(R Z1286 u90 90),Z6703,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2350,(R Z7692 u108 108),Z2350,Z2350⟩,Z3203,(R Z5118 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5195,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1311,(R (R Z6759 u68 68) u108 108),Z1311,Z1311⟩,⟨Z2380,Z7740,Z2380,Z2380⟩,(R u127 Z3254 127)⟩,⟨⟨(R u76 Z489 76),Z5350,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1507,(R Z6881 u68 68),Z1507,Z1507⟩,(R u49 Z2598 49),Z3619⟩,⟨⟨(R (R (R u79 (R Z757 u71 71) 79) u80 80) u95 95),(R (R Z5554 u90 90) u102 102),(R (R (R u79 (R Z757 u71 71) 79) u80 80) u95 95),(R (R (R u79 (R Z757 u71 71) 79) u80 80) u95 95)⟩,⟨(R Z1814 u100 100),Z7200,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u63 Z2814 63),Z3962⟩,⟨⟨Z1048,Z6120,Z1048,Z1048⟩,⟨Z2170,Z7442,Z2170,Z2170⟩,Z3068,Z4636⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z5230 u90 90),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z1392 u95 95),(R Z6790 u68 68),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7772,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3317⟩,⟨⟨(R u76 Z594 76),Z5371,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1530,(R Z7102 u108 108),Z1530,Z1530⟩,Z2669,Z3719⟩,⟨⟨Z887,(R Z5620 u102 102),Z887,Z887⟩,⟨(R Z1919 u102 102),Z7239,(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R u49 Z2920 49),Z4232⟩,⟨⟨Z1094,Z6232,Z1094,Z1094⟩,⟨(R Z2236 u108 108),(R Z7583 u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R (R Z3118 u108 108) u128 128),Z4712⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z5280 u102 102),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1429,(R Z6829 u68 68),Z1429,Z1429⟩,⟨(R u113 Z2528 113),(R Z7843 u108 108),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3491⟩,⟨⟨(R u79 Z648 79),Z5397,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z7134,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u113 Z2727 113),Z3774⟩,⟨⟨Z951,Z5735,Z951,Z951⟩,⟨(R u104 Z2009 104),Z7264,(R u104 Z2009 104),(R u104 Z2009 104)⟩,Z2980,(R Z4400 u90 90)⟩,⟨⟨(R u24 Z1195 24),Z6564,(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2319,Z7640,Z2319,Z2319⟩,(R u127 Z3165 127),Z5083⟩⟩,⟨⟨⟨Z406,(R Z5328 u90 90),Z406,Z406⟩,⟨Z1483,(R Z6854 u68 68),Z1483,Z1483⟩,(R u49 Z2547 49),Z3553⟩,⟨⟨(R u70 Z705 70),Z5414,(R u70 Z705 70),(R u70 Z705 70)⟩,⟨(R u36 Z1723 36),Z7168,(R u36 Z1723 36),(R u36 Z1723 36)⟩,Z2778,Z3861⟩,⟨⟨(R u24 Z987 24),(R Z5809 u102 102),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2136,Z7343,Z2136,Z2136⟩,(R Z3017 u90 90),(R Z4520 u102 102)⟩,⟨⟨Z1292,(R Z6738 u68 68),Z1292,Z1292⟩,⟨Z2354,(R Z7700 u108 108),Z2354,Z2354⟩,Z3213,(R Z5139 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5200,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1363,(R Z6763 u68 68),Z1363,Z1363⟩,⟨Z2387,Z7746,Z2387,Z2387⟩,(R u127 Z3260 127)⟩,⟨⟨(R Z510 u90 90),Z5356,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1511,Z7042,Z1511,Z1511⟩,(R u113 Z2623 113),Z3637⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5564 u90 90),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u36 Z1821 36),(R Z7222 u108 108),(R u36 Z1821 36),(R u36 Z1821 36)⟩,(R u127 Z2846 127),Z4168⟩,⟨⟨Z1057,Z6148,Z1057,Z1057⟩,⟨Z2180,(R Z7448 u108 108),Z2180,Z2180⟩,Z3086,Z4656⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5244,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1396,(R Z6809 u68 68),Z1396,Z1396⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7787 u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3328⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u108 108),(R Z5384 u102 102),(R (R u76 (R Z615 u68 68) 76) u108 108),(R (R u76 (R Z615 u68 68) 76) u108 108)⟩,⟨Z1540,Z7107,Z1540,Z1540⟩,Z2686,Z3738⟩,⟨⟨Z906,Z5658,Z906,Z906⟩,⟨Z1929,Z7246,Z1929,Z1929⟩,(R u113 Z2943 113),(R Z4280 u102 102)⟩,⟨⟨Z1111,Z6420,Z1111,Z1111⟩,⟨Z2241,Z7594,Z2241,Z2241⟩,(R (R Z3123 u108 108) u128 128),(R Z5059 u90 90)⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),(R Z5284 u102 102),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u76 Z1439 76),(R Z6835 u68 68),(R u76 Z1439 76),(R u76 Z1439 76)⟩,(R u113 Z2532 113),Z3498⟩,⟨⟨(R u79 Z659 79),Z5402,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R (R Z1655 u80 80) u95 95) u128 128),Z7142,(R (R (R Z1655 u80 80) u95 95) u128 128),(R (R (R Z1655 u80 80) u95 95) u128 128)⟩,(R u113 Z2744 113),Z3817⟩,⟨⟨Z967,Z5751,Z967,Z967⟩,⟨(R u104 (R u72 Z2076 72) 104),Z7270,(R u104 (R u72 Z2076 72) 104),(R u104 (R u72 Z2076 72) 104)⟩,Z2990,(R Z4414 u90 90)⟩,⟨⟨(R u24 (R (R Z1205 u8 8) u23 23) 24),(R Z6612 u108 108),(R u24 (R (R Z1205 u8 8) u23 23) 24),(R u24 (R (R Z1205 u8 8) u23 23) 24)⟩,⟨Z2340,(R Z7655 u108 108),Z2340,Z2340⟩,Z3184,Z5087⟩⟩,⟨⟨⟨(R u65 Z437 65),(R Z5333 u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1494 u95 95),(R Z6860 u68 68),(R Z1494 u95 95),(R Z1494 u95 95)⟩,(R u49 Z2551 49),Z3572⟩,⟨⟨(R u70 Z715 70),(R Z5519 u90 90),(R u70 Z715 70),(R u70 Z715 70)⟩,⟨Z1758,Z7176,Z1758,Z1758⟩,Z2788,Z3868⟩,⟨⟨Z1000,(R Z5813 u102 102),Z1000,Z1000⟩,⟨Z2141,(R Z7365 u108 108),Z2141,Z2141⟩,(R u63 Z3024 63),Z4536⟩,⟨⟨Z1296,(R Z6745 u68 68),Z1296,Z1296⟩,⟨Z2358,Z7710,Z2358,Z2358⟩,Z3223,(R Z5159 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5164 u102 102),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1302,(R Z6751 u68 68),Z1302,Z1302⟩,⟨Z2364,Z7728,Z2364,Z2364⟩,(R Z3229 u128 128)⟩,⟨⟨(R u65 Z449 65),(R Z5338 u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1500,(R (R Z6874 u68 68) u108 108),Z1500,Z1500⟩,(R u113 Z2572 113),Z3593⟩,⟨⟨(R u15 Z728 15),(R Z5531 u90 90),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1765,Z7185,Z1765,Z1765⟩,(R Z2800 u102 102),Z3877⟩,⟨⟨(R (R Z1019 u68 68) u88 88),(R Z5992 u68 68),(R (R Z1019 u68 68) u88 88),(R (R Z1019 u68 68) u88 88)⟩,⟨Z2147,Z7397,Z2147,Z2147⟩,(R u127 Z3049 127),(R Z4596 u102 102)⟩⟩,⟨⟨⟨Z35,Z5205,Z35,Z35⟩,⟨Z1370,(R Z6776 u68 68),Z1370,Z1370⟩,⟨Z2397,(R Z7759 u108 108),Z2397,Z2397⟩,(R u63 Z3268 63)⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z5364 u102 102),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1516,Z7051,Z1516,Z1516⟩,(R u113 Z2635 113),Z3679⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5577 u90 90),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u36 Z1832 36),Z7228,(R u36 Z1832 36),(R u36 Z1832 36)⟩,Z2859,Z4190⟩,⟨⟨(R u24 Z1078 24),Z6196,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨(R Z2185 u108 108),Z7458,(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3094,Z4680⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5262,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1405,(R Z6817 u68 68),Z1405,Z1405⟩,⟨(R Z2479 u40 40),Z7795,(R Z2479 u40 40),(R Z2479 u40 40)⟩,Z3452⟩,⟨⟨(R u15 Z620 15),(R Z5389 u102 102),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R Z1548 u90 90),Z7125,(R Z1548 u90 90),(R Z1548 u90 90)⟩,(R Z2696 u100 100),Z3760⟩,⟨⟨(R Z915 u90 90),(R Z5679 u102 102),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R Z1948 u6 6) u40 40),Z7253,(R (R Z1948 u6 6) u40 40),(R (R Z1948 u6 6) u40 40)⟩,(R u113 Z2955 113),Z4306⟩,⟨⟨(R u70 Z1122 70),Z6512,(R u70 Z1122 70),(R u70 Z1122 70)⟩,⟨(R u36 Z2253 36),Z7610,(R u36 Z2253 36),(R u36 Z2253 36)⟩,(R u127 Z3151 127),(R Z5074 u90 90)⟩⟩,⟨⟨⟨(R u72 (R u70 Z276 70) 72),Z5300,(R u72 (R u70 Z276 70) 72),(R u72 (R u70 Z276 70) 72)⟩,⟨Z1470,(R (R Z6843 u68 68) u108 108),Z1470,Z1470⟩,(R u113 Z2537 113),Z3517⟩,⟨⟨(R Z692 u6 6),Z5407,(R Z692 u6 6),(R Z692 u6 6)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z7158 u108 108),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2767,Z3830⟩,⟨⟨(R u24 Z975 24),(R Z5799 u102 102),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z2112,Z7290,Z2112,Z2112⟩,Z3003,Z4448⟩,⟨⟨(R Z1282 u90 90),Z6672,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2347,Z7687,Z2347,Z2347⟩,Z3197,(R Z5111 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5183,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1306,(R Z6755 u68 68),Z1306,Z1306⟩,⟨Z2375,(R Z7736 u108 108),Z2375,Z2375⟩,(R u63 Z3241 63)⟩,⟨⟨Z478,Z5345,Z478,Z478⟩,⟨Z1504,(R Z6878 u68 68),Z1504,Z1504⟩,(R u113 Z2576 113),Z3615⟩,⟨⟨(R u79 Z747 79),(R Z5540 u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1811,Z7193,Z1811,Z1811⟩,(R Z2804 u102 102),Z3881⟩,⟨⟨Z1023,(R Z6016 u68 68),Z1023,Z1023⟩,⟨Z2156,Z7434,Z2156,Z2156⟩,(R u127 Z3057 127),(R Z4612 u102 102)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5226 u90 90) u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1387,(R Z6783 u68 68),Z1387,Z1387⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7766,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u63 Z3272 63)⟩,⟨⟨(R u79 Z555 79),Z5368,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1520,Z7096,Z1520,Z1520⟩,Z2665,Z3686⟩,⟨⟨Z875,(R Z5584 u90 90),Z875,Z875⟩,⟨Z1871,Z7236,Z1871,Z1871⟩,(R u104 Z2891 104),Z4212⟩,⟨⟨(R u24 Z1087 24),(R Z6216 u108 108),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2192,(R Z7481 u108 108),Z2192,Z2192⟩,Z3101,Z4696⟩⟩,⟨⟨⟨(R u36 Z151 36),Z5267,(R u36 Z151 36),(R u36 Z151 36)⟩,⟨(R u76 Z1426 76),(R Z6825 u68 68),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u113 Z2525 113),Z7817,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3458⟩,⟨⟨(R u79 Z645 79),Z5394,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1552 u90 90),Z7131,(R Z1552 u90 90),(R Z1552 u90 90)⟩,(R u49 Z2706 49),Z3764⟩,⟨⟨(R u87 Z948 87),(R Z5722 u102 102),(R u87 Z948 87),(R u87 Z948 87)⟩,⟨(R Z2002 u40 40),(R Z7260 u108 108),(R Z2002 u40 40),(R Z2002 u40 40)⟩,Z2972,(R Z4380 u90 90)⟩,⟨⟨(R (R (R u87 (R Z1179 u71 71) 87) u88 88) u95 95),(R Z6552 u108 108),(R (R (R u87 (R Z1179 u71 71) 87) u88 88) u95 95),(R (R (R u87 (R Z1179 u71 71) 87) u88 88) u95 95)⟩,⟨Z2300,Z7631,Z2300,Z2300⟩,(R u127 Z3162 127),(R Z5079 u102 102)⟩⟩,⟨⟨⟨(R (R u70 Z298 70) u102 102),Z5310,(R (R u70 Z298 70) u102 102),(R (R u70 Z298 70) u102 102)⟩,⟨Z1480,(R Z6848 u68 68),Z1480,Z1480⟩,(R u49 Z2544 49),Z3546⟩,⟨⟨(R Z697 u6 6),Z5411,(R Z697 u6 6),(R Z697 u6 6)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7164 u108 108),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2775,Z3854⟩,⟨⟨(R u24 Z981 24),(R Z5806 u102 102),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z2131,Z7332,Z2131,Z2131⟩,(R Z3014 u90 90),Z4492⟩,⟨⟨Z1287,(R Z6731 u68 68),Z1287,Z1287⟩,⟨Z2351,Z7694,Z2351,Z2351⟩,Z3208,Z5127⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5196,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1341,(R Z6760 u68 68),Z1341,Z1341⟩,⟨Z2381,Z7742,Z2381,Z2381⟩,(R u127 Z3255 127)⟩,⟨⟨(R u76 Z496 76),Z5351,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1508,(R Z6882 u68 68),Z1508,Z1508⟩,(R u49 Z2610 49),Z3620⟩,⟨⟨(R u15 Z761 15),(R (R Z5555 u90 90) u102 102),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1815 u100 100),Z7216,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u127 Z2834 127),Z4148⟩,⟨⟨(R u87 Z1051 87),Z6128,(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨Z2171,Z7443,Z2171,Z2171⟩,Z3071,Z4640⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z5232 u90 90),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z1393 u95 95),(R Z6791 u68 68),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z7773,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3320⟩,⟨⟨(R (R u76 (R Z612 u68 68) 76) u80 80),Z5372,(R (R u76 (R Z612 u68 68) 76) u80 80),(R (R u76 (R Z612 u68 68) 76) u80 80)⟩,⟨Z1534,Z7104,Z1534,Z1534⟩,Z2678,Z3722⟩,⟨⟨Z888,(R Z5621 u102 102),Z888,Z888⟩,⟨(R Z1920 u102 102),Z7240,(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R u49 Z2921 49),Z4240⟩,⟨⟨Z1107,(R Z6276 u108 108),Z1107,Z1107⟩,⟨(R Z2237 u108 108),Z7586,(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R Z3119 u128 128),Z4716⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z5281 u102 102),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u76 Z1430 76),(R Z6830 u68 68),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u113 Z2529 113),(R Z7846 u108 108),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3493⟩,⟨⟨(R u79 Z656 79),Z5399,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1606,Z7135,Z1606,Z1606⟩,(R u113 Z2731 113),Z3794⟩,⟨⟨(R u87 Z960 87),Z5740,(R u87 Z960 87),(R u87 Z960 87)⟩,⟨(R Z2029 u71 71),(R Z7267 u108 108),(R Z2029 u71 71),(R Z2029 u71 71)⟩,Z2981,(R Z4408 u90 90)⟩,⟨⟨(R u24 Z1197 24),Z6572,(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2326,Z7641,Z2326,Z2326⟩,(R u127 Z3166 127),Z5084⟩⟩,⟨⟨⟨(R u1 Z415 1),(R Z5329 u90 90),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1490,(R Z6855 u68 68),Z1490,Z1490⟩,(R u49 Z2548 49),Z3557⟩,⟨⟨(R u70 Z706 70),Z5415,(R u70 Z706 70),(R u70 Z706 70)⟩,⟨(R u36 Z1725 36),Z7170,(R u36 Z1725 36),(R u36 Z1725 36)⟩,Z2779,Z3863⟩,⟨⟨(R u24 Z988 24),(R Z5810 u102 102),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2138,Z7353,Z2138,Z2138⟩,Z3018,Z4524⟩,⟨⟨Z1293,(R Z6739 u68 68),Z1293,Z1293⟩,⟨Z2355,Z7701,Z2355,Z2355⟩,Z3220,Z5147⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5201,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1364,(R Z6766 u68 68),Z1364,Z1364⟩,⟨Z2390,(R Z7754 u108 108),Z2390,Z2390⟩,(R (R u127 (R Z3263 u95 95) 127) u128 128)⟩,⟨⟨Z512,Z5358,Z512,Z512⟩,⟨Z1512,Z7043,Z1512,Z1512⟩,(R u113 Z2624 113),Z3639⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5569 u90 90),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u36 Z1822 36),Z7224,(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R u127 (R u87 Z2847 87) 127),Z4172⟩,⟨⟨(R u87 Z1063 87),Z6168,(R u87 Z1063 87),(R u87 Z1063 87)⟩,⟨Z2181,Z7450,Z2181,Z2181⟩,Z3087,Z4660⟩⟩,⟨⟨⟨Z88,Z5247,Z88,Z88⟩,⟨Z1398,(R Z6812 u68 68),Z1398,Z1398⟩,⟨(R Z2475 u40 40),(R Z7788 u108 108),(R Z2475 u40 40),(R Z2475 u40 40)⟩,Z3352⟩,⟨⟨(R (R (R u76 (R Z616 u68 68) 76) u80 80) u108 108),(R Z5385 u102 102),(R (R (R u76 (R Z616 u68 68) 76) u80 80) u108 108),(R (R (R u76 (R Z616 u68 68) 76) u80 80) u108 108)⟩,⟨Z1541,Z7114,Z1541,Z1541⟩,Z2688,Z3739⟩,⟨⟨(R Z911 u90 90),Z5659,(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1930,Z7247,Z1930,Z1930⟩,(R u113 Z2946 113),Z4301⟩,⟨⟨(R u70 Z1112 70),Z6428,(R u70 Z1112 70),(R u70 Z1112 70)⟩,⟨(R u36 Z2244 36),Z7596,(R u36 Z2244 36),(R u36 Z2244 36)⟩,Z3124,Z5062⟩⟩,⟨⟨⟨(R u65 Z237 65),Z5289,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u76 Z1440 76),(R Z6836 u68 68),(R u76 Z1440 76),(R u76 Z1440 76)⟩,(R u113 Z2533 113),Z3500⟩,⟨⟨(R u79 Z660 79),Z5403,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R (R (R Z1656 u80 80) u88 88) u95 95) u128 128),Z7144,(R (R (R (R Z1656 u80 80) u88 88) u95 95) u128 128),(R (R (R (R Z1656 u80 80) u88 88) u95 95) u128 128)⟩,(R u113 Z2745 113),Z3823⟩,⟨⟨Z970,(R Z5791 u102 102),Z970,Z970⟩,⟨(R u104 (R (R Z2077 u100 100) u102 102) 104),(R Z7284 u108 108),(R u104 (R (R Z2077 u100 100) u102 102) 104),(R u104 (R (R Z2077 u100 100) u102 102) 104)⟩,Z2992,(R Z4415 u90 90)⟩,⟨⟨Z1235,Z6624,Z1235,Z1235⟩,⟨Z2342,Z7658,Z2342,Z2342⟩,Z3190,(R Z5103 u90 90)⟩⟩,⟨⟨⟨(R u65 Z440 65),(R Z5334 u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1495 u95 95),(R Z6861 u68 68),(R Z1495 u95 95),(R Z1495 u95 95)⟩,(R u113 Z2568 113),Z3575⟩,⟨⟨(R u70 Z717 70),(R Z5521 u90 90),(R u70 Z717 70),(R u70 Z717 70)⟩,⟨(R (R Z1759 u100 100) u102 102),Z7177,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,Z2790,Z3873⟩,⟨⟨Z1005,(R Z5816 u102 102),Z1005,Z1005⟩,⟨Z2143,Z7368,Z2143,Z2143⟩,(R u63 Z3025 63),Z4540⟩,⟨⟨Z1297,(R Z6746 u68 68),Z1297,Z1297⟩,⟨Z2360,(R Z7724 u108 108),Z2360,Z2360⟩,(R Z3224 u128 128),(R Z5160 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z5174,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1303,(R Z6752 u68 68),Z1303,Z1303⟩,⟨Z2366,Z7730,Z2366,Z2366⟩,(R u63 Z3232 63)⟩,⟨⟨(R u65 Z450 65),(R Z5339 u90 90),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1501,(R (R Z6875 u68 68) u108 108),Z1501,Z1501⟩,(R u113 Z2573 113),Z3595⟩,⟨⟨(R u15 Z731 15),(R (R Z5533 u90 90) u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u36 Z1770 36),Z7186,(R u36 Z1770 36),(R u36 Z1770 36)⟩,Z2801,Z3878⟩,⟨⟨(R Z1020 u68 68),(R Z5996 u68 68),(R Z1020 u68 68),(R Z1020 u68 68)⟩,⟨Z2150,Z7421,Z2150,Z2150⟩,(R u127 Z3050 127),(R Z4600 u102 102)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5206,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1375,(R Z6777 u68 68),Z1375,Z1375⟩,⟨(R Z2398 u102 102),(R Z7760 u108 108),(R Z2398 u102 102),(R Z2398 u102 102)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z5365,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1517,Z7052,Z1517,Z1517⟩,(R u113 Z2636 113),Z3680⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5579 u90 90),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u36 Z1833 36),Z7229,(R u36 Z1833 36),(R u36 Z1833 36)⟩,(R u24 Z2872 24),Z4191⟩,⟨⟨(R u24 Z1080 24),Z6200,(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨(R Z2186 u108 108),Z7459,(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3095,Z4684⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5263,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1407,(R Z6819 u68 68),Z1407,Z1407⟩,⟨(R (R (R Z2503 u80 80) u108 108) u128 128),(R Z7809 u108 108),(R (R (R Z2503 u80 80) u108 108) u128 128),(R (R (R Z2503 u80 80) u108 108) u128 128)⟩,Z3454⟩,⟨⟨(R u15 Z621 15),Z5390,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1549 u90 90),Z7126,(R Z1549 u90 90),(R Z1549 u90 90)⟩,(R Z2697 u100 100),Z3761⟩,⟨⟨Z917,(R Z5718 u102 102),Z917,Z917⟩,⟨(R (R Z1950 u6 6) u40 40),Z7254,(R (R Z1950 u6 6) u40 40),(R (R Z1950 u6 6) u40 40)⟩,(R u113 Z2956 113),Z4308⟩,⟨⟨(R Z1124 u88 88),(R Z6516 u108 108),(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨Z2254,(R Z7624 u108 108),Z2254,Z2254⟩,(R u127 Z3152 127),Z5075⟩⟩,⟨⟨⟨(R u72 (R u70 Z284 70) 72),Z5301,(R u72 (R u70 Z284 70) 72),(R u72 (R u70 Z284 70) 72)⟩,⟨Z1471,(R Z6845 u68 68),Z1471,Z1471⟩,(R u113 Z2539 113),Z3519⟩,⟨⟨Z694,Z5408,Z694,Z694⟩,⟨(R u49 (R u1 Z1679 1) 49),Z7159,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2768,Z3831⟩,⟨⟨(R u24 Z976 24),(R Z5801 u102 102),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2115,Z7291,Z2115,Z2115⟩,Z3005,Z4456⟩,⟨⟨(R Z1283 u90 90),(R Z6680 u108 108),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2348,Z7688,Z2348,Z2348⟩,Z3200,(R Z5113 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5187,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1307,(R Z6756 u68 68),Z1307,Z1307⟩,⟨Z2377,Z7738,Z2377,Z2377⟩,(R u63 Z3247 63)⟩,⟨⟨(R Z481 u12 12),Z5348,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1505,(R Z6879 u68 68),Z1505,Z1505⟩,(R u113 Z2577 113),Z3616⟩,⟨⟨(R u79 Z750 79),(R Z5541 u90 90),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1812 u100 100),(R Z7197 u108 108),(R Z1812 u100 100),(R Z1812 u100 100)⟩,(R Z2805 u102 102),Z3882⟩,⟨⟨(R Z1045 u23 23),(R Z6020 u68 68),(R Z1045 u23 23),(R Z1045 u23 23)⟩,⟨Z2168,Z7435,Z2168,Z2168⟩,(R u127 Z3062 127),(R Z4616 u102 102)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5227 u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1389 u95 95),(R Z6784 u68 68),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7767,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u79 Z556 79),Z5369,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1528,Z7097,Z1528,Z1528⟩,(R u36 Z2666 36),Z3697⟩,⟨⟨Z885,(R Z5585 u90 90),Z885,Z885⟩,⟨Z1873,Z7237,Z1873,Z1873⟩,(R u104 Z2897 104),(R Z4220 u102 102)⟩,⟨⟨(R u24 Z1089 24),Z6220,(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2214,Z7486,Z2214,Z2214⟩,Z3106,Z4700⟩⟩,⟨⟨⟨(R u36 Z157 36),(R Z5278 u102 102),(R u36 Z157 36),(R u36 Z157 36)⟩,⟨Z1427,(R Z6826 u68 68),Z1427,Z1427⟩,⟨(R u113 Z2526 113),(R Z7835 u108 108),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3488⟩,⟨⟨(R u79 Z646 79),Z5395,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z7132 u108 108),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u49 Z2707 49),Z3765⟩,⟨⟨(R u87 Z949 87),(R Z5724 u102 102),(R u87 Z949 87),(R u87 Z949 87)⟩,⟨(R u104 Z2004 104),Z7262,(R u104 Z2004 104),(R u104 Z2004 104)⟩,Z2977,(R (R Z4388 u90 90) u102 102)⟩,⟨⟨(R (R (R u87 (R Z1180 u71 71) 87) u88 88) u95 95),Z6556,(R (R (R u87 (R Z1180 u71 71) 87) u88 88) u95 95),(R (R (R u87 (R Z1180 u71 71) 87) u88 88) u95 95)⟩,⟨Z2317,Z7632,Z2317,Z2317⟩,(R u127 Z3163 127),Z5080⟩⟩,⟨⟨⟨(R u15 Z315 15),Z5311,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1481,(R (R Z6851 u68 68) u108 108),Z1481,Z1481⟩,(R u49 Z2545 49),Z3547⟩,⟨⟨(R u70 Z702 70),Z5412,(R u70 Z702 70),(R u70 Z702 70)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7165 u108 108),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2776,Z3858⟩,⟨⟨(R u24 Z982 24),(R Z5807 u102 102),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z2133,Z7339,Z2133,Z2133⟩,(R Z3015 u90 90),Z4500⟩,⟨⟨Z1289,(R Z6732 u68 68),Z1289,Z1289⟩,⟨Z2352,Z7695,Z2352,Z2352⟩,Z3209,(R Z5129 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5197,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1343,(R Z6761 u68 68),Z1343,Z1343⟩,⟨Z2384,(R Z7743 u108 108),Z2384,Z2384⟩,(R u127 Z3257 127)⟩,⟨⟨(R u76 Z498 76),Z5352,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1509,(R Z6883 u68 68),Z1509,Z1509⟩,(R u113 Z2621 113),Z3633⟩,⟨⟨(R u15 Z762 15),(R (R Z5557 u90 90) u102 102),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1817,Z7217,Z1817,Z1817⟩,(R u127 Z2837 127),(R Z4156 u102 102)⟩,⟨⟨(R u87 Z1052 87),Z6132,(R u87 Z1052 87),(R u87 Z1052 87)⟩,⟨Z2172,Z7444,Z2172,Z2172⟩,Z3075,Z4648⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5233 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1394,(R Z6792 u68 68),Z1394,Z1394⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7774,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3324⟩,⟨⟨(R (R (R u76 (R Z613 u68 68) 76) u80 80) u108 108),(R Z5382 u102 102),(R (R (R u76 (R Z613 u68 68) 76) u80 80) u108 108),(R (R (R u76 (R Z613 u68 68) 76) u80 80) u108 108)⟩,⟨Z1535,Z7105,Z1535,Z1535⟩,Z2680,Z3733⟩,⟨⟨Z889,(R Z5624 u102 102),Z889,Z889⟩,⟨(R Z1922 u102 102),(R Z7243 u108 108),(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R u49 Z2932 49),Z4244⟩,⟨⟨(R u70 Z1108 70),Z6328,(R u70 Z1108 70),(R u70 Z1108 70)⟩,⟨(R Z2238 u108 108),Z7587,(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R (R Z3120 u108 108) u128 128),Z4720⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),(R Z5282 u102 102),(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R u76 Z1437 76),(R Z6831 u68 68),(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨(R u113 Z2530 113),(R Z7847 u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3495⟩,⟨⟨(R u79 Z657 79),Z5400,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u24 Z1617 24),Z7136,(R u24 Z1617 24),(R u24 Z1617 24)⟩,(R u113 Z2732 113),Z3810⟩,⟨⟨(R u87 Z961 87),Z5749,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u104 (R u72 Z2065 72) 104),Z7268,(R u104 (R u72 Z2065 72) 104),(R u104 (R u72 Z2065 72) 104)⟩,Z2984,(R Z4412 u90 90)⟩,⟨⟨(R u24 Z1200 24),(R Z6584 u108 108),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2327,Z7642,Z2327,Z2327⟩,Z3175,Z5085⟩⟩,⟨⟨⟨(R u1 Z426 1),(R (R Z5331 u90 90) u102 102),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1492,(R (R Z6858 u68 68) u108 108),Z1492,Z1492⟩,(R u49 Z2549 49),Z3560⟩,⟨⟨Z707,Z5416,Z707,Z707⟩,⟨(R u36 Z1728 36),Z7171,(R u36 Z1728 36),(R u36 Z1728 36)⟩,Z2781,Z3864⟩,⟨⟨(R u24 Z989 24),(R Z5811 u102 102),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2139,(R Z7357 u108 108),Z2139,Z2139⟩,(R u63 Z3019 63),Z4528⟩,⟨⟨Z1294,(R Z6740 u68 68),Z1294,Z1294⟩,⟨Z2356,Z7702,Z2356,Z2356⟩,Z3221,(R Z5157 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5202,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1366,(R Z6767 u68 68),Z1366,Z1366⟩,⟨Z2393,Z7755,Z2393,Z2393⟩,(R u63 Z3265 63)⟩,⟨⟨(R u15 Z531 15),Z5359,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1513,Z7044,Z1513,Z1513⟩,(R u113 Z2632 113),Z3641⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5570 u90 90),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u36 Z1826 36),Z7225,(R u36 Z1826 36),(R u36 Z1826 36)⟩,(R u127 Z2849 127),Z4176⟩,⟨⟨Z1074,Z6172,Z1074,Z1074⟩,⟨Z2182,Z7451,Z2182,Z2182⟩,Z3091,Z4664⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5259 u102 102),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1399,(R (R Z6813 u68 68) u108 108),Z1399,Z1399⟩,⟨(R Z2476 u40 40),(R Z7789 u108 108),(R Z2476 u40 40),(R Z2476 u40 40)⟩,Z3357⟩,⟨⟨(R (R (R u76 (R Z617 u68 68) 76) u80 80) u108 108),(R Z5386 u102 102),(R (R (R u76 (R Z617 u68 68) 76) u80 80) u108 108),(R (R (R u76 (R Z617 u68 68) 76) u80 80) u108 108)⟩,⟨Z1542,Z7118,Z1542,Z1542⟩,Z2691,Z3756⟩,⟨⟨(R Z912 u90 90),Z5662,(R Z912 u90 90),(R Z912 u90 90)⟩,⟨Z1932,Z7248,Z1932,Z1932⟩,(R u113 Z2947 113),Z4302⟩,⟨⟨(R u70 Z1119 70),Z6448,(R u70 Z1119 70),(R u70 Z1119 70)⟩,⟨(R u36 Z2247 36),(R Z7600 u108 108),(R u36 Z2247 36),(R u36 Z2247 36)⟩,(R u63 Z3127 63),(R Z5064 u102 102)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5290,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1442 u90 90),(R Z6837 u68 68),(R Z1442 u90 90),(R Z1442 u90 90)⟩,(R u113 Z2534 113),Z3501⟩,⟨⟨Z669,Z5404,Z669,Z669⟩,⟨(R (R (R (R Z1657 u80 80) u88 88) u95 95) u128 128),Z7149,(R (R (R (R Z1657 u80 80) u88 88) u95 95) u128 128),(R (R (R (R Z1657 u80 80) u88 88) u95 95) u128 128)⟩,Z2753,Z3827⟩,⟨⟨(R u24 Z971 24),(R Z5792 u102 102),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z2083,(R Z7285 u108 108),Z2083,Z2083⟩,Z2994,(R Z4416 u90 90)⟩,⟨⟨Z1236,Z6628,Z1236,Z1236⟩,⟨Z2343,(R Z7680 u108 108),Z2343,Z2343⟩,Z3194,(R Z5104 u90 90)⟩⟩,⟨⟨⟨(R u65 Z441 65),(R Z5335 u90 90),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1496 u95 95),(R Z6862 u68 68),(R Z1496 u95 95),(R Z1496 u95 95)⟩,(R u113 Z2569 113),Z3578⟩,⟨⟨(R Z720 u80 80),(R (R Z5523 u90 90) u102 102),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R (R Z1760 u100 100) u102 102),Z7178,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,Z2792,Z3874⟩,⟨⟨Z1011,Z5843,Z1011,Z1011⟩,⟨Z2144,(R Z7372 u108 108),Z2144,Z2144⟩,(R u63 Z3031 63),Z4544⟩,⟨⟨Z1298,(R Z6747 u68 68),Z1298,Z1298⟩,⟨Z2361,(R Z7725 u108 108),Z2361,Z2361⟩,(R Z3225 u128 128),(R Z5161 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z5178,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1304,(R Z6753 u68 68),Z1304,Z1304⟩,⟨Z2367,Z7732,Z2367,Z2367⟩,(R u63 Z3233 63)⟩,⟨⟨(R u65 Z452 65),Z5341,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1502,(R (R Z6876 u68 68) u108 108),Z1502,Z1502⟩,(R u113 Z2574 113),Z3613⟩,⟨⟨(R u15 Z732 15),(R Z5535 u90 90),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1783,Z7191,Z1783,Z1783⟩,(R Z2802 u102 102),Z3879⟩,⟨⟨(R (R Z1021 u68 68) u88 88),(R Z6000 u68 68),(R (R Z1021 u68 68) u88 88),(R (R Z1021 u68 68) u88 88)⟩,⟨Z2151,Z7423,Z2151,Z2151⟩,(R u127 Z3051 127),(R Z4604 u102 102)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5207,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1376,(R Z6778 u68 68),Z1376,Z1376⟩,⟨(R Z2400 u102 102),(R Z7761 u108 108),(R Z2400 u102 102),(R Z2400 u102 102)⟩,(R u63 Z3270 63)⟩,⟨⟨(R u79 Z550 79),Z5366,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1518,Z7066,Z1518,Z1518⟩,Z2647,Z3683⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5582 u90 90),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u36 Z1834 36),Z7230,(R u36 Z1834 36),(R u36 Z1834 36)⟩,(R Z2880 u40 40),Z4192⟩,⟨⟨Z1083,Z6204,Z1083,Z1083⟩,⟨(R Z2188 u108 108),Z7460,(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3096,Z4688⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5265,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1409,(R Z6821 u68 68),Z1409,Z1409⟩,⟨(R u49 Z2510 49),Z7813,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3455⟩,⟨⟨(R u15 Z622 15),Z5391,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1550,Z7127,Z1550,Z1550⟩,(R Z2698 u100 100),Z3762⟩,⟨⟨(R Z940 u23 23),(R Z5720 u102 102),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z1989,Z7255,Z1989,Z1989⟩,(R u113 Z2958 113),Z4312⟩,⟨⟨(R u87 Z1168 87),Z6536,(R u87 Z1168 87),(R u87 Z1168 87)⟩,⟨(R u36 Z2256 36),(R Z7626 u108 108),(R u36 Z2256 36),(R u36 Z2256 36)⟩,(R u127 Z3153 127),Z5076⟩⟩,⟨⟨⟨(R u72 (R u70 Z285 70) 72),Z5304,(R u72 (R u70 Z285 70) 72),(R u72 (R u70 Z285 70) 72)⟩,⟨Z1478,(R Z6846 u68 68),Z1478,Z1478⟩,(R u113 Z2540 113),Z3521⟩,⟨⟨(R Z695 u6 6),Z5409,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7161,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2769,Z3842⟩,⟨⟨(R u24 Z977 24),(R Z5802 u102 102),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2121,Z7292,Z2121,Z2121⟩,Z3008,Z4472⟩,⟨⟨(R Z1285 u90 90),Z6701,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2349,Z7691,Z2349,Z2349⟩,Z3201,(R Z5114 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5194 u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1308,(R Z6758 u68 68),Z1308,Z1308⟩,⟨Z2378,Z7739,Z2378,Z2378⟩,(R u127 Z3253 127)⟩,⟨⟨(R u76 Z486 76),Z5349,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1506,(R Z6880 u68 68),Z1506,Z1506⟩,Z2593,Z3618⟩,⟨⟨(R u79 Z753 79),(R (R Z5552 u90 90) u102 102),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1813 u100 100),Z7199,(R Z1813 u100 100),(R Z1813 u100 100)⟩,Z2806,Z3884⟩,⟨⟨(R Z1046 u23 23),Z6104,(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z2169,Z7441,Z2169,Z2169⟩,(R u127 Z3063 127),Z4624⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z5228 u90 90),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z1390 u95 95),(R (R Z6788 u68 68) u108 108),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7771 u108 108),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u63 Z3274 63)⟩,⟨⟨(R u79 Z557 79),Z5370,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1529,Z7098,Z1529,Z1529⟩,(R u36 Z2667 36),Z3716⟩,⟨⟨Z886,(R Z5586 u90 90),Z886,Z886⟩,⟨(R Z1918 u102 102),Z7238,(R Z1918 u102 102),(R Z1918 u102 102)⟩,(R (R Z2907 u88 88) u128 128),Z4224⟩,⟨⟨(R u24 Z1091 24),Z6228,(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2229,Z7488,Z2229,Z2229⟩,Z3112,Z4708⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),(R Z5279 u102 102),(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨(R u76 Z1428 76),(R Z6827 u68 68),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R u113 Z2527 113),(R Z7836 u108 108),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3489⟩,⟨⟨(R u79 Z647 79),Z5396,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z7133,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u49 Z2719 49),Z3767⟩,⟨⟨(R u87 Z950 87),Z5729,(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R u104 Z2006 104),Z7263,(R u104 Z2006 104),(R u104 Z2006 104)⟩,Z2978,(R Z4392 u90 90)⟩,⟨⟨(R u24 Z1193 24),Z6560,(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨Z2318,Z7633,Z2318,Z2318⟩,(R u127 Z3164 127),Z5082⟩⟩,⟨⟨⟨(R u15 Z318 15),(R Z5327 u90 90),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1482,(R Z6853 u68 68),Z1482,Z1482⟩,(R u49 Z2546 49),Z3551⟩,⟨⟨Z704,Z5413,Z704,Z704⟩,⟨Z1712,(R Z7166 u108 108),Z1712,Z1712⟩,Z2777,Z3860⟩,⟨⟨(R u24 Z983 24),(R Z5808 u102 102),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z2135,Z7341,Z2135,Z2135⟩,(R Z3016 u90 90),(R Z4518 u102 102)⟩,⟨⟨Z1290,(R Z6735 u68 68),Z1290,Z1290⟩,⟨Z2353,Z7696,Z2353,Z2353⟩,Z3212,Z5137⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5199 u102 102),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1362,(R Z6762 u68 68),Z1362,Z1362⟩,⟨Z2386,Z7744,Z2386,Z2386⟩,(R u127 Z3258 127)⟩,⟨⟨(R u76 Z500 76),(R Z5354 u102 102),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1510,Z7040,Z1510,Z1510⟩,(R u113 Z2622 113),Z3635⟩,⟨⟨(R u15 Z768 15),(R (R Z5558 u90 90) u102 102),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u36 Z1820 36),Z7218,(R u36 Z1820 36),(R u36 Z1820 36)⟩,(R u127 (R u87 Z2841 87) 127),Z4164⟩,⟨⟨(R u87 Z1053 87),Z6140,(R u87 Z1053 87),(R u87 Z1053 87)⟩,⟨Z2179,Z7445,Z2179,Z2179⟩,Z3085,Z4652⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5234 u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1395,(R Z6808 u68 68),Z1395,Z1395⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7782 u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3325⟩,⟨⟨(R (R (R u76 Z614 76) u80 80) u108 108),(R Z5383 u102 102),(R (R (R u76 Z614 76) u80 80) u108 108),(R (R (R u76 Z614 76) u80 80) u108 108)⟩,⟨Z1536,Z7106,Z1536,Z1536⟩,Z2684,Z3735⟩,⟨⟨Z903,Z5656,Z903,Z903⟩,⟨Z1923,Z7245,Z1923,Z1923⟩,(R u113 Z2940 113),Z4272⟩,⟨⟨(R u70 Z1110 70),Z6408,(R u70 Z1110 70),(R u70 Z1110 70)⟩,⟨(R Z2240 u108 108),(R Z7592 u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R (R Z3122 u108 108) u128 128),Z5057⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),(R Z5283 u102 102),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1438,(R (R Z6834 u68 68) u108 108),Z1438,Z1438⟩,⟨(R u113 Z2531 113),Z7852,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3496⟩,⟨⟨(R u79 Z658 79),Z5401,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1629,(R Z7140 u108 108),Z1629,Z1629⟩,(R u113 Z2733 113),Z3813⟩,⟨⟨Z963,Z5750,Z963,Z963⟩,⟨(R u104 (R u72 Z2066 72) 104),Z7269,(R u104 (R u72 Z2066 72) 104),(R u104 (R u72 Z2066 72) 104)⟩,Z2989,(R Z4413 u90 90)⟩,⟨⟨(R u24 (R (R Z1203 u8 8) u23 23) 24),Z6588,(R u24 (R (R Z1203 u8 8) u23 23) 24),(R u24 (R (R Z1203 u8 8) u23 23) 24)⟩,⟨Z2331,(R Z7647 u108 108),Z2331,Z2331⟩,Z3177,Z5086⟩⟩,⟨⟨⟨(R u65 Z434 65),(R Z5332 u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1493,(R Z6859 u68 68),Z1493,Z1493⟩,(R u49 Z2550 49),Z3566⟩,⟨⟨(R u70 Z714 70),Z5417,(R u70 Z714 70),(R u70 Z714 70)⟩,⟨Z1737,Z7172,Z1737,Z1737⟩,Z2783,Z3866⟩,⟨⟨Z998,(R Z5812 u102 102),Z998,Z998⟩,⟨Z2140,Z7360,Z2140,Z2140⟩,(R u63 Z3023 63),Z4532⟩,⟨⟨Z1295,(R (R Z6743 u68 68) u108 108),Z1295,Z1295⟩,⟨Z2357,Z7703,Z2357,Z2357⟩,Z3222,(R Z5158 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5203,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1367,(R Z6769 u68 68),Z1367,Z1367⟩,⟨(R Z2395 u102 102),Z7757,(R Z2395 u102 102),(R Z2395 u102 102)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z5360,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1514,(R Z7048 u108 108),Z1514,Z1514⟩,(R u113 Z2633 113),Z3672⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5573 u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u36 Z1827 36),Z7226,(R u36 Z1827 36),(R u36 Z1827 36)⟩,(R u127 (R u87 Z2850 87) 127),Z4180⟩,⟨⟨Z1076,Z6184,Z1076,Z1076⟩,⟨(R Z2183 u108 108),Z7453,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3092,Z4672⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5260,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1401,(R Z6815 u68 68),Z1401,Z1401⟩,⟨Z2477,(R Z7790 u108 108),Z2477,Z2477⟩,Z3417⟩,⟨⟨Z618,(R Z5387 u102 102),Z618,Z618⟩,⟨Z1546,Z7119,Z1546,Z1546⟩,(R Z2694 u100 100),Z3758⟩,⟨⟨Z913,(R Z5675 u102 102),Z913,Z913⟩,⟨Z1941,Z7249,Z1941,Z1941⟩,(R u113 Z2952 113),Z4303⟩,⟨⟨Z1120,Z6496,Z1120,Z1120⟩,⟨Z2248,Z7602,Z2248,Z2248⟩,(R u63 Z3128 63),Z5069⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5295,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1447,(R Z6839 u68 68),Z1447,Z1447⟩,(R u113 Z2535 113),Z3505⟩,⟨⟨Z671,Z5405,Z671,Z671⟩,⟨Z1659,Z7150,Z1659,Z1659⟩,Z2761,Z3828⟩,⟨⟨Z973,(R Z5797 u102 102),Z973,Z973⟩,⟨Z2107,(R Z7286 u108 108),Z2107,Z2107⟩,Z2997,Z4428⟩,⟨⟨Z1260,(R Z6656 u108 108),Z1260,Z1260⟩,⟨Z2344,Z7685,Z2344,Z2344⟩,Z3195,(R (R Z5106 u90 90) u102 102)⟩⟩,⟨⟨⟨(R u65 Z446 65),(R Z5336 u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1497 u95 95),(R (R Z6869 u68 68) u108 108),(R Z1497 u95 95),(R Z1497 u95 95)⟩,(R u113 Z2570 113),Z3589⟩,⟨⟨(R u15 Z726 15),(R Z5525 u90 90),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R Z1761 u100 100) u102 102),Z7180,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,Z2794,Z3875⟩,⟨⟨(R (R Z1017 u68 68) u88 88),Z5872,(R (R Z1017 u68 68) u88 88),(R (R Z1017 u68 68) u88 88)⟩,⟨Z2145,(R Z7390 u108 108),Z2145,Z2145⟩,(R u63 Z3037 63),Z4548⟩,⟨⟨Z1299,(R Z6748 u68 68),Z1299,Z1299⟩,⟨Z2362,(R Z7726 u108 108),Z2362,Z2362⟩,(R Z3226 u128 128),(R Z5162 u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21116 ok21116)
