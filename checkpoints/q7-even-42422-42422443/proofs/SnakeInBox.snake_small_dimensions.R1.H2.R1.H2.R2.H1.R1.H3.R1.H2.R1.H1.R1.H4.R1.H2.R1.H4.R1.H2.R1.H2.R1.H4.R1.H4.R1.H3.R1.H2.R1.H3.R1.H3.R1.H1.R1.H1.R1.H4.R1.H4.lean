import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s38299 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457359) (lf 7969840197942238478356) (lf 90117)) (node (lf 10847144907794593103878) (lf 6641611572038928285712) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1062970472097464460) (lf 9150404811357684154414) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16040911023) (lf 134153237331976) (lf 16040911023) (lf 16040911023))) (node (node (lf 112709673787531) (lf 3342709) (lf 120957688315946) (lf 112709673787531)) (node (lf 4094074931) (lf 8855419019271705673744) (lf 4094074931) (lf 4094074931)) (node (lf 119311441748119) (lf 7600977391653600460852) (lf 119311441748119) (lf 119311441748119)) (node (lf 8121147497) (lf 1062957277017636932) (lf 8121147497) (lf 8121147497))) (node (node (lf 810733704834072708) (lf 5637693484) (lf 9002956971651933814852) (lf 810733704834072708)) (node (lf 106115557187765) (lf 8855301932278463594524) (lf 106115557187765) (lf 106115557187765)) (node (lf 51133398294605) (lf 864793388674187322) (lf 51133398294605) (lf 51133398294605)) (node (lf 2056431) (lf 93461307244552) (lf 2056431) (lf 2056431))) (node (node (lf 121506840682645) (lf 927851487487967304) (lf 121506840682645) (lf 121506840682645)) (node (lf 48933166964805) (lf 927843783054671916) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315693637) (lf 1080973869248577608) (lf 7315693637) (lf 7315693637)) (node (lf 3408159) (lf 972854491231862796) (lf 3408159) (lf 3408159)))) (node (node (node (lf 872488965) (lf 3277145) (lf 7748542319452104507412) (lf 872488965)) (node (lf 59926403964941) (lf 8264952072126085890064) (lf 59926403964941) (lf 59926403964941)) (node (lf 47834460741651) (lf 7527172397661583638574) (lf 47834460741651) (lf 47834460741651)) (node (lf 7852679219) (lf 1099000914021089292) (lf 7852679219) (lf 7852679219))) (node (node (lf 5301739535) (lf 107212047745040) (lf 7453367414664683094076) (lf 5301739535)) (node (lf 12685058197) (lf 1080949679992438812) (lf 12685058197) (lf 12685058197)) (node (lf 53332287348809) (lf 1116991671688134708) (lf 53332287348809) (lf 53332287348809)) (node (lf 8255266875) (lf 14497079384) (lf 8255266875) (lf 8255266875))) (node (node (lf 12282159239) (lf 107214061338670) (lf 972886378143219782) (lf 12282159239)) (node (lf 1564855) (lf 927827290783072284) (lf 1564855) (lf 1564855)) (node (lf 15101305037) (lf 1080966172667183162) (lf 15101305037) (lf 15101305037)) (node (lf 2105585) (lf 103361072824328) (lf 2105585) (lf 2105585))) (node (node (lf 270351) (lf 981897981551394894) (lf 270351) (lf 270351)) (node (lf 14497161412) (lf 927851479636181036) (lf 14497161412) (lf 14497161412)) (node (lf 66528037642341) (lf 9150548943038434689100) (lf 66528037642341) (lf 66528037642341)) (node (lf 3457325) (lf 8117414146134136815628) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13355835527) (lf 3514795) (lf 990873288862040084) (lf 13355835527)) (node (lf 1581231) (lf 9150422809263519252496) (lf 1581231) (lf 1581231)) (node (lf 1089990970752647314) (lf 7084369478396991160372) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 66528305913909) (lf 1004411579963850794) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1224988445433233416) (lf 1116999919636250640) (lf 118759872987196) (lf 1224988445433233416)) (node (lf 991285) (lf 7084360458003596869660) (lf 991285) (lf 991285)) (node (lf 103972048137830297584173128) (lf 7379562420672666271798) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 16846135485) (lf 1062964973599031378) (lf 16846135485) (lf 16846135485))) (node (node (lf 3959644179) (lf 1116999922052169780) (lf 14093713490) (lf 3959644179)) (node (lf 1613893) (lf 819750793317302316) (lf 1613893) (lf 1613893)) (node (lf 12986944728738600517664) (lf 8265060184905422045248) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3482023) (lf 1062960569982205960) (lf 3482023) (lf 3482023))) (node (node (lf 1237135) (lf 1080987068958376032) (lf 1237135) (lf 1237135)) (node (lf 129206509461643) (lf 1080977167783411756) (lf 129206509461643) (lf 129206509461643)) (node (lf 15906726059) (lf 1117010363385823316) (lf 15906726059) (lf 15906726059)) (node (lf 3506491) (lf 7969903243938975268876) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11476787339) (lf 3260781) (lf 15838576678) (lf 11476787339)) (node (lf 92487031319405306755432466) (lf 8043699229632225706000) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 48933972254741) (lf 9150422829054728552500) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121147479) (lf 1062954527366152242) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013723795) (lf 1116999920441557020) (lf 9002902928456405270596) (lf 12013723795)) (node (lf 7010609527555859234970) (lf 9150404801462079504412) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 138003542139091) (lf 9150503894947532996662) (lf 138003542139091) (lf 138003542139091)) (node (lf 1153055660864929980) (lf 9395339272) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 51129237020685) (lf 107214866645050) (lf 990907373722501202) (lf 51129237020685)) (node (lf 98531217785703672605851654) (lf 963869282075574316) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892581) (lf 8265123235300205346880) (lf 1892581) (lf 1892581)) (node (lf 3490065) (lf 1062970465587003400) (lf 3490065) (lf 3490065))) (node (node (lf 6510092321) (lf 8855139796094808195088) (lf 6510092321) (lf 6510092321)) (node (lf 59929625468941) (lf 6715425586424339398702) (lf 59929625468941) (lf 59929625468941)) (node (lf 132507057823949) (lf 6375653384) (lf 132507057823949) (lf 132507057823949)) (node (lf 3162439) (lf 990868890815528972) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1106053) (lf 3227987) (lf 107762072190996) (lf 1106053)) (node (lf 90068884532266470469812234) (lf 783705505637187600) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 12322920488879339945998) (lf 8043618181331607306286) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 62129856946281) (lf 1004400582834143244) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 112710479126669) (lf 3473785) (lf 972870984980430890) (lf 112710479126669)) (node (lf 64325524299827) (lf 9150666003643397701648) (lf 64325524299827) (lf 64325524299827)) (node (lf 135804116164807) (lf 8265060178308352278580) (lf 135804116164807) (lf 135804116164807)) (node (lf 8121032793) (lf 13288333382) (lf 8121032793) (lf 8121032793))) (node (node (lf 810733704834072708) (lf 119859854393388) (lf 9002983993249698086980) (lf 810733704834072708)) (node (lf 12685107357) (lf 900805693018800156) (lf 12685107357) (lf 12685107357)) (node (lf 53332555767837) (lf 9150449853951027707962) (lf 53332555767837) (lf 53332555767837)) (node (lf 2023647) (lf 882798990016725000) (lf 2023647) (lf 2023647))) (node (node (lf 103914386137229) (lf 1008916280780783688) (lf 103914386137229) (lf 103914386137229)) (node (lf 48933166964745) (lf 1080966172666970156) (lf 48933166964745) (lf 48933166964745)) (node (lf 1941733) (lf 9150566955237920948296) (lf 1941733) (lf 1941733)) (node (lf 3162407) (lf 93467883945996) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630618117) (lf 3490139) (lf 9932963860) (lf 4630618117)) (node (lf 1351139264859291660) (lf 7084369458605781860368) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 50033618214931) (lf 8855337970971087274030) (lf 50033618214931) (lf 50033618214931)) (node (lf 111830139851395719213236274) (lf 14966489108) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 11745239183) (lf 878300893047848976) (lf 8117450201319434911804) (lf 11745239183)) (node (lf 1499191) (lf 6862972507520915324956) (lf 1499191) (lf 1499191)) (node (lf 5973401673) (lf 8265123228703135580212) (lf 5973401673) (lf 5973401673)) (node (lf 2056411) (lf 14764728412) (lf 2056411) (lf 2056411))) (node (node (lf 188437) (lf 1080971124630487086) (lf 115462277578826) (lf 188437)) (node (lf 12953559201) (lf 963856087936303132) (lf 12953559201) (lf 12953559201)) (node (lf 1008927827197264028) (lf 9150593969139103825978) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 17249018081) (lf 945863679390810120) (lf 17249018081) (lf 17249018081))) (node (node (lf 188431) (lf 117660831105108) (lf 188431) (lf 188431)) (node (lf 50033081278475) (lf 1008916274136809516) (lf 50033081278475) (lf 50033081278475)) (node (lf 13282160193960349040712) (lf 9150593979034708475980) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3408175) (lf 7305793435686459179020) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1140924421) (lf 3228003) (lf 891806189405683750) (lf 1140924421)) (node (lf 16174817455) (lf 864770298930003984) (lf 16174817455) (lf 16174817455)) (node (lf 64327403610195) (lf 7896026217641687826484) (lf 64327403610195) (lf 64327403610195)) (node (lf 112434528969722038816768052) (lf 14966669354) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 9731956877) (lf 878297595318222876) (lf 134153036005436) (lf 9731956877)) (node (lf 33539064422427) (lf 810733700471226396) (lf 33539064422427) (lf 33539064422427)) (node (lf 136904298930377) (lf 7896071254737473241142) (lf 136904298930377) (lf 136904298930377)) (node (lf 17248919773) (lf 1099000919121363032) (lf 17248919773) (lf 17248919773))) (node (node (lf 12550643867) (lf 918841538581725238) (lf 14496366680) (lf 12550643867)) (node (lf 97926681115941660810297348) (lf 918829986595848236) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 123709890961569) (lf 8043708263219759530048) (lf 123709890961569) (lf 123709890961569)) (node (lf 3227913) (lf 851976) (lf 3227913) (lf 3227913))) (node (node (lf 1826959) (lf 6420169578360718196752) (lf 1826959) (lf 1826959)) (node (lf 8634058123378647646346) (lf 123151745450028) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16846250155) (lf 1080987063388209236) (lf 16846250155) (lf 16846250155)) (node (lf 3408193) (lf 118756651761676) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13624500363) (lf 3375473) (lf 103365502009386) (lf 13624500363)) (node (lf 102816485367955) (lf 927820693713305616) (lf 102816485367955) (lf 102816485367955)) (node (lf 64327672045589) (lf 864790090139303988) (lf 64327672045589) (lf 64327672045589)) (node (lf 7986667575) (lf 12617244732) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161436819) (lf 107214463729708) (lf 8117477227315245695044) (lf 14161436819)) (node (lf 9224227823600260169882) (lf 7600896313666168111132) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 138003407855819) (lf 1008906378532257846) (lf 138003407855819) (lf 138003407855819)) (node (lf 1056863) (lf 1062926485121237000) (lf 1056863) (lf 1056863))) (node (node (lf 85837127537679366701088780) (lf 1080971125435793466) (lf 990910672257384536) (lf 85837127537679366701088780)) (node (lf 113812943986823) (lf 1116991671687872556) (lf 113812943986823) (lf 113812943986823)) (node (lf 1925351) (lf 9150593972437638709312) (lf 1925351) (lf 1925351)) (node (lf 3293461) (lf 6567707499954620760076) (lf 3293461) (lf 3293461))) (node (node (lf 12953329809) (lf 819734300642869264) (lf 12953329809) (lf 12953329809)) (node (lf 130305886871749) (lf 7600869301964008489006) (lf 130305886871749) (lf 130305886871749)) (node (lf 1957999) (lf 97862910623752) (lf 1957999) (lf 1957999)) (node (lf 3342663) (lf 1098955282677825548) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1138823) (lf 3424597) (lf 882786897804951572) (lf 1138823)) (node (lf 129204361715851) (lf 6862999522521609830416) (lf 129204361715851) (lf 129204361715851)) (node (lf 131405532684431) (lf 7379562416274619760686) (lf 131405532684431) (lf 131405532684431)) (node (lf 1657395039200723052) (lf 1004411577950584844) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 918813498284261508) (lf 3359103) (lf 7969840214434912895026) (lf 918813498284261508)) (node (lf 7852171285) (lf 837755296490553372) (lf 7852171285) (lf 7852171285)) (node (lf 8191327264458147414166) (lf 8043708256622689763380) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1153058410315284696) (lf 1004418179181199434) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 188423) (lf 136352529055788) (lf 1062957271447568452) (lf 188423)) (node (lf 12685058205) (lf 9150485866255372320796) (lf 12685058205) (lf 12685058205)) (node (lf 105180088500219139439820828) (lf 8265042167208377647162) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 9445859000902036996286) (lf 93465468026888) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 6936696433977169445004) (lf 112163272949836) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 57729259970569) (lf 927847081589604396) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892455) (lf 8265069198701746569292) (lf 1892455) (lf 1892455)) (node (lf 3162411) (lf 6936777489418304241676) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13221601413) (lf 3277149) (lf 8117513229723985657876) (lf 13221601413)) (node (lf 11142328850567594852390) (lf 8043600150440423374864) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 102158438020455122562727954) (lf 8265069182209072152622) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16443662515) (lf 122608700391462) (lf 16443662515) (lf 16443662515))) (node (node (lf 11745222791) (lf 900827137522073616) (lf 108864268189756) (lf 11745222791)) (node (lf 1107989974220161174) (lf 7600842270470639566876) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6510288981) (lf 9150593965840568942644) (lf 6510288981) (lf 6510288981)) (node (lf 16846250203) (lf 1826920) (lf 16846250203) (lf 16846250203))) (node (node (lf 729109) (lf 900827139937992756) (lf 129755928952906) (lf 729109)) (node (lf 565315) (lf 1116978477548601372) (lf 565315) (lf 565315)) (node (lf 778327) (lf 900825484228100160) (lf 778327) (lf 778327)) (node (lf 3162371) (lf 1062957271447273480) (lf 3162371) (lf 3162371))) (node (node (lf 1319063) (lf 136352529055828) (lf 1319063) (lf 1319063)) (node (lf 99740291233316286277107722) (lf 963882476215304236) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1925227) (lf 1080977167783460942) (lf 1925227) (lf 1925227)) (node (lf 3162419) (lf 7969876222341210996748) (lf 3162419) (lf 3162419)))) (node (node (node (lf 2885787659) (lf 3178857) (lf 1062952873400696870) (lf 2885787659)) (node (lf 1974417) (lf 8855301925681393827856) (lf 1974417) (lf 1974417)) (node (lf 51132995624981) (lf 9150404814656219037748) (lf 51132995624981) (lf 51132995624981)) (node (lf 136905641320629) (lf 105014769811498) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 3422724115) (lf 900827138327379996) (lf 8707836083671761879100) (lf 3422724115)) (node (lf 94905178124558541550600218) (lf 8855247889082935050268) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 136354006221000) (lf 9150449851752004452406) (lf 136354006221000) (lf 136354006221000)) (node (lf 16443613373) (lf 1099008066416705644) (lf 16443613373) (lf 16443613373))) (node (node (lf 12550627467) (lf 981891933365026870) (lf 129757136912476) (lf 12550627467)) (node (lf 1026932878649893058) (lf 1080959575597105196) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1153045214564941984) (lf 963875879145603136) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3178765) (lf 990907372917112840) (lf 3178765) (lf 3178765))) (node (node (lf 2214830097) (lf 7084252365015470014480) (lf 2214830097) (lf 2214830097)) (node (lf 59928551710789) (lf 1080981565829988396) (lf 59928551710789) (lf 59928551710789)) (node (lf 62129722712109) (lf 8855446079352376918102) (lf 62129722712109) (lf 62129722712109)) (node (lf 3522881) (lf 134149814779916) (lf 3522881) (lf 3522881)))) (node (node (node (lf 15944059559941) (lf 3506545) (lf 107763548586026) (lf 15944059559941)) (node (lf 133603213631667) (lf 9150512881256066826256) (lf 133603213631667) (lf 133603213631667)) (node (lf 102762974726248130400518164) (lf 8855301945472603127860) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16712130743) (lf 1004413780731969604) (lf 16712130743) (lf 16712130743))) (node (node (lf 29139004465171) (lf 109955995164716) (lf 120959433146436) (lf 29139004465171)) (node (lf 35738222026781) (lf 9150422815860589019164) (lf 35738222026781) (lf 35738222026781)) (node (lf 8191345281055680184474) (lf 8855401025763917086774) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 909407) (lf 891794094777597960) (lf 909407) (lf 909407))) (node (node (lf 85837127663781805736230924) (lf 927848738507571264) (lf 1098997064119681112) (lf 85837127663781805736230924)) (node (lf 118211393151111) (lf 918834384642424876) (lf 118211393151111) (lf 118211393151111)) (node (lf 1925315) (lf 7896125307828606435400) (lf 1925315) (lf 1925315)) (node (lf 3473689) (lf 7748299120674179547148) (lf 3473689) (lf 3473689))) (node (node (lf 319523) (lf 918813493921415184) (lf 319523) (lf 319523)) (node (lf 130305886871693) (lf 8264952088618760306734) (lf 130305886871693) (lf 130305886871693)) (node (lf 7584210991) (lf 122608700391432) (lf 7584210991) (lf 7584210991)) (node (lf 3244363) (lf 6567806583544469602324) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1597579) (lf 3473751) (lf 7969885233938512265236) (lf 1597579)) (node (lf 128655344099466) (lf 7600869285471334072336) (lf 128655344099466) (lf 128655344099466)) (node (lf 1071978770998018190) (lf 8043645202929371578414) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 17248952557) (lf 1004418175020449804) (lf 17248952557) (lf 17248952557))) (node (node (lf 1171471) (lf 3506559) (lf 11946229810) (lf 1171471)) (node (lf 134702859460787) (lf 927827290380140572) (lf 134702859460787) (lf 134702859460787)) (node (lf 1777753) (lf 963869282075836468) (lf 1777753) (lf 1777753)) (node (lf 140754200477912) (lf 1099000918181838922) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 3691175943) (lf 878307492130979886) (lf 120959567364166) (lf 3691175943)) (node (lf 516151) (lf 8043699236229295472668) (lf 516151) (lf 516151)) (node (lf 15101305051) (lf 9150503897146556252218) (lf 15101305051) (lf 15101305051)) (node (lf 8657969249) (lf 891816085010481160) (lf 8657969249) (lf 8657969249))) (node (node (lf 8117414155484147122316) (lf 1080976073842098252) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 118760746303684) (lf 1008911876090232876) (lf 118760746303684) (lf 118760746303684)) (node (lf 16040911047) (lf 1008918473160163404) (lf 16040911047) (lf 16040911047)) (node (lf 3326251) (lf 7453331359479384997900) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1006706695) (lf 3408225) (lf 8117540251321749930004) (lf 1006706695)) (node (lf 16040452267) (lf 7084387473004291375120) (lf 16040452267) (lf 16040452267)) (node (lf 133605361344659) (lf 1116988373153251374) (lf 133605361344659) (lf 133605361344659)) (node (lf 16846315699) (lf 122610311200806) (lf 16846315699) (lf 16846315699))) (node (node (lf 1187857) (lf 963877532305375248) (lf 111063291478076) (lf 1187857)) (node (lf 8120705079) (lf 8855220867485170778140) (lf 8120705079) (lf 8120705079)) (node (lf 66526963769417) (lf 837769591886659638) (lf 66526963769417) (lf 66526963769417)) (node (lf 16846332125) (lf 16375513183) (lf 16846332125) (lf 16846332125))) (node (node (lf 1946378259) (lf 1008913530995081268) (lf 8707836091368343273546) (lf 1946378259)) (node (lf 1614019) (lf 8855446047466539712540) (lf 1614019) (lf 1614019)) (node (lf 1827031) (lf 9150485886046581620800) (lf 1827031) (lf 1827031)) (node (lf 3285391) (lf 972886377069330440) (lf 3285391) (lf 3285391))) (node (node (lf 1269911) (lf 1117010368419266646) (lf 1269911) (lf 1269911)) (node (lf 113813212455051) (lf 1117004865827602476) (lf 113813212455051) (lf 113813212455051)) (node (lf 7181262891) (lf 8855446074954330406990) (lf 7181262891) (lf 7181262891)) (node (lf 3359035) (lf 9002893890470824935436) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9597722763) (lf 3342697) (lf 972886377069330470) (lf 9597722763)) (node (lf 63225878454323) (lf 8855337954478412857360) (lf 63225878454323) (lf 63225878454323)) (node (lf 51133264076869) (lf 837768492375031860) (lf 51133264076869) (lf 51133264076869)) (node (lf 136905641205941) (lf 882810542271004722) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10134659219) (lf 963877533110681628) (lf 9003074060844199149628) (lf 10134659219)) (node (lf 103916399583387) (lf 7527091322972686172188) (lf 103916399583387) (lf 103916399583387)) (node (lf 67626072629275) (lf 8855337975369133785142) (lf 67626072629275) (lf 67626072629275)) (node (lf 1153058959936815292) (lf 801717702841434120) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 1286173) (lf 878307492936286266) (lf 134156257230956) (lf 1286173)) (node (lf 1026932878448541828) (lf 864790088797028396) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 942181) (lf 1116998268757901376) (lf 942181) (lf 942181)) (node (lf 3375377) (lf 118754235842568) (lf 3375377) (lf 3375377))) (node (node (lf 532513) (lf 702640712344371216) (lf 532513) (lf 532513)) (node (lf 59928551710733) (lf 1117012562409111596) (lf 59928551710733) (lf 59928551710733)) (node (lf 16175177963) (lf 9150666044325327929434) (lf 16175177963) (lf 16175177963)) (node (lf 3227973) (lf 8117540246923703418892) (lf 3227973) (lf 3227973)))) (node (node (node (lf 42334217805837) (lf 3178869) (lf 891806191687614506) (lf 42334217805837)) (node (lf 1089971177462849682) (lf 1116971880478834704) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 103367511432038939215151126) (lf 900818887158333492) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577781943) (lf 1004418178778546244) (lf 16577781943) (lf 16577781943))) (node (node (lf 46732801187861) (lf 112163272884268) (lf 7969939303522319876164) (lf 46732801187861)) (node (lf 35738221977645) (lf 864776895999770652) (lf 35738221977645) (lf 35738221977645)) (node (lf 1810525) (lf 9150666024534118629430) (lf 1810525) (lf 1810525)) (node (lf 2105583) (lf 990873288056143880) (lf 2105583) (lf 2105583))) (node (node (lf 103914386186381) (lf 1008913531800387648) (lf 103914386186381) (lf 103914386186381)) (node (lf 8486430125394151096454) (lf 1116992771199516716) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315726437) (lf 9150503904843137646664) (lf 7315726437) (lf 7315726437)) (node (lf 3473693) (lf 9002677717688710758412) (lf 3473693) (lf 3473693))) (node (node (lf 1876149) (lf 981863889644126224) (lf 1876149) (lf 1876149)) (node (lf 130306960629901) (lf 7600878309163263246382) (lf 130306960629901) (lf 130306960629901)) (node (lf 16175194319) (lf 1826824) (lf 16175194319) (lf 16175194319)) (node (lf 3391821) (lf 7969795161945964691476) (lf 3391821) (lf 3391821)))))) (node (node (node (node (node (lf 155655) (lf 3490127) (lf 8707709960891962720276) (lf 155655)) (node (lf 10847144912192639614982) (lf 6715398548333900709904) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8707854107422429315212) (lf 7084387489496965791790) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040714415) (lf 134155384815624) (lf 16040714415) (lf 16040714415))) (node (node (lf 112710479093899) (lf 3252619) (lf 11409358890) (lf 112710479093899)) (node (lf 3557187605) (lf 9150566924451595370512) (lf 3557187605) (lf 3557187605)) (node (lf 135804250415303) (lf 918833285667848244) (lf 135804250415303) (lf 135804250415303)) (node (lf 66528306077785) (lf 1062972120760156228) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 85771907383428) (lf 13086916652) (lf 8117540277710028996676) (lf 85771907383428)) (node (lf 12953559227) (lf 9150449837458353291292) (lf 12953559227) (lf 12953559227)) (node (lf 51133398294557) (lf 8043645209526441345082) (lf 51133398294557) (lf 51133398294557)) (node (lf 2056415) (lf 311304) (lf 2056415) (lf 2056415))) (node (node (lf 103914654638221) (lf 109964249694280) (lf 103914654638221) (lf 103914654638221)) (node (lf 57729259987013) (lf 102260219002924) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852564549) (lf 1117002666804412488) (lf 7852564549) (lf 7852564549)) (node (lf 3473695) (lf 990868890009780236) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1409359877) (lf 3359067) (lf 115458653700116) (lf 1409359877)) (node (lf 59927477723149) (lf 8855247882485865283600) (lf 59927477723149) (lf 59927477723149)) (node (lf 63228026200147) (lf 7600959373956556062766) (lf 63228026200147) (lf 63228026200147)) (node (lf 7986896979) (lf 882810540257738772) (lf 7986896979) (lf 7986896979))) (node (node (lf 5301985295) (lf 878297594512916496) (lf 107764756545596) (lf 5301985295)) (node (lf 16443220149) (lf 1116978477548273692) (lf 16443220149) (lf 16443220149)) (node (lf 66526963769431) (lf 8265105214304626065460) (lf 66526963769431) (lf 66526963769431)) (node (lf 8255135803) (lf 14496292952) (lf 8255135803) (lf 8255135803))) (node (node (lf 14429642887) (lf 963877534318641198) (lf 8707836089169320017990) (lf 14429642887)) (node (lf 1564847) (lf 8265069172313467502620) (lf 1564847) (lf 1564847)) (node (lf 123709890863261) (lf 1116994970223018042) (lf 123709890863261) (lf 123709890863261)) (node (lf 2105569) (lf 1062952873400696840) (lf 2105569) (lf 2105569))) (node (node (lf 778273) (lf 1008919579315667022) (lf 778273) (lf 778273)) (node (lf 1663051) (lf 109956800512044) (lf 1663051) (lf 1663051)) (node (lf 62129454227529) (lf 8265123241897275113548) (lf 62129454227529) (lf 62129454227529)) (node (lf 3506477) (lf 846753702739410956) (lf 3506477) (lf 3506477)))) (node (node (node (lf 13355901063) (lf 3539297) (lf 9003001981259928535060) (lf 13355901063)) (node (lf 1433745) (lf 7379562399781945344016) (lf 1433745) (lf 1433745)) (node (lf 8929206034056095482002) (lf 7379517383576880857140) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13724918087124272316500) (lf 1004413778987139114) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1224996691971784716) (lf 85764860043292) (lf 120958896275516) (lf 1224996691971784716)) (node (lf 991297) (lf 7379508363183486566428) (lf 991297) (lf 991297)) (node (lf 123709622509769) (lf 7527136373262611120182) (lf 123709622509769) (lf 123709622509769)) (node (lf 17248985325) (lf 1062972121699680338) (lf 17248985325) (lf 17248985325))) (node (node (lf 6107389979) (lf 878304194132918326) (lf 129756465823826) (lf 6107389979)) (node (lf 46734412161093) (lf 837765192095219756) (lf 46734412161093) (lf 46734412161093)) (node (lf 106390194929471084095537184) (lf 8855355995265201438784) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3383707) (lf 14093533192) (lf 3383707) (lf 3383707))) (node (node (lf 1564823) (lf 1117015865977405536) (lf 1564823) (lf 1564823)) (node (lf 8634058124478226456770) (lf 1117005965339246636) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16040943819) (lf 1008926169741606996) (lf 16040943819) (lf 16040943819)) (node (lf 3522875) (lf 8117477196528920117260) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13624270987) (lf 3309933) (lf 16375513126) (lf 13624270987)) (node (lf 102816619602099) (lf 8265060158517142978576) (lf 102816619602099) (lf 102816619602099)) (node (lf 64327403610133) (lf 7379562419573154644020) (lf 64327403610133) (lf 64327403610133)) (node (lf 8121147447) (lf 1062972119552196658) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161207443) (lf 107214061027372) (lf 111063828348996) (lf 14161207443)) (node (lf 9224227824150620029098) (lf 7084387479601361141788) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 121510733439131) (lf 8265069186607118663734) (lf 121510733439131) (lf 121510733439131)) (node (lf 1056891) (lf 972854491231649800) (lf 1056891) (lf 1056891))) (node (node (lf 51131384569877) (lf 963877535123947578) (lf 8707854110164899299410) (lf 51131384569877)) (node (lf 98531217821732469624815622) (lf 981883680853491756) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925349) (lf 8855419045659984740416) (lf 1925349) (lf 1925349)) (node (lf 3522833) (lf 1098999263142838280) (lf 3522833) (lf 3522833))) (node (node (lf 10805813393) (lf 9150287701274697891856) (lf 10805813393) (lf 10805813393)) (node (lf 12249124504285601153036) (lf 7084360467899201519662) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16175177933) (lf 105014769303560) (lf 16175177933) (lf 16175177933)) (node (lf 3211591) (lf 8707854071681992327180) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1138821) (lf 3277139) (lf 7748515297854340235284) (lf 1138821)) (node (lf 90068884532267569981440010) (lf 8855220860888101011472) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12322920488879339913230) (lf 8264979110216524578862) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 70926084186217) (lf 860290892316508172) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 112710479093893) (lf 3187075) (lf 8707836073776157229098) (lf 112710479093893)) (node (lf 64324987412501) (lf 783712100156801052) (lf 64324987412501) (lf 64324987412501)) (node (lf 135804116164759) (lf 8855355988668131672116) (lf 135804116164759) (lf 135804116164759)) (node (lf 113643749955258445950943320) (lf 1004421477447696454) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 98966516703364) (lf 123158389325868) (lf 990899677141106756) (lf 98966516703364)) (node (lf 106115557138589) (lf 8043681221830785957916) (lf 106115557138589) (lf 106115557138589)) (node (lf 53332555702301) (lf 7527172404258653405242) (lf 53332555702301) (lf 53332555702301)) (node (lf 2023615) (lf 891806189405683720) (lf 2023615) (lf 2023615))) (node (node (lf 121506572181645) (lf 1080973874818842696) (lf 121506572181645) (lf 121506572181645)) (node (lf 57729259986953) (lf 1116994970222805036) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443547845) (lf 8855446071655795523656) (lf 16443547845) (lf 16443547845)) (node (lf 3211559) (lf 7969759128750899150860) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630683653) (lf 3539291) (lf 129752305074196) (lf 4630683653)) (node (lf 11068532865973856059404) (lf 7527091316375616405520) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 63228026183699) (lf 9150485876150976970798) (lf 63228026183699) (lf 63228026183699)) (node (lf 16577896691) (lf 945860935041040404) (lf 16577896691) (lf 16577896691))) (node (node (lf 13892722831) (lf 878301992559493136) (lf 882808888037507132) (lf 13892722831)) (node (lf 3691405351) (lf 7084333436405832597532) (lf 3691405351) (lf 3691405351)) (node (lf 8120901719) (lf 8855419039062914973748) (lf 8120901719) (lf 8120901719)) (node (lf 2056379) (lf 14967079004) (lf 2056379) (lf 2056379))) (node (node (lf 188425) (lf 1116999921649516590) (lf 118760812511306) (lf 188425)) (node (lf 17248559293) (lf 981870486714220572) (lf 17248559293) (lf 17248559293)) (node (lf 1826911) (lf 9150666026733141884986) (lf 1826911) (lf 1826911)) (node (lf 17249018049) (lf 972885277557686280) (lf 17249018049) (lf 17249018049))) (node (node (lf 778255) (lf 119859854393428) (lf 778255) (lf 778255)) (node (lf 99740291233317385855918146) (lf 1080973869248479276) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 13282196222757368004680) (lf 9150666036628746534988) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3457327) (lf 7453367388276404027404) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4899086345) (lf 3260771) (lf 882808885621522470) (lf 4899086345)) (node (lf 16174669969) (lf 7896071233846752313360) (lf 16174669969) (lf 16174669969)) (node (lf 48933972369429) (lf 8043600170231632674868) (lf 48933972369429) (lf 48933972369429)) (node (lf 13724904574675183108148) (lf 1004418177033715754) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 10805715085) (lf 878301993364799516) (lf 9002956967253887303740) (lf 10805715085)) (node (lf 67624059232299) (lf 7896017197248293535772) (lf 67624059232299) (lf 67624059232299)) (node (lf 1117015867454570696) (lf 8043645207327418089526) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 17248919741) (lf 1099000919389798492) (lf 17248919741) (lf 17248919741))) (node (node (lf 14698127515) (lf 927848737836482614) (lf 129756868477016) (lf 14698127515)) (node (lf 97926681115943859833552900) (lf 927837185984806956) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1153045214564942040) (lf 8265069192104676802624) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3260681) (lf 15838576648) (lf 3260681) (lf 3260681))) (node (node (lf 8191210140627507527822) (lf 6641530507245635469328) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8634058124478159274122) (lf 131948912214060) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15772246187) (lf 1117015860944044116) (lf 15772246187) (lf 15772246187)) (node (lf 3440961) (lf 120955675049996) (lf 3440961) (lf 3440961)))) (node (node (node (lf 7453250302387237781643) (lf 3408241) (lf 7969840210036866383914) (lf 7453250302387237781643)) (node (lf 133603213615283) (lf 8043708236831480463376) (lf 133603213615283) (lf 133603213615283)) (node (lf 64327135043605) (lf 7896071253637961613364) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712130803) (lf 14966816828) (lf 16712130803) (lf 16712130803))) (node (node (lf 7748434236364146507923) (lf 107214597963820) (lf 8707773037675025088580) (lf 7748434236364146507923)) (node (lf 1548349) (lf 837755298235498524) (lf 1548349) (lf 1548349)) (node (lf 120410684874907) (lf 1080963973643927606) (lf 120410684874907) (lf 120410684874907)) (node (lf 1007735) (lf 765693303332175880) (lf 1007735) (lf 1007735))) (node (node (lf 85837127663781805736280084) (lf 1116999922454822970) (lf 8707854113463434182744) (lf 85837127663781805736280084)) (node (lf 127008023060679) (lf 837769590141796396) (lf 127008023060679) (lf 127008023060679)) (node (lf 1990887) (lf 9150666030031676768320) (lf 1990887) (lf 1990887)) (node (lf 3326229) (lf 7231790286609372577804) (lf 3326229) (lf 3326229))) (node (node (lf 15100813457) (lf 837748699420786704) (lf 15100813457) (lf 15100813457)) (node (lf 112713566560397) (lf 810743596075876398) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584211051) (lf 105015977410568) (lf 7584211051) (lf 7584211051)) (node (lf 3424585) (lf 9003074034455920082956) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1204359) (lf 3359063) (lf 8707745989688981749780) (lf 1204359)) (node (lf 102266259726474) (lf 7084360451406527102992) (lf 102266259726474) (lf 102266259726474)) (node (lf 1071978770998051014) (lf 7600923345159537033262) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1657395039200723048) (lf 12818939916) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 918820095555379338) (lf 3383707) (lf 107764085456946) (lf 918820095555379338)) (node (lf 64325524299797) (lf 864776894657429532) (lf 64325524299797) (lf 64325524299797)) (node (lf 9076798002144061571222) (lf 8265069185507607035956) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140754200477940) (lf 1004421477716131914) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 450583) (lf 878300895061114926) (lf 1098986069003403332) (lf 450583)) (node (lf 864795044787683484) (lf 7600977378459460927516) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 12839352759550854397980) (lf 8855337977568157040698) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 8658034801) (lf 1062942977795899400) (lf 8658034801) (lf 8658034801))) (node (node (lf 8117288054694580748428) (lf 963882483530252364) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 57730333745161) (lf 105558753935404) (lf 57730333745161) (lf 57730333745161)) (node (lf 7047274567) (lf 9150512914241415659596) (lf 7047274567) (lf 7047274567)) (node (lf 3195179) (lf 97865930522636) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1220741) (lf 3293533) (lf 945837292588253204) (lf 1220741)) (node (lf 11142328850567594852366) (lf 8264961079325340647440) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 133605361377491) (lf 9150512897748741242926) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577880275) (lf 122609103093798) (lf 16577880275) (lf 16577880275))) (node (node (lf 13892706439) (lf 918841536031588368) (lf 891816087292264508) (lf 13892706439)) (node (lf 135252682399894) (lf 783712102706954268) (lf 135252682399894) (lf 135252682399894)) (node (lf 66526426865737) (lf 9150666023434607001652) (lf 66526426865737) (lf 66526426865737)) (node (lf 16846250171) (lf 15838576735) (lf 16846250171) (lf 16846250171))) (node (node (lf 729097) (lf 927848737702264884) (lf 134153975529546) (lf 729097)) (node (lf 581699) (lf 8265105201110486532124) (lf 581699) (lf 581699)) (node (lf 778319) (lf 7896107289032050409536) (lf 778319) (lf 778319)) (node (lf 3187075) (lf 1098986069003108360) (lf 3187075) (lf 3187075))) (node (node (lf 1319055) (lf 981902379597906006) (lf 1319055) (lf 1319055)) (node (lf 99740291233317385788735498) (lf 981896874993221676) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315742795) (lf 1117005965339295822) (lf 7315742795) (lf 7315742795)) (node (lf 3227955) (lf 8117450174931155845132) (lf 3227955) (lf 3227955)))) (node (node (node (lf 5033271307) (lf 3211625) (lf 1098981670956531750) (lf 5033271307)) (node (lf 16174817425) (lf 9150449830861283524624) (lf 16174817425) (lf 16174817425)) (node (lf 64327135158341) (lf 7084387492795500675124) (lf 64327135158341) (lf 64327135158341)) (node (lf 16443662517) (lf 1062954526829281322) (lf 16443662517) (lf 16443662517))) (node (node (lf 5570207763) (lf 918841536836894748) (lf 9002983988851651575868) (lf 5570207763)) (node (lf 103916399648939) (lf 9150395794262824747036) (lf 103916399648939) (lf 103916399648939)) (node (lf 1117015867454570696) (lf 7527172402059630149686) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 16443482301) (lf 666609712007053320) (lf 16443482301) (lf 16443482301))) (node (node (lf 14698111115) (lf 1008913531129298998) (lf 134155183489116) (lf 14698111115)) (node (lf 918844288368394372) (lf 1116988373152940076) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1153045214564909216) (lf 981890277923520576) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3244301) (lf 115455700910088) (lf 3244301) (lf 3244301))) (node (node (lf 4362346525) (lf 7379400270195359711248) (lf 4362346525) (lf 4362346525)) (node (lf 42336231399437) (lf 1117010363385823276) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129722662957) (lf 9150593984532266614870) (lf 62129722662957) (lf 62129722662957)) (node (lf 3547567) (lf 7969939272735994298380) (lf 3547567) (lf 3547567)))) (node (node (node (lf 24740957921293) (lf 3539313) (lf 7969876238833885413418) (lf 24740957921293)) (node (lf 133603213598867) (lf 981863889644453904) (lf 133603213598867) (lf 133603213598867)) (node (lf 1761367) (lf 9150449850652492824628) (lf 1761367) (lf 1761367)) (node (lf 16577880279) (lf 13154902084) (lf 16577880279) (lf 16577880279))) (node (node (lf 3557007381) (lf 109964249595948) (lf 13154189380) (lf 3557007381)) (node (lf 33539064504365) (lf 7379562406379015110684) (lf 33539064504365) (lf 33539064504365)) (node (lf 9224371956933029675162) (lf 8265123229802647207990) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 115457138689183988937637950) (lf 9932275720) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 86322065875085) (lf 107215269298240) (lf 9003074076237361938520) (lf 86322065875085)) (node (lf 127008023044231) (lf 100061195714604) (lf 127008023044231) (lf 127008023044231)) (node (lf 1990851) (lf 8043699260418551283784) (lf 1990851) (lf 1990851)) (node (lf 3375389) (lf 7969660049559096819724) (lf 3375389) (lf 3375389))) (node (node (lf 352291) (lf 927820693310373904) (lf 352291) (lf 352291)) (node (lf 130306960629957) (lf 8855247898978539700270) (lf 130306960629957) (lf 130306960629957)) (node (lf 7449731119) (lf 122609103093768) (lf 7449731119) (lf 7449731119)) (node (lf 3260747) (lf 93468420816916) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 1597587) (lf 3539287) (lf 891794097059708948) (lf 1597587)) (node (lf 1053944579064422538) (lf 810727103401459728) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 8781650092016033906830) (lf 8265006131814288850990) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140753663541484) (lf 1004421473555382284) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1140973579) (lf 107214597963811) (lf 134152364916786) (lf 1140973579)) (node (lf 12148170901) (lf 85767544471580) (lf 12148170901) (lf 12148170901)) (node (lf 53332287348821) (lf 981883680853753908) (lf 53332287348821) (lf 53332287348821)) (node (lf 140754200461528) (lf 14094426194) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 5838921751) (lf 900827139535339566) (lf 13288407110) (lf 5838921751)) (node (lf 516143) (lf 8265060165114212745244) (lf 516143) (lf 516143)) (node (lf 123709890977949) (lf 927843783457488954) (lf 123709890977949) (lf 123709890977949)) (node (lf 8657969217) (lf 12616957960) (lf 8657969217) (lf 8657969217))) (node (node (lf 8117414157133615890572) (lf 1117004870861127756) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 118760746303684) (lf 1080969471201902636) (lf 118760746303684) (lf 118760746303684)) (node (lf 16577781959) (lf 1080976068271833164) (lf 16577781959) (lf 16577781959)) (node (lf 3375405) (lf 103363488743436) (lf 3375405) (lf 3375405)))) (node (node (node (lf 2617319431) (lf 3440993) (lf 972858890352525332) (lf 2617319431)) (node (lf 16040452239) (lf 7527109330774125920272) (lf 16040452239) (lf 16040452239)) (node (lf 1089990970954113218) (lf 8855446057362144362542) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16309182643) (lf 129757338239014) (lf 16309182643) (lf 16309182643))) (node (node (lf 9346855575561) (lf 981891930814890000) (lf 7969903270327254335548) (lf 9346855575561)) (node (lf 991287) (lf 9150368772665060474908) (lf 991287) (lf 991287)) (node (lf 6510288969) (lf 8264979114614571089974) (lf 6510288969) (lf 6510288969)) (node (lf 16846332093) (lf 16376389748) (lf 16846332093) (lf 16846332093))) (node (node (lf 1946378251) (lf 1080971125033140276) (lf 8707854105766852788298) (lf 1946378251)) (node (lf 1630403) (lf 9150593952646429409308) (lf 1630403) (lf 1630403)) (node (lf 1827023) (lf 7600977398250670227520) (lf 1827023) (lf 1827023)) (node (lf 3293443) (lf 1062958370958917640) (lf 3293443) (lf 3293443))) (node (node (lf 1269903) (lf 1008926176385433690) (lf 1269903) (lf 1269903)) (node (lf 129207314784459) (lf 113255335444524) (lf 129207314784459) (lf 129207314784459)) (node (lf 16040960235) (lf 981902372551442516) (lf 16040960235) (lf 16040960235)) (node (lf 3391803) (lf 108861046964236) (lf 3391803) (lf 3391803)))) (node (node (node (lf 10403029131) (lf 3178861) (lf 14496235558) (lf 10403029131)) (node (lf 63225878437907) (lf 9150485859658302554128) (lf 63225878437907) (lf 63225878437907)) (node (lf 64327672078421) (lf 8043618184630142189620) (lf 64327672078421) (lf 64327672078421)) (node (lf 16443547829) (lf 1004410480989077554) (lf 16443547829) (lf 16443547829))) (node (node (lf 10403094675) (lf 981891931620196380) (lf 7453376426261984362564) (lf 10403094675)) (node (lf 138001394393259) (lf 819740899725983772) (lf 138001394393259) (lf 138001394393259)) (node (lf 104576584825608357357961242) (lf 9150485880549023481910) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153058959936684220) (lf 846753699786227720) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 15944730714125) (lf 900827140340645946) (lf 8117540285406610391122) (lf 15944730714125)) (node (lf 1630279) (lf 900818886352863276) (lf 1630279) (lf 1630279)) (node (lf 942183) (lf 8265105220901695832128) (lf 942183) (lf 942183)) (node (lf 3408145) (lf 1062968266563715080) (lf 3408145) (lf 3408145))) (node (node (lf 794657) (lf 7895909104260166680592) (lf 794657) (lf 794657)) (node (lf 59929625468997) (lf 1080987063388209196) (lf 59929625468997) (lf 59929625468997)) (node (lf 132507057873101) (lf 9150666047623862812768) (lf 132507057873101) (lf 132507057873101)) (node (lf 3260741) (lf 972854492306014220) (lf 3260741) (lf 3260741)))) (node (node (node (lf 81000834017446539126980612) (lf 3195253) (lf 7969903260431649685546) (lf 81000834017446539126980612)) (node (lf 1089973376486105234) (lf 8265105194513416765456) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 103367511432038939215052822) (lf 8265042163909842763828) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577650871) (lf 1004421477313478724) (lf 16577650871) (lf 16577650871))) (node (node (lf 83418980840616371454885892) (lf 113254932701228) (lf 8117513256112264724548) (lf 83418980840616371454885892)) (node (lf 35738221977629) (lf 7896071240443822080028) (lf 35738221977629) (lf 35738221977629)) (node (lf 53332555817045) (lf 7379562422871689527354) (lf 53332555817045) (lf 53332555817045)) (node (lf 2105567) (lf 81370839941128) (lf 2105567) (lf 2105567))) (node (node (lf 121506572230797) (lf 1080971125838446656) (lf 121506572230797) (lf 121506572230797)) (node (lf 8486466154191170060422) (lf 864793387331960876) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7852597349) (lf 963880277192114248) (lf 7852597349) (lf 7852597349)) (node (lf 3490077) (lf 765688905285812236) (lf 3490077) (lf 3490077))) (node (node (lf 1876101) (lf 1008885487811002384) (lf 1876101) (lf 1876101)) (node (lf 1062970472097464516) (lf 819750795330633774) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16040943823) (lf 12818645000) (lf 16040943823) (lf 16040943823)) (node (lf 3359055) (lf 8707664924895688933396) (lf 3359055) (lf 3359055)))))) (node (node (node (node (node (lf 155659) (lf 3539279) (lf 9002857866071852417044) (lf 155659)) (node (lf 1400875) (lf 6862972500923845558288) (lf 1400875) (lf 1400875)) (node (lf 1062970472097415308) (lf 7600896323561772761134) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 8855513644349823500462) (lf 1004384090159480844) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 86321394720901) (lf 3424633) (lf 129753781469226) (lf 86321394720901)) (node (lf 7852171315) (lf 8855446040869469945872) (lf 7852171315) (lf 7852171315)) (node (lf 119311441649815) (lf 7896125296833490157620) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121131113) (lf 1098986074036666436) (lf 8121131113) (lf 8121131113))) (node (node (lf 98966516703378) (lf 117653516083244) (lf 972885278631592004) (lf 98966516703378)) (node (lf 103916399665309) (lf 7527172387765978988572) (lf 103916399665309) (lf 103916399665309)) (node (lf 51133398229021) (lf 8265006138411358617658) (lf 51133398229021) (lf 51133398229021)) (node (lf 2056383) (lf 129749620146184) (lf 2056383) (lf 2056383))) (node (node (lf 121506840682637) (lf 963880284506996808) (lf 121506840682637) (lf 121506840682637)) (node (lf 40136939708425) (lf 981886979388424236) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443613413) (lf 8265105225299742343240) (lf 16443613413) (lf 16443613413)) (node (lf 3490079) (lf 6567806579146423091212) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630585349) (lf 3391835) (lf 118757188632596) (lf 4630585349)) (node (lf 1351112876580225036) (lf 9150395787665754980368) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 50033483997203) (lf 900815588623450158) (lf 50033483997203) (lf 50033483997203)) (node (lf 8255332435) (lf 12819005460) (lf 8255332435) (lf 8255332435))) (node (node (lf 9731956875) (lf 810727101253836816) (lf 7748515319844572790844) (lf 9731956875)) (node (lf 16443154581) (lf 6641611578635998052380) (lf 16443154581) (lf 16443154581)) (node (lf 6510288983) (lf 8855401024664405458996) (lf 6510288983) (lf 6510288983)) (node (lf 2056435) (lf 14967046232) (lf 2056435) (lf 2056435))) (node (node (lf 14429905047) (lf 981891932828155950) (lf 990900776652734534) (lf 14429905047)) (node (lf 1581121) (lf 8855364982673246896156) (lf 1581121) (lf 1581121)) (node (lf 15101304989) (lf 8265123232001670463546) (lf 15101304989) (lf 15101304989)) (node (lf 2105537) (lf 891820483057057800) (lf 2105537) (lf 2105537))) (node (node (lf 221207) (lf 1080977173353726030) (lf 221207) (lf 221207)) (node (lf 50033081294923) (lf 963880277192015916) (lf 50033081294923) (lf 50033081294923)) (node (lf 66528037642313) (lf 9150566957436944203852) (lf 66528037642313) (lf 66528037642313)) (node (lf 3522861) (lf 8707709956493916209164) (lf 3522861) (lf 3522861)))) (node (node (node (lf 108861718642823) (lf 3162467) (lf 1062930883168501780) (lf 108861718642823)) (node (lf 1974447) (lf 7527136352371890192400) (lf 1974447) (lf 1974447)) (node (lf 51133264076883) (lf 7527091336166825705524) (lf 51133264076883) (lf 51133264076883)) (node (lf 13724918087124272316468) (lf 12819185706) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 1224996691971784712) (lf 85766403620892) (lf 12617318460) (lf 1224996691971784712)) (node (lf 1531963) (lf 7527082315773431414812) (lf 1531963) (lf 1531963)) (node (lf 136904298930391) (lf 7600923349557583544374) (lf 136904298930391) (lf 136904298930391)) (node (lf 17248985309) (lf 1099000918718709842) (lf 17248985309) (lf 17248985309))) (node (node (lf 10537361555) (lf 878307492667850806) (lf 134154512400466) (lf 10537361555)) (node (lf 97926681115943860034904130) (lf 864786790262095916) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 12987084341976450695200) (lf 9150503900445091135552) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3178761) (lf 14496235528) (lf 3178761) (lf 3178761))) (node (node (lf 1826967) (lf 1117024662070427760) (lf 1826967) (lf 1826967)) (node (lf 8043708269824413548682) (lf 117653516222508) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040943787) (lf 1080983764853276756) (lf 16040943787) (lf 16040943787)) (node (lf 3350935) (lf 8707773006888699510796) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11476885643) (lf 3342701) (lf 7231925411090868355114) (lf 11476885643)) (node (lf 100617462112403) (lf 8855355968876922372112) (lf 100617462112403) (lf 100617462112403)) (node (lf 64327672045637) (lf 7527136372163099492404) (lf 64327672045637) (lf 64327672045637)) (node (lf 7986896983) (lf 1099000916571226162) (lf 7986896983) (lf 7986896983))) (node (node (lf 12013756563) (lf 98959536521251) (lf 7748542345840383574084) (lf 12013756563)) (node (lf 9224227824150620029082) (lf 7379535384781250838556) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 138003542139083) (lf 9150512902146787754038) (lf 138003542139083) (lf 138003542139083)) (node (lf 1056887) (lf 990868890009567240) (lf 1056887) (lf 1056887))) (node (node (lf 51131384569869) (lf 981891933633462330) (lf 9003002015344788996178) (lf 51131384569869)) (node (lf 118211393167559) (lf 1008905279020367916) (lf 118211393167559) (lf 118211393167559)) (node (lf 1990885) (lf 9150566950839874437184) (lf 1990885) (lf 1990885)) (node (lf 3522835) (lf 129749620686856) (lf 3522835) (lf 3522835))) (node (node (lf 12953329821) (lf 783705503087034384) (lf 12953329821) (lf 12953329821)) (node (lf 12249124504285601103884) (lf 7379508373079091216430) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 15906676941) (lf 122606955347976) (lf 15906676941) (lf 15906676941)) (node (lf 3227975) (lf 9003001976861882023948) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1204357) (lf 3342675) (lf 7969876226739257507860) (lf 1204357)) (node (lf 102816082649227) (lf 9150368766067990708240) (lf 102816082649227) (lf 102816082649227)) (node (lf 131405532717255) (lf 8855274920576303972398) (lf 131405532717255) (lf 131405532717255)) (node (lf 13577380161132323242088) (lf 1004406080392364044) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 702640716170477700) (lf 3219847) (lf 9003074050948594499626) (lf 702640716170477700)) (node (lf 4094074901) (lf 810733698323677212) (lf 4094074901) (lf 4094074901)) (node (lf 135804116066455) (lf 9150503893848021368884) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905775554777) (lf 13556768842) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1237015) (lf 136347495268387) (lf 8707854102468317904964) (lf 1237015)) (node (lf 12953559221) (lf 8265042150715703230492) (lf 12953559221) (lf 12953559221)) (node (lf 51132995575837) (lf 900822185693216826) (lf 51132995575837) (lf 51132995575837)) (node (lf 1958111) (lf 11408850952) (lf 1958111) (lf 1958111))) (node (node (lf 121508719730837) (lf 1117002671837872200) (lf 121508719730837) (lf 121508719730837)) (node (lf 57730333745221) (lf 900825483422728236) (lf 57730333745221) (lf 57730333745221)) (node (lf 2007269) (lf 9150593976835685220424) (lf 2007269) (lf 2007269)) (node (lf 3227943) (lf 765688909446594572) (lf 3227943) (lf 3227943)))) (node (node (node (lf 10000375941) (lf 3178845) (lf 134150351650836) (lf 10000375941)) (node (lf 1351139265865949196) (lf 7600878292670588829712) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 102158438020456222141603906) (lf 7896134300734210031662) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16846332147) (lf 105013293416468) (lf 16846332147) (lf 16846332147))) (node (node (lf 11745222795) (lf 878304191582781456) (lf 8707746011679214305340) (lf 11745222795)) (node (lf 104465887019158) (lf 7379481341585722294300) (lf 104465887019158) (lf 104465887019158)) (node (lf 53332287332425) (lf 9150566944242804670516) (lf 53332287332425) (lf 53332287332425)) (node (lf 16846315739) (lf 1564776) (lf 16846315739) (lf 16846315739))) (node (node (lf 172041) (lf 878301994975412276) (lf 120959835799626) (lf 172041)) (node (lf 1153027620231151776) (lf 1008892084881096732) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 794719) (lf 7527172407557188288576) (lf 794719) (lf 794719)) (node (lf 17248952545) (lf 990899676335603720) (lf 17248952545) (lf 17248952545))) (node (node (lf 86441664369572614215221262) (lf 123158389325908) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 99739700883462732043010058) (lf 1117002666804314156) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13282196226605860044872) (lf 981897974504915022) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3506479) (lf 107761535320076) (lf 3506479) (lf 3506479)))) (node (node (node (lf 9740205138888510980100) (lf 3309923) (lf 12616957990) (lf 9740205138888510980100)) (node (lf 1581201) (lf 8043645186436697161744) (lf 1581201) (lf 1581201)) (node (lf 51132995625029) (lf 8264961099116549947444) (lf 51132995625029) (lf 51132995625029)) (node (lf 13724918087123332661300) (lf 1004421475568648234) (lf 13724918087123332661300) (lf 13724918087123332661300))) (node (node (lf 87970662170764) (lf 878304192388087836) (lf 8117540273311982485564) (lf 87970662170764)) (node (lf 94902964506261946789871642) (lf 8043591149838238384156) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 123159866687688) (lf 8265006136212335362102) (lf 123159866687688) (lf 123159866687688)) (node (lf 17248788669) (lf 129755190755432) (lf 17248788669) (lf 17248788669))) (node (node (lf 12550627475) (lf 107214598209590) (lf 134154915053656) (lf 12550627475)) (node (lf 125907840344261) (lf 95663149137964) (lf 125907840344261) (lf 125907840344261)) (node (lf 1013431976714764448) (lf 8855365002464456196160) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3293449) (lf 16375513096) (lf 3293449) (lf 3293449))) (node (node (lf 1318945) (lf 6715317483540607893520) (lf 1318945) (lf 1318945)) (node (lf 1679437) (lf 136347495596076) (lf 1679437) (lf 1679437)) (node (lf 9224444023324234301610) (lf 1117024657037197396) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3473729) (lf 9396092940) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1155085) (lf 3457393) (lf 9002857878166480322602) (lf 1155085)) (node (lf 133602810945683) (lf 8265069165716397735952) (lf 133602810945683) (lf 133602810945683)) (node (lf 102762089264516544363790356) (lf 8043645206227906461748) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16712130791) (lf 105015977771068) (lf 16712130791) (lf 16712130791))) (node (node (lf 1220629) (lf 107214866432044) (lf 115461874925636) (lf 1220629)) (node (lf 35738222026805) (lf 8264979100320919928860) (lf 35738222026805) (lf 35738222026805)) (node (lf 138003407855771) (lf 1116992771199762486) (lf 138003407855771) (lf 138003407855771)) (node (lf 1007727) (lf 846758097832804360) (lf 1007727) (lf 1007727))) (node (node (lf 85837127663781805736280076) (lf 900827140743299136) (lf 9003002018643323879512) (lf 85837127663781805736280076)) (node (lf 118210990497927) (lf 864791188308672556) (lf 118210990497927) (lf 118210990497927)) (node (lf 1892547) (lf 7600977402648716738632) (lf 1892547) (lf 1892547)) (node (lf 3375385) (lf 7453151215494289850380) (lf 3375385) (lf 3375385))) (node (node (lf 15101075617) (lf 864770297587662864) (lf 15101075617) (lf 15101075617)) (node (lf 130306960629963) (lf 7896017207143898185774) (lf 130306960629963) (lf 130306960629963)) (node (lf 7584211047) (lf 122608163454984) (lf 7584211047) (lf 7584211047)) (node (lf 3162443) (lf 882786895388786708) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1597575) (lf 3408215) (lf 9002893894868871446548) (lf 1597575)) (node (lf 128655344124075) (lf 7379508356586416799760) (lf 128655344124075) (lf 128655344124075)) (node (lf 999912930287337614) (lf 864786791604420654) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1657395039200706664) (lf 9396019212) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 918820095354028164) (lf 3408255) (lf 118759201898546) (lf 918820095354028164)) (node (lf 12685058227) (lf 900805692213264412) (lf 12685058227) (lf 12685058227)) (node (lf 9076798002144061472918) (lf 8855364995867386429492) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1153058410315284696) (lf 1062960575552520266) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 712727) (lf 878301994572759086) (lf 115462009143366) (lf 712727)) (node (lf 532543) (lf 918820091528314908) (lf 532543) (lf 532543)) (node (lf 12839366271999003951132) (lf 9150485882748046737466) (lf 12839366271999003951132) (lf 12839366271999003951132)) (node (lf 8658034785) (lf 11945787400) (lf 8658034785) (lf 8658034785))) (node (node (lf 8117414157133615939732) (lf 981896882039767116) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12101460469257547055112) (lf 963875879145439276) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 7047274535) (lf 963882476215369804) (lf 7047274535) (lf 7047274535)) (node (lf 3244331) (lf 8117369110137863028748) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13221666949) (lf 3318163) (lf 8707809040083765051412) (lf 13221666949)) (node (lf 11142328850567594819598) (lf 8855256889685120040976) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 120410953375891) (lf 1008901980485746734) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577880243) (lf 1564710) (lf 16577880243) (lf 16577880243))) (node (node (lf 13892968591) (lf 927848735286345744) (lf 8707755018878469062716) (lf 13892968591)) (node (lf 450613) (lf 8043564128240474112028) (lf 450613) (lf 450613)) (node (lf 5973385289) (lf 7084387493895012302902) (lf 5973385289) (lf 5973385289)) (node (lf 16846119099) (lf 15839518828) (lf 16846119099) (lf 16846119099))) (node (node (lf 10330573015638220111880) (lf 107214463991860) (lf 8117513259410799607882) (lf 10330573015638220111880)) (node (lf 614467) (lf 8855401011470265925660) (lf 614467) (lf 614467)) (node (lf 1843423) (lf 8265042170506912530496) (lf 1843423) (lf 1843423)) (node (lf 3195139) (lf 13288128520) (lf 3195139) (lf 3195139))) (node (node (lf 1564833) (lf 1008923977362178134) (lf 1564833) (lf 1564833)) (node (lf 120410416455883) (lf 1008918473160097836) (lf 120410416455883) (lf 120410416455883)) (node (lf 7315742763) (lf 9150548944137946316878) (lf 7315742763) (lf 7315742763)) (node (lf 3309875) (lf 882782499758440460) (lf 3309875) (lf 3309875)))) (node (node (node (lf 2885902347) (lf 3260777) (lf 13153894438) (lf 2885902347)) (node (lf 131954281660560) (lf 7527172381168909221904) (lf 131954281660560) (lf 131954281660560)) (node (lf 46734814781461) (lf 7527109350565335220276) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712114405) (lf 1099000916034355242) (lf 16712114405) (lf 16712114405))) (node (node (lf 5570453523) (lf 927848736091652124) (lf 1062952873401057340) (lf 5570453523)) (node (lf 103916399648923) (lf 7084369465202851627036) (lf 103916399648923) (lf 103916399648923)) (node (lf 136354476007624) (lf 900819986669961270) (lf 136354476007624) (lf 136354476007624)) (node (lf 15906611389) (lf 76968364179464) (lf 15906611389) (lf 15906611389))) (node (node (lf 14698373275) (lf 1080971125167358006) (lf 15838576744) (lf 14698373275)) (node (lf 8412634141899923931268) (lf 819754091852234796) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 843877) (lf 1008911876090396736) (lf 843877) (lf 843877)) (node (lf 3293453) (lf 1098993765584617480) (lf 3293453) (lf 3293453))) (node (node (lf 6509830173) (lf 7526974222785304559632) (lf 6509830173) (lf 6509830173)) (node (lf 59929625469003) (lf 1008926169741606956) (lf 59929625469003) (lf 59929625469003)) (node (lf 62129722466349) (lf 9150666042126304673878) (lf 62129722466349) (lf 62129722466349)) (node (lf 3178821) (lf 8117513225325939146764) (lf 3178821) (lf 3178821)))) (node (node (node (lf 42333143965709) (lf 3424627) (lf 882798992432857130) (lf 42333143965709)) (node (lf 837769598330101906) (lf 1008885487811330064) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 48934106587207) (lf 7527172400960118521908) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577880247) (lf 13154115652) (lf 16577880247) (lf 16577880247))) (node (node (lf 5704491029) (lf 112155286667299) (lf 129755526299716) (lf 5704491029)) (node (lf 33539064504349) (lf 7527136358968959959068) (lf 33539064504349) (lf 33539064504349)) (node (lf 9224371956933029609626) (lf 8855446061760190873654) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105595) (lf 945837291111350280) (lf 2105595) (lf 2105595))) (node (node (lf 103914386186389) (lf 963877535526600768) (lf 1098999263142936668) (lf 103914386186389)) (node (lf 8486466157489772093634) (lf 1008906378532012076) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1089999768121016514) (lf 8265060189303468556360) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3391773) (lf 8117234002149041668108) (lf 3391773) (lf 3391773))) (node (node (lf 417827) (lf 79170474704912) (lf 417827) (lf 417827)) (node (lf 121509793800333) (lf 9150395804158429397038) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175194347) (lf 1564680) (lf 16175194347) (lf 16175194347)) (node (lf 3293515) (lf 7969759133148945661972) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 873778601320824964) (lf 3178841) (lf 8707754996888236507156) (lf 873778601320824964)) (node (lf 33538124898317) (lf 7896017190651223769104) (lf 33538124898317) (lf 33538124898317)) (node (lf 1728595) (lf 8855301942174068244526) (lf 1728595) (lf 1728595)) (node (lf 1990771) (lf 105012756545548) (lf 1990771) (lf 1990771))) (node (node (lf 1140973575) (lf 119859854393379) (lf 8707836078174203740210) (lf 1140973575)) (node (lf 16443154611) (lf 963856087935975452) (lf 16443154611) (lf 16443154611)) (node (lf 48934106603593) (lf 1008905279020630068) (lf 48934106603593) (lf 48934106603593)) (node (lf 2056315) (lf 14093639762) (lf 2056315) (lf 2056315))) (node (node (lf 12282159251) (lf 918841538044854318) (lf 129755660517446) (lf 12282159251)) (node (lf 1581247) (lf 8855355975473992138780) (lf 1581247) (lf 1581247)) (node (lf 14832853197) (lf 963872580610719802) (lf 14832853197) (lf 14832853197)) (node (lf 8657838145) (lf 972880879511109640) (lf 8657838145) (lf 8657838145))) (node (node (lf 270363) (lf 113262784577614) (lf 270363) (lf 270363)) (node (lf 13490503876) (lf 1116998268757737516) (lf 13490503876) (lf 13490503876)) (node (lf 135255904018630) (lf 1117004865827668044) (lf 135255904018630) (lf 135255904018630)) (node (lf 3391789) (lf 7748479264659274694668) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4764803079) (lf 3473761) (lf 8707836061681529323540) (lf 4764803079)) (node (lf 131403384971407) (lf 837748701165731856) (lf 131403384971407) (lf 131403384971407)) (node (lf 981902380672499858) (lf 9150593962542034059310) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 9224480056519836713138) (lf 134155384815654) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10035172900632860393480) (lf 1008913528579162128) (lf 8707773033276978577468) (lf 10035172900632860393480)) (node (lf 532533) (lf 6715425576528734748700) (lf 532533) (lf 532533)) (node (lf 8120967257) (lf 8855274924974350483510) (lf 8120967257) (lf 8120967257)) (node (lf 16846266589) (lf 1004421478253002834) (lf 16846266589) (lf 16846266589))) (node (node (lf 3959660571) (lf 1116991671687872547) (lf 118761349382226) (lf 3959660571)) (node (lf 1663171) (lf 9150666010240467468316) (lf 1663171) (lf 1663171)) (node (lf 1843297) (lf 918839882737614912) (lf 1843297) (lf 1843297)) (node (lf 3318163) (lf 1098987168514752520) (lf 3318163) (lf 3318163))) (node (node (lf 1564827) (lf 1080983770423492698) (lf 1564827) (lf 1564827)) (node (lf 120410282221707) (lf 981897974504865836) (lf 120410282221707) (lf 120410282221707)) (node (lf 16846266603) (lf 1008923970718318676) (lf 16846266603) (lf 16846266603)) (node (lf 3440955) (lf 891789699013197836) (lf 3440955) (lf 3440955)))) (node (node (node (lf 11476770955) (lf 3195245) (lf 14764703782) (lf 11476770955)) (node (lf 92484965266054652776169490) (lf 918813494458548240) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 51133264076821) (lf 8264979113515059462196) (lf 51133264076821) (lf 51133264076821)) (node (lf 1117027414004498612) (lf 1004413779524010034) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 12013707411) (lf 1008913529384468508) (lf 108864805060676) (lf 12013707411)) (node (lf 102816351084699) (lf 8264961085922410414108) (lf 102816351084699) (lf 102816351084699)) (node (lf 104576584825608357357895706) (lf 918834385179476022) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153058959399813308) (lf 882782497342062600) (lf 1153058959399813308) (lf 1153058959399813308))) (node (node (lf 33537051025421) (lf 918841538850160698) (lf 8707836095766389784658) (lf 33537051025421)) (node (lf 47834058006599) (lf 918833285130780716) (lf 47834058006599) (lf 47834058006599)) (node (lf 942187) (lf 8855401031261475225664) (lf 942187) (lf 942187)) (node (lf 3440913) (lf 1098997064119549960) (lf 3440913) (lf 3440913))) (node (node (lf 4362346513) (lf 8043483056850111528976) (lf 4362346513) (lf 4362346513)) (node (lf 51132458639373) (lf 1117015860944044076) (lf 51132458639373) (lf 51132458639373)) (node (lf 15906726093) (lf 105012755791880) (lf 15906726093) (lf 15906726093)) (node (lf 3293509) (lf 8707836057283482812428) (lf 3293509) (lf 3293509)))) (node (node (node (lf 81000834017453136196747268) (lf 3277173) (lf 115460130095146) (lf 81000834017453136196747268)) (node (lf 1089973376620322962) (lf 8855401004873196158992) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 119311441748167) (lf 8855337974269622157364) (lf 119311441748167) (lf 119311441748167)) (node (lf 9150697582724241866934) (lf 1004423676336767044) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 99516339626131) (lf 113262784528428) (lf 945863680867319876) (lf 99516339626131)) (node (lf 35738221912093) (lf 8043645193033766928412) (lf 35738221912093) (lf 35738221912093)) (node (lf 53332555817037) (lf 7527136375461634375738) (lf 53332555817037) (lf 53332555817037)) (node (lf 2105535) (lf 1062930883167813640) (lf 2105535) (lf 2105535))) (node (node (lf 88521223348365) (lf 1116999922857476160) (lf 88521223348365) (lf 88521223348365)) (node (lf 8486466157489704943750) (lf 900822184887795756) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7047258181) (lf 981894675970031688) (lf 7047258181) (lf 7047258181)) (node (lf 3522845) (lf 846753699786440716) (lf 3522845) (lf 3522845))) (node (node (lf 15302295684) (lf 1080943082922672144) (lf 15302295684) (lf 15302295684)) (node (lf 990904631520952460) (lf 8264961095818015064110) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16040943791) (lf 129755190755336) (lf 16040943791) (lf 16040943791)) (node (lf 3408207) (lf 7231970434992514236436) (lf 3408207) (lf 3408207)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3162451) (lf 7305793440084505690132) (lf 77978150488493595035746308)) (node (lf 32438747504683) (lf 7084333429808762830864) (lf 32438747504683) (lf 32438747504683)) (node (lf 1695823) (lf 837765193840148526) (lf 1695823) (lf 1695823)) (node (lf 1974385) (lf 122604942049292) (lf 1974385) (lf 1974385))) (node (node (lf 112709673787525) (lf 3449251) (lf 8117540263416377835562) (lf 112709673787525)) (node (lf 33538661834773) (lf 9150593946049359642640) (lf 33538661834773) (lf 33538661834773)) (node (lf 135804250415255) (lf 8043699249423435006004) (lf 135804250415255) (lf 135804250415255)) (node (lf 8121131097) (lf 1099000917779185732) (lf 8121131097) (lf 8121131097))) (node (node (lf 98966046916740) (lf 117660831105068) (lf 8707836088069808390212) (lf 98966046916740)) (node (lf 12685107381) (lf 7600959364060951412764) (lf 12685107381) (lf 12685107381)) (node (lf 53332555767885) (lf 8855301948771138011194) (lf 53332555767885) (lf 53332555767885)) (node (lf 2023663) (lf 801734195516096520) (lf 2023663) (lf 2023663))) (node (node (lf 121508719763613) (lf 981894683016511560) (lf 121508719763613) (lf 121508719763613)) (node (lf 57730333745223) (lf 1008908577555300396) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906676933) (lf 9150548940839411433544) (lf 15906676933) (lf 15906676933)) (node (lf 3522847) (lf 7231889365801174908940) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1409392645) (lf 3473755) (lf 120956211920916) (lf 1409392645)) (node (lf 1351139265865949226) (lf 6863008529720864587792) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 63227623530515) (lf 8265042160611307880494) (lf 63227623530515) (lf 63227623530515)) (node (lf 7718199347) (lf 9932890132) (lf 7718199347) (lf 7718199347))) (node (node (lf 9731956871) (lf 810727102260609040) (lf 7969876248729490063420) (lf 9731956871)) (node (lf 1098981675319574676) (lf 6715398554930970476572) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 66526426882121) (lf 9150548929844295155764) (lf 66526426882121) (lf 66526426882121)) (node (lf 2056427) (lf 14765514844) (lf 2056427) (lf 2056427))) (node (node (lf 963870385950048390) (lf 1008913530592428078) (lf 1098987168515031110) (lf 963870385950048390)) (node (lf 11806492703664705601568) (lf 9150512887853136592924) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 14832738461) (lf 9150566947541339553850) (lf 14832738461) (lf 14832738461)) (node (lf 17249018097) (lf 13153894408) (lf 17249018097) (lf 17249018097))) (node (node (lf 221199) (lf 1117005970372755534) (lf 221199) (lf 221199)) (node (lf 58829979639883) (lf 981894675969933356) (lf 58829979639883) (lf 58829979639883)) (node (lf 13282196226605860044900) (lf 8855446073854818779212) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3359023) (lf 9002857861673805905932) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1140924423) (lf 3195235) (lf 882798990016725030) (lf 1140924423)) (node (lf 12953444497) (lf 7600923328666862616592) (lf 12953444497) (lf 12953444497)) (node (lf 48933972369477) (lf 819754093865517108) (lf 48933972369477) (lf 48933972369477)) (node (lf 13724918087124272185396) (lf 11409285162) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 1224996691971768328) (lf 107212853051420) (lf 129754989428796) (lf 1224996691971768328)) (node (lf 33539064487979) (lf 7600869292068403839004) (lf 33539064487979) (lf 33539064487979)) (node (lf 136903762043081) (lf 864791189650931766) (lf 136903762043081) (lf 136903762043081)) (node (lf 17248985277) (lf 1062972122102333528) (lf 17248985277) (lf 17248985277))) (node (node (lf 10537361547) (lf 900827140072210486) (lf 120960775323736) (lf 10537361547)) (node (lf 97926681079912863791333380) (lf 900815587817930796) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 12987084341976450662432) (lf 927847081992372288) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3211529) (lf 14764703752) (lf 3211529) (lf 3211529))) (node (node (lf 1564815) (lf 702640709660016656) (lf 1564815) (lf 1564815)) (node (lf 8634004080183119200394) (lf 119852807913516) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16846250187) (lf 1117012562409111636) (lf 16846250187) (lf 16846250187)) (node (lf 3375425) (lf 115458116829196) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13624369291) (lf 3285391) (lf 7305712387385840779306) (lf 13624369291)) (node (lf 133602945179827) (lf 9150503874056812068880) (lf 133602945179827) (lf 133602945179827)) (node (lf 51132995510293) (lf 7600923348458071916596) (lf 51132995510293) (lf 51132995510293)) (node (lf 7986896951) (lf 12819333180) (lf 7986896951) (lf 7986896951))) (node (node (lf 14161240211) (lf 98960543219756) (lf 7969903274725300846660) (lf 14161240211)) (node (lf 9224227824150619963546) (lf 7527109337371195686940) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 121510733373595) (lf 963870381587464246) (lf 121510733373595) (lf 121510733373595)) (node (lf 1056879) (lf 76972793364488) (lf 1056879) (lf 1056879))) (node (node (lf 85835946946058649289785356) (lf 1008913531397734458) (lf 1098993765584797778) (lf 85835946946058649289785356)) (node (lf 127007486189767) (lf 1080962874132037676) (lf 127007486189767) (lf 127007486189767)) (node (lf 1876163) (lf 8855446067257749012544) (lf 1876163) (lf 1876163)) (node (lf 3178773) (lf 134148204068872) (lf 3178773) (lf 3178773))) (node (node (lf 15100813469) (lf 810727101253910544) (lf 15100813469) (lf 15100813469)) (node (lf 121509793849541) (lf 7527082325669036064814) (lf 121509793849541) (lf 121509793849541)) (node (lf 1080994218402152652) (lf 105015306240008) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 3293511) (lf 1062926485121990668) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1597573) (lf 3391829) (lf 8117450179329202356244) (lf 1597573)) (node (lf 129205167055019) (lf 6715425569931664982032) (lf 129205167055019) (lf 129205167055019)) (node (lf 113813078204559) (lf 9150422825756193669166) (lf 113813078204559) (lf 113813078204559)) (node (lf 1657386792662171752) (lf 1004410478438940684) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 7526974222789667537028) (lf 3416479) (lf 103366038880306) (lf 7526974222789667537028)) (node (lf 7852236853) (lf 819740897712635932) (lf 7852236853) (lf 7852236853)) (node (lf 9076798002144061571270) (lf 927840484922605620) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 141303956283609) (lf 14966931530) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 188435) (lf 136347495456812) (lf 9003002007648207601732) (lf 188435)) (node (lf 12953559197) (lf 8855337961075482624028) (lf 12953559197) (lf 12953559197)) (node (lf 12839366271999406669900) (lf 8043681238323460374586) (lf 12839366271999406669900) (lf 12839366271999406669900)) (node (lf 1958079) (lf 972870983906312200) (lf 1958079) (lf 1958079))) (node (node (lf 121508719730829) (lf 927853686511222860) (lf 121508719730829) (lf 121508719730829)) (node (lf 48933166948361) (lf 918839882200645676) (lf 48933166948361) (lf 48933166948361)) (node (lf 1876165) (lf 9150666034429723279432) (lf 1876165) (lf 1876165)) (node (lf 3309863) (lf 9002776796880513089548) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1155205) (lf 3244381) (lf 7969939277134040809492) (lf 1155205)) (node (lf 1433647) (lf 819734302656217104) (lf 1433647) (lf 1433647)) (node (lf 102158438002440724053245970) (lf 8043708253324154880046) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16443662547) (lf 1062954525352886292) (lf 16443662547) (lf 16443662547))) (node (node (lf 13892706443) (lf 878307490117713936) (lf 9002893916859104002108) (lf 13892706443)) (node (lf 135252682399922) (lf 7527055294175667142684) (lf 135252682399922) (lf 135252682399922)) (node (lf 66526963769429) (lf 8855446060660679245876) (lf 66526963769429) (lf 66526963769429)) (node (lf 16846315707) (lf 852063) (lf 16846315707) (lf 16846315707))) (node (node (lf 5972860937) (lf 878304193998700596) (lf 13556842570) (lf 5972860937)) (node (lf 1597507) (lf 1080949679992766492) (lf 1597507) (lf 1597507)) (node (lf 778331) (lf 7600959383852160712768) (lf 778331) (lf 778331)) (node (lf 17248821441) (lf 107759119400968) (lf 17248821441) (lf 17248821441))) (node (node (lf 1319067) (lf 131954482479188) (lf 1319067) (lf 1319067)) (node (lf 99740291179273090748661770) (lf 112155823800364) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13282196226605860028488) (lf 1008919572671791182) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3522863) (lf 7748515293456293724172) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1138699) (lf 3342691) (lf 972880879511109670) (lf 1138699)) (node (lf 1974465) (lf 8265006115321614434320) (lf 1974465) (lf 1974465)) (node (lf 64327672045651) (lf 8855256909476329340980) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712114419) (lf 1004423674591936554) (lf 16712114419) (lf 16712114419))) (node (node (lf 1204243) (lf 878307490923020316) (lf 972880880585080892) (lf 1204243)) (node (lf 94905178124558541550665754) (lf 8264952078723155656732) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 136354476007638) (lf 8855301946572114755638) (lf 136354476007638) (lf 136354476007638)) (node (lf 16443613405) (lf 134153237332072) (lf 16443613405) (lf 16443613405))) (node (node (lf 14698111123) (lf 963877534855512118) (lf 14764802140) (lf 14698111123)) (node (lf 112713432342661) (lf 1008901980485435436) (lf 112713432342661) (lf 112713432342661)) (node (lf 9445746397716005191840) (lf 9150512907644345892928) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3326217) (lf 972892974139195400) (lf 3326217) (lf 3326217))) (node (node (lf 270365) (lf 6862891436130552741904) (lf 270365) (lf 270365)) (node (lf 51132458688581) (lf 1008923970718318636) (lf 51132458688581) (lf 51132458688581)) (node (lf 1941613) (lf 9150566962934502342742) (lf 1941613) (lf 1941613)) (node (lf 3506497) (lf 129751768203276) (lf 3506497) (lf 3506497)))) (node (node (node (lf 15944059559947) (lf 3482023) (lf 7305793452179133595690) (lf 15944059559947)) (node (lf 102816619585683) (lf 8855364976076177129488) (lf 102816619585683) (lf 102816619585683)) (node (lf 102762974726248130400632852) (lf 8265006135112823734324) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16712130775) (lf 1062954528037240892) (lf 16712130775) (lf 16712130775))) (node (node (lf 1946329107) (lf 107215269134380) (lf 118760409858116) (lf 1946329107)) (node (lf 35738222026797) (lf 8855274910680699322396) (lf 35738222026797) (lf 35738222026797)) (node (lf 9224371956933029675210) (lf 8265105215404137693238) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 974959) (lf 882786895388639240) (lf 974959) (lf 974959))) (node (node (lf 85837127663780156267462668) (lf 918841539252813888) (lf 1062968266563846232) (lf 85837127663780156267462668)) (node (lf 127008023109831) (lf 900819985864507436) (lf 127008023109831) (lf 127008023109831)) (node (lf 1990891) (lf 918844280784126024) (lf 1990891) (lf 1990891)) (node (lf 3424537) (lf 81373255860236) (lf 3424537) (lf 3424537))) (node (node (lf 1008911880453062800) (lf 900799095143497744) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 121509793849485) (lf 8043591159733843034158) (lf 121509793849485) (lf 121509793849485)) (node (lf 7584211023) (lf 107764957872136) (lf 7584211023) (lf 7584211023)) (node (lf 3195211) (lf 9932423188) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1204363) (lf 3424599) (lf 108861583835156) (lf 1204363)) (node (lf 128654538793098) (lf 7527082309176361648144) (lf 128654538793098) (lf 128654538793098)) (node (lf 1071978770998050958) (lf 7896071250339426730030) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16175194349) (lf 14966423564) (lf 16175194349) (lf 16175194349))) (node (node (lf 918820095555379332) (lf 3473791) (lf 120958225186866) (lf 918820095555379332)) (node (lf 103915996995733) (lf 918820090991181852) (lf 103915996995733) (lf 103915996995733)) (node (lf 9076798001593970114710) (lf 9150512901047276126260) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905708437720) (lf 1062972121162809418) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 3691175955) (lf 878304193596047406) (lf 118760544075846) (lf 3691175955)) (node (lf 516155) (lf 7896125283639350624284) (lf 516155) (lf 516155)) (node (lf 123709890977997) (lf 918836584202731578) (lf 123709890977997) (lf 123709890977997)) (node (lf 8658034753) (lf 882808885621522440) (lf 8658034753) (lf 8658034753))) (node (node (lf 8117414157133615939724) (lf 1008918479804039244) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 119310502125765) (lf 981890277923356716) (lf 119310502125765) (lf 119310502125765)) (node (lf 6912794663) (lf 981896874993287244) (lf 6912794663) (lf 6912794663)) (node (lf 3309867) (lf 7231970430594467725324) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1613957) (lf 3375457) (lf 9002956945263654748180) (lf 1613957)) (node (lf 11745452175) (lf 9150404794865009737744) (lf 11745452175) (lf 11745452175)) (node (lf 133605092909203) (lf 1080959575597416494) (lf 133605092909203) (lf 133605092909203)) (node (lf 16846315731) (lf 122609640030246) (lf 16846315731) (lf 16846315731))) (node (node (lf 7600842263877932630150) (lf 107212048072720) (lf 9002902924058358759484) (lf 7600842263877932630150)) (node (lf 532535) (lf 8264925057125391384604) (lf 532535) (lf 532535)) (node (lf 8120901717) (lf 7379535399074901999670) (lf 8120901717) (lf 8120901717)) (node (lf 16846332141) (lf 16376127604) (lf 16846332141) (lf 16846332141))) (node (node (lf 1269787) (lf 981891933230809140) (lf 8117540281008563880010) (lf 1269787)) (node (lf 680003) (lf 8265123215508996046876) (lf 680003) (lf 680003)) (node (lf 1827035) (lf 8855337980866691924032) (lf 1827035) (lf 1827035)) (node (lf 3219847) (lf 945864778902454280) (lf 3219847) (lf 3219847))) (node (node (lf 1826977) (lf 1080981571400237142) (lf 1826977) (lf 1826977)) (node (lf 129206509478091) (lf 1080976068271767596) (lf 129206509478091) (lf 129206509478091)) (node (lf 7449960523) (lf 8855419053356566134862) (lf 7449960523) (lf 7449960523)) (node (lf 3326259) (lf 8707745985290935238668) (lf 3326259) (lf 3326259)))) (node (node (node (lf 5033517067) (lf 3309929) (lf 13288128550) (lf 5033517067)) (node (lf 1466419) (lf 900799095949033488) (lf 1466419) (lf 1466419)) (node (lf 64327135158293) (lf 7600896326860307644468) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712114357) (lf 860290894866645042) (lf 16712114357) (lf 16712114357))) (node (node (lf 82814444134824463330082835) (lf 107212853379100) (lf 1098981670956892220) (lf 82814444134824463330082835)) (node (lf 138001394393267) (lf 7379517370382741323804) (lf 138001394393267) (lf 138001394393267)) (node (lf 51133398278219) (lf 8265042165009354391606) (lf 51133398278219) (lf 51133398278219)) (node (lf 1153058959936815324) (lf 765688905285599240) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 8043618171440365453450) (lf 1116999922186387510) (lf 16375513192) (lf 8043618171440365453450)) (node (lf 1026930679425286276) (lf 837768490630152236) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 876645) (lf 1080969471202066496) (lf 876645) (lf 876645)) (node (lf 3326221) (lf 990910671452045320) (lf 3326221) (lf 3326221))) (node (node (lf 270353) (lf 7600761199080276983824) (lf 270353) (lf 270353)) (node (lf 51132458688525) (lf 1080983764853276716) (lf 51132458688525) (lf 51132458688525)) (node (lf 13429720636300764741676) (lf 8855446081551400173658) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 3195205) (lf 9002956940865608237068) (lf 3195205) (lf 3195205)))) (node (node (node (lf 42334217707533) (lf 3539315) (lf 108863060230186) (lf 42334217707533)) (node (lf 1089973376620331187) (lf 1080943082922999824) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 103366625961301253300994070) (lf 7600959377255090946100) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16577781975) (lf 14966882372) (lf 16577781975) (lf 16577781975))) (node (node (lf 5704687637) (lf 112155286855724) (lf 134153572876356) (lf 5704687637)) (node (lf 33539064438813) (lf 7600923335263932383260) (lf 33539064438813) (lf 33539064438813)) (node (lf 9224371956382669815962) (lf 9150593966940080570422) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105591) (lf 972858889278226440) (lf 2105591) (lf 2105591))) (node (node (lf 121506572230805) (lf 981891934036115520) (lf 1099008059235991656) (lf 121506572230805)) (node (lf 7896134315035445444742) (lf 1080963973643681836) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1876069) (lf 8855355999663247949896) (lf 1876069) (lf 1876069)) (node (lf 3440925) (lf 8707529812508821061644) (lf 3440925) (lf 3440925))) (node (node (lf 1482885) (lf 963849490866208784) (lf 1482885) (lf 1482885)) (node (lf 130305886822541) (lf 7084369475098456277038) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175194343) (lf 778248) (lf 16175194343) (lf 16175194343)) (node (lf 3342667) (lf 97866467393556) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1089541) (lf 3211609) (lf 111060607123476) (lf 1089541)) (node (lf 59927477723179) (lf 8043591143241168617488) (lf 59927477723179) (lf 59927477723179)) (node (lf 50033618231379) (lf 9150449847353957941294) (lf 50033618231379) (lf 50033618231379)) (node (lf 7852679251) (lf 1062954524816015372) (lf 7852679251) (lf 7852679251))) (node (node (lf 3154255887) (lf 878287698908119056) (lf 7305793462074738245692) (lf 3154255887)) (node (lf 134702322573461) (lf 1008892084880769052) (lf 134702322573461) (lf 134702322573461)) (node (lf 5973401685) (lf 1080962874132299828) (lf 5973401685) (lf 5973401685)) (node (lf 8255332411) (lf 14966997074) (lf 8255332411) (lf 8255332411))) (node (node (lf 14429642899) (lf 927848737299611694) (lf 134153707094086) (lf 14429642899)) (node (lf 1564859) (lf 9150503880653881835548) (lf 1564859) (lf 1564859)) (node (lf 14832853149) (lf 1008908577555513402) (lf 14832853149) (lf 14832853149)) (node (lf 2105593) (lf 990895278289027080) (lf 2105593) (lf 2105593))) (node (node (lf 270359) (lf 963883583041880142) (lf 270359) (lf 270359)) (node (lf 14497161414) (lf 918844280247222316) (lf 14497161414) (lf 14497161414)) (node (lf 66528037642343) (lf 8265105227498765598796) (lf 66528037642343) (lf 66528037642343)) (node (lf 3440941) (lf 7969840193544191967244) (lf 3440941) (lf 3440941)))) (node (node (node (lf 4765048839) (lf 3490145) (lf 9002983966861419020308) (lf 4765048839)) (node (lf 1071961176664260750) (lf 8264979093723850162192) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1089988771729391762) (lf 9150666020136072118318) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 2007157) (lf 1004410480452206634) (lf 2007157) (lf 2007157))) (node (node (lf 10035172900632860393480) (lf 1080971122617221136) (lf 115461338054716) (lf 10035172900632860393480)) (node (lf 8120705077) (lf 6862999529118679597084) (lf 8120705077) (lf 8120705077)) (node (lf 8120901705) (lf 9150422830154240180278) (lf 8120901705) (lf 8120901705)) (node (lf 16846266557) (lf 1004423677276291154) (lf 16846266557) (lf 16846266557))) (node (node (lf 6107144219) (lf 1116991671687995444) (lf 120960372670546) (lf 6107144219)) (node (lf 1728707) (lf 810743593928343596) (lf 1728707) (lf 1728707)) (node (lf 12987084341976450695256) (lf 8043699256020504772672) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3326211) (lf 13556596744) (lf 3326211) (lf 3326211))) (node (node (lf 1826971) (lf 1117012567442522202) (lf 1826971) (lf 1826971)) (node (lf 120410416439435) (lf 1008919572671741996) (lf 120410416439435) (lf 120410416439435)) (node (lf 15906726091) (lf 1080981565829988436) (lf 15906726091) (lf 15906726091)) (node (lf 3473723) (lf 111060070252556) (lf 3473723) (lf 3473723)))) (node (node (node (lf 13624254603) (lf 3244397) (lf 852006) (lf 13624254603)) (node (lf 92487031301390908245950482) (lf 7896125277042280857616) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 64327403610181) (lf 8855274923874838855732) (lf 64327403610181) (lf 64327403610181)) (node (lf 2023543) (lf 11946156082) (lf 2023543) (lf 2023543))) (node (node (lf 14161191059) (lf 1080971123422527516) (lf 7969885260326791331908) (lf 14161191059)) (node (lf 138001260109995) (lf 8855256896282189807644) (lf 138001260109995) (lf 138001260109995)) (node (lf 121510733439179) (lf 8265060179407863906358) (lf 121510733439179) (lf 121510733439179)) (node (lf 1126034063100707004) (lf 891789696731021320) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 33537050976269) (lf 927848738104918074) (lf 9002984000946279481426) (lf 33537050976269)) (node (lf 98531217821735768226848834) (lf 98961684070444) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 106994141370981130044981282) (lf 9150548936441364922432) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3457297) (lf 120953259130888) (lf 3457297) (lf 3457297))) (node (node (lf 6509830161) (lf 8264843985735028801552) (lf 6509830161) (lf 6509830161)) (node (lf 59928551661581) (lf 1117024657037197356) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175177957) (lf 105013292728328) (lf 16175177957) (lf 16175177957)) (node (lf 3342661) (lf 9002983962463372509196) (lf 3342661) (lf 3342661)))) (node (node (node (lf 86321394720907) (lf 3309941) (lf 118758665027626) (lf 86321394720907)) (node (lf 1482805) (lf 8265123208911926280208) (lf 1482805) (lf 1482805)) (node (lf 135804250415315) (lf 9150485879449511854132) (lf 135804250415315) (lf 135804250415315)) (node (lf 2039929) (lf 107764958167108) (lf 2039929) (lf 2039929))) (node (node (lf 99516339626117) (lf 5637505059) (lf 8707809066472044118084) (lf 99516339626117)) (node (lf 33538661785629) (lf 8265006121918684200988) (lf 33538661785629) (lf 33538661785629)) (node (lf 53332555816989) (lf 7600923351756606799930) (lf 53332555816989) (lf 53332555816989)) (node (lf 2056439) (lf 1098959680723648520) (lf 2056439) (lf 2056439))) (node (node (lf 103914654638229) (lf 918844288233209928) (lf 103914654638229) (lf 103914654638229)) (node (lf 1646665) (lf 918836583665713196) (lf 1646665) (lf 1646665)) (node (lf 7852630117) (lf 1008916274136907848) (lf 7852630117) (lf 7852630117)) (node (lf 3359007) (lf 9395552268) (lf 3359007) (lf 3359007))) (node (node (lf 10846928735012479320070) (lf 1116971880478507024) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1062962225558880396) (lf 8855256906177794457646) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16040911055) (lf 129757338238984) (lf 16040911055) (lf 16040911055)) (node (lf 3440975) (lf 103364025614356) (lf 3440975) (lf 3440975)))))))
set_option maxRecDepth 524288 in
private def p38299 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x223c41b8815248e067c23c52958e2a12bc2848f1f25270754948c8430efa05aa947c715095e3c7c0ea8843251a1df63e9877ca51b05ac1118168a4f7078493d528b82861a8c20f84daa5131aac171528780e6484c0b45285841e0b8a2a3c52d0a8d45a6882903b08ce45a2941c5f70bea15d2442c88711093c7e29681d50a12150a76dcedb1e3e058c0b28ed29e3f3be40af8ee49db73bb476d81611e3d4a0680a91090896440293fd043221e11548b2527d8dee1bfc36b443f8c7610fa578cb8b16062bc41778aa2a19714e433b836b0929401680290cb08aa42ba21fc0e9087d49ee296871d0a86480c193527992fa0bc44b5526f867a172c2ba4b8ba4de2e741788b8aa3bb00c48ee42e5863e0b923ccc7c50f310d661f38358a4ef00dc1ac527581be1102939c5390a6a133a938c27d003a08340a882e684bf07d412f526f85ee0bf4684526d867e037c21f4f578d560b927a7cf4f1ea2112c7ab4f4f88ba11447a7526b8e4a0cb2934c33f087d1d3642b88350e99499e04f8234a4cb078c184852724c10b9e18f82e6a4c70c7c35582e6a4c305240cb525f8b9601a410c525d8b1a0a740fe525b8afa16aa92cc6010bfa15d2890c1f300a2082286fca55160a01cc5cf4fe39fc644141c590de8f2308843c84fe387220e148904fc5950e01cc59d4d85897e36127dbc4ab094a12a46c64fab826604b47b943d59f560f547d983d11fc50f567d583d5079e3eda7e1c3910afa0d221eac3d51f573f147e183db1f553146681925918820b0c6285259856e0aec639525780660402886c3d707a6443292ac029249d494e18f862d0c620b8a928c1f300ae0822927c58106951e461ef85810b6a0cc40f98051005208243c8834a8fbb20d43ee4769906a1da2926c02f03f91dae3ef87c50ed53d8e7a88f6308a63cb2925c3db07ba3ba23bac2f103a6050c18b88371072224c44787b90eea47fc0b5825701da0a9a924c0f902d5491e2578542882f14d405584168f4f0c7439781ed06591e5639785508ebf1c9436e466783be1c6429685f10636027c1628837107a224c437877f0f4e22443af886d248a08d406180c50c22184c10285950076014401085b50af208243cb8795106a220c39d88490f1a001c2af8203022e199c0d686f3026e1a7417352458be20c6c04f8232a48714b438c8544a48315fc2eb523fa43e1c7c38845538e5e154a3d8c88b0f61154e29a81ed0aa548f605580cca47748ec87a858322b148ee2bf858121ed48e607484428e8f1d1c3eb5237804a0d1a91ac33b008202d41be5233a1de0f7c7e4523180be0f12917c14b028e0f12916c539233a00740a281caa457224c3d35229836a071c06652278a5a15140b492259072488e4478774a443184c8ddd1bb0ff5487e35386a50ae9487627f8bb2812f170c30240938126002c04b521b80be0f1a90cd21721ea48348715217a42e0f4c1e88fcea42f44c41ef8fbea42b3c9c7a583d11e7d484e0d380c2a4231aa428f86dca41f04fc26e520d87b20f447d651c58a7602d48e2520b80be0f22904cf271e960f7c7705207a40e43d41ee8fcea40f0f6c1f08faca40b3f2c8a883df21e1480e3e7883f908220fa900c02d239200728ffc6a302860b3a8fec63b01d209e20cdc62b0aea19b432e4199833206bc0cd51ef8abe47bc2eb51fb851611ac06880faa3f3165c01f83628e8f22343a3469b8d561c4234bc69b0dee1a5a8fbc18f012947d639086d6a3e70f842eb51f18e661f528f7c85b111621128f6c4690c9547ae046817302fa072a8f4c34723cf175c8f1c7d910bf220c42f4791a3c61e428f2c67b024a0ac23f6c7ed23c7222c3ea51e18b0600ac235834aa3bf15cc2b291dd87ea0d628edc6390d6a09ea8ecc67b024a124a8ebc1d5035a150c3bf8893106d47560188354a3a717042ba80190431042e35484f2820b042c0068104a3a3017404651cf8a6a154a8e5c33d239547368e48100a397172c03483c6a393036c06c81caa38f1ec44458878a36b16ac3c4d1b50f1147163018416a387062c0c486de8dc314ec301841a86a70ce41a946df8dbe1bd437051c1853e46428dfc53b082d46f63c787e7906a1f9a8ddc89310d146e644587ec8fc30ce41ac47338e661f828dbc02100463dba8dac88b10a146ae19c91aaa367222c3c8480b802e042239cc739101546c61f9835890a716ac39bc73710a51f8e39b87e286af0ce41ab51af8bae46b63f6888b10b546ae2c583588feb0374084473d8e7a1fd23c5c78b111a1e4a8d4c7a110de1de28d3c88b0f111ece3d988830f2946962ca85aaa347031c8d0c83d233f21bc3af519d823e048c00e519b8242047400e51998d52052c2794743813e0312193c315064d1d062f887190a5e027c0ef8545106e20f43a1874110461d7c43684dd01860f64308519780e602f2681c2c1057a0ad46684b859a060be41768b85170e13ec5c14d03a32e340c1798b9709f62e62681cd0509f6340a8cbcb93232b0bcc680519387b63d1a8c8c0dd231f18c413c518d836206e40cb4da19b5212946d0518b828e052c1e4518987be42828c3c57b0d0a190a8c2d185051e0a0484d5185a11e0a148645183836606ec0cb4f3987060e441c68f38a303107c4c95179806245e28bfc02d021145f62238459206145ee8bd8fdd07ba45aa8bdc3df07b63f628bcc3eb06b1) (ReplayFast.packedGroup 6 0x4bf4984532b876a13d2994c1eb0aa14c3e0ea930ea64f17bc64b532583be02842f7861110e220fc4018547081612641ad839aa6470ed4990c1550d6a13d230ac3650829183e30a86e70c1d4c7e0e992eaa63b078498b530185d607542858545261220e4639922326014bae38d8326a49f07ac92792eaa637081c11953198ec21f3a98bd309262b141c6505313864e08b43d087cca6231c74193530fa59e4c36912816ca61720fc3d653098e3a0c9c9018544a60f02842045305a33e0312981c86d0c254c061818b6918c201e497fc13d02d94bf62848ca0a5f7017c04a52f982da48942a252f78d5213d297ac5ef06ba102a439c7d110e54bce39887d4a5e3143465052ef80f24bb62ea822ca5d7073c0f591cf0aa2126426185191942329c65680f5022a04fc20f816b0eee1dcc40b882308f21bac26d52e9a5c2151a973c4ad19414b9620f84daa5c71514970c83f10e1481e90380c4a5bf1fec3ac52dd8be608d296dd2070c254b6606392d7a33e1de296ac7390fb54b4e967928fa3420312945c0a1192d4a1e3ee8782a50b12c46505281909620da933c73f106d49560308069237d468e0ef807723461512927c4f90aa1491e39d8782a46f468c9675227835a2132907c0c30c22481e3b18872a40b17e420c455f90ce157a8fdc5f90c3547ce1b28494a3db028406247c38f86210a8f5c0e90c7609ea333c31f0ccd47a60e89286a3af00b48f5477589fe1dd28cbc52d23ad443619891e88e8313f43a0419f8cc2067a7e1c509251d22660ea9226912f4a9494048958e2a491a449c57f23d922462bf91f2911f481c902488d83a2465a445c52f2515221e191928491070f64886487d87be495243bc0251f850d6619e835890eb0c6c93347958a6a1e52437c331249d21061989236906b14bc9074829805647ea12ec1f504b908ce18d8232841307cc104420b83e6082a1d9c33507651f4e0ee87428a8b14b42a2435f86660d7a1b1c33306c5080e0f88202840307c410041ff83e207fa11ac31b04690ebe19a83ae84630c6c118426183ea09821a3c331068d0d16198834486970cc41a5442f866e10ba1b0c33306c110b619b842c89bb14bc26e44098a6610223b2c7d30ec9035e3e980d68fa31f4c3e847c38fa61f0a3d7c7d30f5d1e963e987a48ec71f4c3b141ad908206b23bdc8410ef5200e42088028f8b2104414476190821d82003c7c5000d1d5e3e287568e9f1f143a747b78f8a1eda39dc8350e7520ce41a88328eab20d43aa486d90de21b2400c86f10011eae43787aa8f4321bc3d04849910e2122408c8871021205e44388168fd7221c3f54825911e2092407c88f101d1fe644787f88f77223c3dd479d911e1e72425c89310951cfe449873e9047224c41148139126204a3fdc8930ff51ee644987b890cf219c43e483190ce20c2410c867104120be441882e8fe3220c3f8475391061d4a40fc88d103d1e1e44587868e63222c39848079116201a379c8970de5213e44a86f2909b2264379484b91221bca314c8770c51212643a86288abf212c2af48479092157a422c8470abd1e1e422855e8f0b213c2af4783909a157a0d6c78503591dfe3c181ac8ecb1e1c0d6473f8efe06b206bc76501ad001e39f80068e771cec00347358e6a001a398c731000d4b4601a87e0859b0c5c16642cf862e0b3a168c31705a1136e29784da88f314c423c44778a6211da23dc53108f5102e299840a875b0cd41d643b1866a0ec21d5c335075510c619b84308a8714b42a1453f8a5a14fa2a0c52d0a8145f6230917ca3630ce48d852b38a6e4aca955c1e125554a2618f9288821714dc085526b863a49aa8eec33923b949de19c92769eaf0c7c7ab52658112499293ac33f24e94b3e0ef9242a4a316e4928522f867a48ba918c33d246148e631d9238a4170cf490551e1866247828ffc31723fd486e19e921aa3f30ccc8fc51df8062477a8eac33923a9466628f9198847f0c8c11f441b8a76106a8bcc33d22f10d5619c835489df14dc277435186720d421e5c33d07950f1619e83c487870cf41e144158a761052209c53b0825106629d8418855f0c8415742b386420aca21dc33f08750ba618f82e885c70c7c17142e1863e0b82221c33f088510f619f843c86f70cec1bd44978a72125a24ac5390929124e29c8492855b0c8415642b186420ac21bec33b06f90de619d837886eb0cec1ba437786760dda1e3c33d078d0f2619e83c888830cfc220448f8a72123a248c53909210cb618e832c8a9f14d42a744f78a6e13da279c53709e513c629b84f089eb14dc27a518b867a462a2a6c5350a99152e29a854a8aa314d42a851d98a7247628f2c32123c94b3601a91aaa59703d465052c9831a0412963c83b0edf221c3b752c5827e32b23c0c78103594b0e0158348a583192495fc349257b1f7443f52bb846e4ae60308216a56f1da443f51b18b0e46c295ac5d90bbe15d2959c15302154ac635586a504f94abe05880ad00394ab69128f1e86930cc41a452ab8a5a1c742a152a98e3a12c428480f51e3e489494e52a7a506186a952d2a50892118c22f900aa53f0bc494f52a5a54a115c229900ca54b40bc23590f8a5471aa428f86da887f0cfc21f52a185fa4a7e284927aa53b074c178929b827a05aa94cc45721f54a5e235845721f9067e38a85312516107c41188251126)) (q (ReplayFast.packedGroup 6 0x2894077937d1962077c97884f5192e0e8c2f780a1271610229aec0ef26fa32c49c38c730e3a2fd4942806d144a077c984931901424dd29a8c0ef26fa32c49c38c730e3a2fd4942806d144a077c9a88254a58b1a9c10c4bf5a50a01b451280ef26fa32c45b484f917ea4ef49628c72a62b1aac49f528581de4df4658938718e62fd49ae8fcb262a4a2c0778b69270e31cc9ae8f9b05de31840a486ab12822fd40cc8e171c260b949dc8255144a4df465881df0e3a4a129dcc7210db61b7431891910c2e4ad433c8710a6bb4e1c6398bf501de4df4658871d144a077c5b48077191a4fb412a93b925162da4077937d196228940ef938718e62fd40cc8077191a4d749848223006645442f281fca7db03bc39093ad0bc64bca5fac0ef26fa32c438e8a2503be2da494584f90a4e147c9848545191a0bbc41e807718c2467c9de81490d560b9c0618bf5041e083405083c9238a325a9c3d28b01de477e0f2926a927f0814173493da0564564235845721ea450c01891df06a6130c21d40ef96d228949458ad303a201cc0778cb30e4224f463982fd1f36024c2f1893f1962148436e92f38e02186a49fd387261124f69f680ef96d22894569807303a24a2c49f893d0c0e4fcc639825505fa1c6c98f8f9b26321f3c04981a7013a026c05087610ef60f349f28167192e031c01191c5076a0fc41f58cad218e428c281886f01de4bca9fac5210aa14fce120872516d22894569807303a24a2c5fa809f26ce030c630875924564914102926327e306bc19653ef81ea05a29f6c24f19654fae8d09388a7d3209441c53e783ce148c9c153e5864e05b49f1c77b0f9d4f8605080c2a7bf163432e53dd87e2471464b93db8bde028490753d9874647129ebc813106e151a9eac6350cf94f4e28582fd261148b6042922ca7a3093463953cfa33647f29e6c145028e00729e5c7190a16151441e886d048e2fd45b485f127931754308537f85de4dfa9e3d2a3032a4f16317926ca78317bc1d293c0a787467c3bf53c18c2246ec20453bf904a1ff29dec1df2516027c0618759233e48ac41e85450dce08cc102820718c24eee0a49262a77306bc942d28518e64a2c4a0931105de3184931820f27714d760cb814b26b94ee635581491eae463462882b304e21bdc33c86dd0bca15d29dbc403276b162c32e539d8be2027c40287fb0ec61ebc434939ca76717c404f8837107a48ac8cf886d273b49149ce80c28e83050c3518740a7631bdc37f86dca75f175c432c75710c94c9e04c80b5264e483a9a8c72116d24a2c5fa935105de31840a486ab24c61b7402e85d9042d4eb6390928b0a4e178c36e53ab8ce61c429d4c3a5274f17cc20453a58d5e0b949d1c6350e214e862f98232a73f175496788390f3a08a29cec2210c214e6e01981fca7331f3c41f8546a72f00a403e53958d660b9a9c9c6a90a321b729c8c09f0be2483a9c7c1bb24c54e3609e82f102d94e2e96f80c2a713027c0615387a51613e427f86dd0d5232b29c2c20524894e0e3968550a6f3170410a53358686438a973c58b06ad4a2e9bc825126f24a2c973872d26694dfe0ee807726314b9e5128cb126fe31cc38e81df05d64c443e7883f0a8e126440193790e422da49c18c9701424c6403b92e7191a31fc2f1839f0c360d6c2f4840aa7072da49bc82eb03be4dfc63993110f8e1ee498484f90e3a4e0c646807726a209145fa5383a5162da41848c6126f20bac9788cad048a1a8c0a18bf52703081c168537f849e4de6945937926fb1c8c99a537b8096031298ad31519194de69458cb319620c3c38c8c7303c20bac97592858f9e20fc9428546a6eb325c978935d995a4d3e27d8ca0a5e31aa40a5932aa5d3078498452cba5d21842962c24117e94a2e9658cb304a228941228bf5013e2b4c1278c7303a62da4039928b19620bac061875b24464d3c6468093258a4bc47e552c58a324b149ae534f8e46178c290855103623144159934b8e0e186a965d28b19622b4c17592cb144a090c126937116d22fd46398c8d0baa4c062f8934ea5970bac56981d126f231cc98f87cf0ef61c6c5b480732632069c965816690bb1cdc42e528b95a60bac0ea928b1966093c128824516d231cc5128bf500e61c749a8528b8e322b4c0ea82eb260232349458a25048609341898bf518e61aac2f8931f26121f3c27c84ff100632b49a58155192e13d405183a308114a2e5698719260232340ea82eb26ea13e427f8cad0d524de46398b6900e64a2a9bccad304820c0c5b48bf518c24dde0399366a6eb2b4c175930f16d14dce0188352a69f1c6c9a753718e461484994536f8ede1d729b6c257059d4a2e189931926964a2a9b5c04b0976031c9b4d1a10a8d4d9e04f8207018649149b2d22b0eb14d8e35183a509b94d868cd82b2a6bf028c205535d89f214840b6807519194d6e35a84f6a6b304e40b5530f83aa01cc967930f107a069c8cf80c2a6af19a408d847aa60f17bc98353558142102c1c58612a6a7159413c5351813e4c66193931901854d3e98f88730c214d364118772a6970ed49a4c15509e94d1e9118780a68b050c35182d0a68705b496bd2d701854d060a184dca67f09bc156533d842e0ba299dd21302d94ce62c38350a66f4c64193533583ce14942a8533383ce148c2a85331829613d2997c5ef08114cb60dd80cca5fb) (q (ReplayFast.packedGroup 6 0x242a5cc011012152de0068017012952d615d82c3198d52ce22b94aca963114c32554af8d0a1922a56c61f0c9552261f89488912316d444854ab89ae0ec2a54c04d0e9a16a2a2fc70f0dfa517aa53c62f24d1529666082bb1a71528e01283490e8e0132a50c7e70f05527e3eb87370576496aa4ec2bb05862db2a4dc58d054a07f2a4cc6570d25525e4008818a92b15842b485e6a927219c324549189be10eaa37c6fd0e161a4a72cc31f06423a14a378e58a837172c034821a9b433684a0d8d9ea91b5234670548fa4d200343f04da188e612ac6d0548d856e0aec6a2548b8a66028c0d647358fc61cd2a44c5bf24154f8e9f1816aa90f19fc26a435f8b260d7aa42c0570b720ec2a41c58b23b9520615d8bf6a8ff0fdc3f0547d86222a4aa3dc31f064251e6074863b04f951de01887e090bf217c2eb435587ee0d52a3acd6b0576333aa39c31f064651925bccb9d056e2de2a38c31f06464de2a37c63104ed519ea36831f036a06f418e9466a8db1624926546b8b1a07f2a34c05100f9519e36a81930625519602e8212a8c7161c1f9835086c70e2c2c9803d06c551861c1859324b5517e30d945d86460c7412a545b88fa49b2217c62701aa10baa2cc0df020d310e62182b718c5515e3108648a8ab18bc93a5453a34250c2a28c5f10c2150be255942ea89f1c6c98cc1dd26314e8e21b84968c7318e49d1544d80ea07440b6544b8b164752a24c72d2651511e33084a70d154e9e05193a6a88b018c02c83fea74b077c05093a50a8d510e04481e3032d51060aa86b509e550fe05280a7003950f63949438a7eb1c8c9fa479583da1e52a1dc4fd074a44b2a1cc1e70a9d50de0f591cea86b1c74a18543383be4f82a18c1df0a8d50be08a866108f150b6071801ca857466c00e8265056150a62f78610a4030174900542783aa04fc27f930da61a150a9f6c1d527d945de344868722ed3ede25584b71b7936167db8d851ba550965ee84bf1751507625d941ca847058c0b28f72a843497c27b8065029e08642b8801ca83f049424b541d894a12f46c350e987aa220c87483df2275506e25e8da081c7039c07181caa83344e47ee83d3220d45ee8bd9102a82f12ec2588d82a82b0c7c0a481caa82705241734b69842e17ec5b454118c0602d420c540fa57a190aa06c2ef040e4d12a05c29b2735502601a8106a80f0b44a02d405064d4c460f0820705de1a8c0a1931105a250163dd87c8a8070174a004cad995a0d1aa00c5c1042d4ffe2f882ef040e08ac3cd87a124561f3411981a125d54eee18493baa7fb078498853fb8d464d02978c51d25e14fe60a48f56a7ef18c432e53f3827e140c9244ca7877a055465382e6a63b1a8c98e53ed827a1a8c27f82d1264e05b29eec1d10ec21dec99d53dba342030a9e9c71903be4f6a9e8d3c301854b6696c8166a4cf14b4252811524ce151a9dcd3b9029e09d29e7c03b04054ee68fe93b904ed4f2e2b2924ca78303cc0e7816aa77b09ec8ed863b09e54ee631c84f2a75b047415653a588124e7e400883ca717037413a53878142027c61944f1867e0cf42785375894a373a98ec207248a4c741685359840e49121dec3bd02a613d2995c3b526554d46039920ea69f053c0e55349a5be0312995c6f50df213d40dd91bea64f1dec3e0531d8f761ea298bc03b0b2a491a945c02d01194a1609f84da996706ec27a4cb182820b3a3cbc20900761cec3cb40f181e24d62656c5ab19431cdc3eb4c97a3060332646c4b1255531fe0f3938298e701a410b4c61863e4e925fac2fd27c92da62e591be95a7166c1bd49418d524caa077c0ef19422b4c9be8cb101de31fc0448c8d0192021403f8bf518e62da40f1928b1282175464b8cb305de318418f81491eae498c94284fd195a14dc8cc93cf03954a168a885c1249f090c10b4cb381de2b4c63f8089191a2fd4639937d263a32c264bc0ef15a631fc0448c8d16d217545fa8c7326fa32c438e81e1019201b427c851f0a8a32b441c883d0ff221b41f1861107460e942f491bf192d31fe0778c7f194309446594c7f95a64df4658871916d203bc0f1928b019a48f404c9183192e149c28f8c8d195a17549e04ad395a603bc9459285191a2da4993931719621c8c6508bf518e60bf49278c7f06864dcc851531781de07549e98c7304a64c5c659532796d24a146468ad300f2328408280f51edd4c5e07781d527954a1656980ef16d24a1417e93d0a5fb158c2b7865ca50b2b4c0779371196207545fa92fd18e5329e10b82130b964d225fac24d01dd28962c481fc81df28945b480ef26fa32c40ef938718e64d3c6468bf5029605246568c6109fa0bbc9844bf5a6a22fd41228cb297eb4d3c646935101de4df4658938718e61c745fa928500da28940ef8b6925161754993931705de318435582e7040a017411c8091006200b40ca81b726d631fc9cf932509fa325c656841923320d6c1b2841d194e129408a854708ee4d7640b883aa62f2894077937d1962077c9c38c73269e4c5c646534fa70e31cc0778b6926ba0bbc63086ab275a32cc0a4935101de4df4658938718e61c74942806d144a077c9c593dd27164dd465680ef26fa32c45fa934f22a14e2e9c3928b16d231cc9ae82ef18c21aac172928501de022c5fa85cf24ba1b7a9bacb69270e31cc9ae82ef18c21aac5fa928500da) (ReplayFast.packedGroup 6 0x15e47198e7107be0e4442087d70e6e496c33f86892a7537b63da85b71d623a3c019858f0fc20f342bc87030df6014c2d985d710c61d5403e8159020a36ee15282a10db11ed60108df88b6f16dc0108dfe8b6f37fc74b87b51d62014c19a8dbb006638ec0f88107019e037439d8e630f1e16da6f2c57d2a6136ee01d8e3a8f6b0a9475886fb0e123b4434986851da253ac76192731d8e11245e641f5823207d475a47878722527a0fac2231c5207d473587758542163c9cd41f59c5236ec08c822300da07d22adc663109514ae598807314f107d629a85371cd60ffca8d41199c5236eca918119036e3ac4a91852b29d61c0c0df870903ea00cca72858929ce526ca05827f1d2618f417287d50fb61f5c8d388670e6e156c7328e3d1c0616de15594bc8ab71bec38486931d62548c29594eb0ab649cc752455b9d6216dc3ba839124b6156c2ca864908a638da3bacded043a37922dbceb10e1a14e4384853b0b82474c10c85910b3a00442d5837f06ed07d6a9194eb1ce20cd40298e790b12502c72d8ebd1c6237c40fa80d50f6a00ec39d41199b7638a4a918eb1036e0464295c57d0af60726a808e86836f00a40108df0823336ec71495332a4653aca9e87d50f623af408c83d31d1d04666dd8e292a7a1f7c3ab86cf2a6613e438186fb0a6a14e40db81bf0e1214dca7294e702320b945d88bb517662dfc349832d1c862ee45c784a30eea4aaa08cd53d0fbe1b3ca7595232a661f543d88ebd0fae1cdc3ed886700da1c0c0e486fb036e06fca72858929ce0b9413f832d019a1d5c72187090e0618f41988eb10e1a072429c852b0a7617742f18255047e08648e9804f002216442ce807b06ee0dfc92d85a90e2639742db81190d0a39922dbc6851d8904660fa81d10f620354313800704be09843c3809d0632046433186a1027a16dc9134e5d9d223a6472e86272961390e03e9469009e014c721953f8b82086275ece791cb6035431394e704fe3af412f553daa4653ac73b86cf1d2554c61a38ec9872237e275ec2ab1c613a4e75e8e931d22114c74c4e939d621bec29a85390e120f4c74983470d220dfc2664ebdaa3e3a3a749c3d31d7a0d1ca9a8e929d7b0f4c1c683469d2739ec7498ec91d7a114ca8f53c3a7860312a76c6d329d910ae398842b0f0d36ee6dd8e28aa5b371c6e584ff166136eea758e9f2a623aac6dd844f1d7536eea988eab1d1e135c6dd86fb0e1214dc3498dc69b773aaca988e8f29d653a429a85390a6e54b47648ec5088a36eaa96ceb10d063af4227952c9d4b3a943448ec8aa7749cc7494e338b2a38caa9cc5951c61214e429887a9d4b1a0c7524dbb89ae370c2518dbaaa6f037413d55358a6a14e41bf84d2aa671624a054e398b2a38e2a98d5011c5154be9708610aa5b135c29a85371b8614e46dd84a51d493b0626b8ec0aa57163415181fcaa5318c406e829f04f5549e1f694e0a9db520c29a81b7037e14dc96694eca8ff00fc2cb83609b6b12f46da4fb78062161ca3f43b1897a3eda000c3d10b66202439c87f10fb60ec4000886eaa4b0fdc966552387e654862c392d0aa3f0f4c1a5489184422242a8ec56f0885546e0c68528aa3314dc29d951780d2172c1e555158c6209eaa88c3e72a21544e008808caa2314dc29d83c50786002c2b187e0aa1f1634926550d8a7214dc29d837506ee15a400883caaa170b4c1895509aa021b5aa83c3dd0695541606e8106aa07002c1e553a181464e82a80c033293553fe0ea94fda9ee1512a7dc81f0fad53e638c92cf29ef4b843095303a6061f32a7ac86710a953ce1478e0ca9e312ac65154eb8a7214dca7554ef81ba495aa76c1910a5153ae06f843ca4730cfc91c54e98cfe49caa73c589273553962c494e385424e6aa70c5370a76537e2df83c2a9bb1c8ca1cc5252871536e35a815505cd53661838f56a9af1c9c34c469b8e421a6a996c1af2659535601f8200a957014c1eb94aa8863157421854d38e4e4d2c34854d185a60862a67c6a909dd1da626b8d968c971da443f864aa99b17042f354cb8b7e0f1aa64c5cb0791531e26a866f099953162ca803b0401530e169827a875f014c2d983aea983164c1c5803d06c144862da8221224152fe35586d8a97b16549e7548b8b260e2c2d543af87b20ebaa3dc3df068d507e32d86d8a7ef019c03482e6a7cb19eca0f51af80a616cc1ec91af075d4f2e14f93f6a717137c93a52c18e3a151295bc1d327c93b360e9871b27c93b0606a862708613a16a45884c9d030f442d985d6800b00141304e5984c21edc3c24e2f805a388e06f810297170c7c1908b8b1c3f09d413b800d0aca07f2705c8790c892e2e14a8b8b1bde1bf42e787050db12e2e6f78b8b1d6d37be18f83211d092e2e73f8e5928f60c7c37e870b063a18fc6f78e0b1c5e387c760802b08d6034c30f82911c460a54737869317163b32711c31f06424f2c13b4e0b9cfe39647118e0a9cff0c7c190829b2715382e705829528cd382e0da81bd1c16064431f831f0dfa1c2c18e8e1d0d2638ae3428af09c471624a3d940b1c452e2e3428b8b0c924adc07d4e23a8da09fc75686851c4638ac6ef861f08a600941c892c09c4704b46fa4def9d021624a058e23025a37ba72cce590af6160c73f4e59863e0c8472c857d1d9e3a16318829d04ed396612b8e59053a3a12a5dc00d002e)))) (q (q (ReplayFast.packedGroup 6 0x4c2638a81db097a151a943c0092a254a0625e84ab179d49de5ee84a517a549ce0bc808ca4cf1e3c3f391f8a46f2eb41618b8ca3cf2f341618b92a3c71be438386590d25477e16c8218a3a70d7423d5199831e024a8c8c74d009945ce3429172a30f1a8c940510d827a22627d2c0170119110e07184429f3303dc54d4747804a01343a388409e4b0524172460d907a21b43064ed18fba07d2765cf9907a23e5a764c3d31f493b1e02e80909d8b0b9ca09815101293b0e0128391007653143b4c76900993b060f181909d7f034443e4ebd80ca085a08cc33702313aee0ed92669d6b075c9b54eb18b024432735c6731cd53aae2bd94ae8a2711342894ded89f637b2720c2932965329e35a8ca6833f128c0cf4e3f9c8238fa71dc1d51c75374e25b8dd29c2f077c70b47e989461fa2752c0292a3d1a6e18f869a9d3f00a4a834e818b023a0274cc30d28f93a5e25e94169d27028c9d44e9182864d8a747c1df2611225629688949d1704841594e8785fa4c7a741c6732745250618591de910f14744a048778d66221a198c33110ed39f605592049cf714dc8cc4e798b26165482b41f58afa07d273bc4df079139c6019818d05420422735c573233a00741b68494991b13ec6464e6583c6325a1dcc3b9015e1052731c545273e102a72ec14b09e515360f3854c9cb7010c1bb4e59837206c40c94e558b860f2a727c59906f1393602081ca9c97041c0c94e4983c6029c0e54e439c863924720838b21e5392671f8f269c87390c71f8f249c874374720c391070a446a71fcf4907063cd271ec63904f514ee29d80ab039538ee27f85428a270f3c26b8ec10a26202641788089c7312c428490389c6f38dc07a80f318d138de56080f715f138ce20f8503206138c617682f1159d374e258849f1ba538a62e580690a4e147c1e44e218bde02843e787cd0ec2200c43693550189386e2fd85749c33145c1da932b0aa206bc0d984f50e0246fa70bc09f27b64b3a5fac1d50e3a2fd2708c0a10bde102a707c1ed0e5e153a706c06709ce0f22704c05d0431381e37c87010dad381638f86909c0714dc9a74dff8d56098c18382e503720ab26f9c4fd259d37c60f2832c9bdb126c44593e90a8137960ea816a994307540b64bd983a64e32486c58f24ed21f6310825e8fd31c540ed93d7285d1f7e17581908faf17bc9d247b58e2a509a218c4d7086252aa3abc58f006e1d5a3c2c189020901f6096807c8ed3469c3a2470981ba00b40834201807616ac3c482008e07017410b46fb8e9e1fa223ac44d079e1da21aac4bd29e107162c3803106a906de018835680fb38a403e81b70a6a14dc0c581c507f214a20e2c1b700fa062c29a85370a525404758807d036e071423a83cd29d61bec74f861f1d751bee7648ebb29d63a7c22983450fb6219c8c3447587ea39da0e2c5790afa15ec7418ed107ea53b203ec1b700fa381475881c50df61c241598e070e061a4c71084750d0a38443818e2129d63864019878519da0aac70480dd05360424077818d29e51e1622984491c1e386c2c78757872e0d5a381d4eb1c3214e429b82a50da646447068e0905020aac6258c49083e311a23aceb129d6386437d87090d263884342875708ea1c0a3abd4eb1c3214e46e084490e0749cc70d45b783be48da0dbc7030df606dca8485b68c3b037414d9353281516de0db85b70e061bec36b45b7836e01f470287030df6543c0e4c2a30db906de03e8e2903920a940db41c9a9ca1c0c37d86da836f51b470b411981aa189c72c407d823254640e494e107d238a40db8e490a6e14ec2df83cb009e53841f483cd2a4e3ac47558e7729ca379473587df0eae01f2214c0170016040a03ec21d02ca01f20e4ce29023216dc73b811908523ac475a857900520f7c08c85b703921e14a7595190c3a1f5c43e87b51c9521f6a8c861f2a021ed472a47d7a9d61c0c0df8e790c3e189c7438e5b0da60b9ca94461d9cee54643da8e4d29d218723dac3df005215e4a9885b504420f7c8f3461d8af21874a808e548f23328492d461da9d6392c1988453281e21f20e4c5b71d6215e4a8c87b50392393c71f833129d6392c226887d0fb61f5c43387370c3a187c321461daa323ac46f8925b28c20dfca868e40839316dc75894eb121a072475885b729d624346f8857917b237b430e95011d8a113431387911cca0b1406e829b04f537c675885952a0238f26f6c3df066216d411081f323dd2f66a808eca921b16d40f98579121a0cc45ec8e391d7e114c30f928710f924362da822103e615e473c95391bda39f23dac5b71d6215e4a8c87b529d654044868e3f1cf254e473e8e8703e608842da8ded866e0f8430f91ee921b546448686851ca924361ef8029044219fca9a890c97b30cc4232889123c621f23dad5191d621ed47268e7b044200a41ef890d06fe0e0ca868e8a921b16d42bc910c8f6b1a247584785871a08842da910c8b6f540438186fb2a221b5a214d5191c9107d61c88840823338a421495011be638a408c81f50b6e16cca758ded085237c41ef87b51d6215e48f38e92885338a408c81f51bda00cc3da85b729d63ac46ff833500a616cc7018e7929363ac4a9c85790df614e438485371d0e187c349868517a62f6448684290f0a001c01d8e309c073ac40fa8e29023216dc1ec85b30f6a15e41c8910c9bff) (q (ReplayFast.packedGroup 6 0x45343429148acaf07842a356558a1658fab29c18303dd59460748440ac9f146436b564dac9a0af41608a52ac9b03bc1618a12abd3098caf482e4a9d753ac8e74a37946e0b0c15d8a28946f294c15b8a36ac9706bc2a8564981664674af2c371008935fe74b95e5097e12dc6bf5647a1de452c1e8912aac8b0da402256438582318ab20c1b105655856b0a8f44a8c31c043839460ac7f04f4650495792fa0adc4ab55138e1e1c340709512ac670cecb19563d8b0e0e726eacdd5097a12ac6e8563b88fa0e72b1cc59906f958de1b284ceac6b31ac6298c6d111631a2b19c33d2b6258c60558414ac5f1c5438b8d66ac5b029c022562b8042008c7b9547599f251d282cc03d00764162b14cf45222e0e2c8a456279a6e58961618d8eac473a2ca155621ac420e341c98f16ac4342ac1c78f20ac3f433c85383911e3935ee25b84ab1af5587625484bf096a3702b0dc4ff0a1235f2b0cc5031ac1585e7a290ef07224522b0ac12d2049584e00b827aa95752ac638561183b6359ab07c59906e958062b09600ac1b0044004919b0089582e07a8d568a77055c29d5609a03e40ac1e89008a83b0b0c6c64d85a83a3612b03c1cf15fd58162be8746ac071c5c38d8d8e88eb44ac877913d08ea451ab00c5630c0957fe09f813d1a4d57f62c08746a85b1c3c3868707008a125c19f942cabf7028c73155b18ada56c2892c5c3078d3d7e2d28f5f224a0e1488555f980b601640e555f780620232afac04106f157ce2e28216abe301940e555ef83921b5aaf6c4a302365772af5c26329b257a60dc82b0aad755ac97f55e78012004404a55e59d2e372c25a8d8cabc70e4477155e1805a025400b8102abbf12f425b8d54a6ab178c9aa51878a5a461c71d55dd89fe04fc8cb5053a0a6150aaedc2bb17c157662e2821498e7171463955d7874a44c23e1c1d5027a54e43e182ccabab0aec1618cceaba700bc8e84f258e021be436c83f90db50c16182826b1e495746329863cab9f03d494a55cd85762512ae5c2b516d957263fd935eab8f10cc31e55c5a9b614a2ae1c52506221b72ae0c56b0ade1812ad0c5331d221a8cad04bc797762ebc1d28bc6ab7f06c42a855bd857a03baaddc33f06764f944834a9195222a341788b5695230bec1768a909d7b0b8c75e82e4ab73054410b55b78e021c1c13895abab560ac2742c1130cc63a12a8dd5b72a362f72adbc4b72a362f22adac0f506864022ad9c707056556c62b88604ab5f04f417a9248ab5b1324a1b55ab83720ba2ad4d49725e9569e0a4830504c60b92ad2c5c50e05568e38086f906221b62ad0c825109d567e387870d02ee03fca1f81caab3b16ec2f34e1b8bfe386a963c50901ea150485ed2c702693b2685e8ec9215940d681a84472025566e007801901295666387870d2392040aacbc02d0205565613382aeab271be438386510d255646249848f02460de25b7cb8d056e2dbaac7c33f0676123a5bcd49d16f1563619f863b0ae92f3648885749217242c2ba44b38a4a1b6a253c6a30286136a24ec4b3094e12745e644b3978a12cc5e9558b89762f22ac4c62f0cb9561e03c8bd8ab0b02dc0e555838a3a13d2650cca10a81560618486d8aaff0f847d85545892a551424754d5a4d213da9dfce91277e3a4a5d3cb9f16fa2e847488ba6a8c313dc0dc8496a16f03dc07a8aa4a0a720e403c922325fd1e2685b90d7215e414ca6a878928c155f616182c116b155ee4088470aaf30d0c1f255778a4e1b72abac0f502dd55ce28f9330aae30b4c10a556f8e2a151aab6c075152955ae9128540aad3098c8f25567a1060e44838556583da4fd2ab1c11b08f1558636a8794aabf5584aaf8ad0aac303cc07a8c9eaabf03dc5974f99aabe3e64546555f81e603d45af555d97ba556e15d8b74a5274a4c2a25559967612c45984ca1a44a328237dc03d06c61bec02655579f9a1a147e85555a73e3842aa9cee11f9a0e447d655518df21c1c349554f86060c3413d554da4ce5352aa5c41f08f133e616182b719f155260f1853aaa8f0e948945545823e1102725c3430a1a3eca0a3c017028e392aaa1c26329b1550603c850b25ff075417b92feaa7b13d4277814f24d1443607a910caa77142c6d5447b8cc211eaa9cc7190a8d54d62808d60aa671c6429f54c385ee530a306c5a50c193f8e28c84f49e573f8c795460d89721832a98c4a51b7d549e8e48126aa3f12ec25e8d388c1b1c643068546aa3712c425e8bccaa330d94302551381ca072aa88c0ab2a212d5615e82b716a9544602d805f0a764dac20a550d85862d12a84c155029a1102a83c125056553ce25d9430a9e30adc5bb54eda34202faa6ac59729a953ae0d88494a50306c48e743898712446a93bd28124ed4d8e0729362a9d320943e4417181c611020b7c16f033a05c2a0fc7010df2507aa70c13d01f24a52a61c13d252937566ed84a51ba952ce69682c31af152c669b82b719b152bea5780ef0576313aa57c2c1056a33e2a55c2c11ad5527e14c94c2a4e7016c939549b883e1fa2a3ec51d0dad505e79c940f9b9a12c46ed53d79ad24ea62588d58a7470554174538d80761d1a2d4c7890b5133c608a811319e13ce625e84b71b913cae7ac8f391e553cf679e8f6707063cca9b5c043090a0dea9b1c2d504f54d5638086f90a421b5a9a9c78904054d3e3318113244d) (ReplayFast.packedGroup 6 0x76c801c5d525952b5e30687010df257bc0b88d8704a2090c56b960109aa0d44b0b4c97840e4e8256bc4f902e2361c1288243049a183486a9003258217a486a8c97060e576456b4c97a1aa17eca0f951f192d4b066c384d4992f57642f48c971e4544c68989538992f033464b81cd0e2a55ac2a191318b4a53da86ac1e3019942d62d28612a00705c46c3860d049a094427c90b503b21c0437c85e90e0e1b64175927b127a0b0c9608bdd1b5217546ed4d8783d603326bdcd7b1b06127c6c34ce18e021be4ae14bd9856e33820e4c7070b325644b07417184a2090c126860d0e1e1c0438686f9019656940b890032c02475426a8d7f03920c44042807f2776484436e84f902f6072c8ce919b2c1e59b45ec90d524f64354955883710462e9c17782c31a29435615b8cd6839343546bf84d52c024754ad2806d2bce393c72181c917b334b45c68d370baa452a0e4ce4f1c861c0437c8707039213e4369852929b62f641618af0a1ab58048ea95a500da1c0437c85e90e0e568c36c86d72bce0bac18384f91c9e390c5ec8f23192e2bcc67d969b1a23076cb1f4bd9927a1f3c3bd92e9161a2f64688500382e2400c85ac65b20a7194c70d50038c1a568c26a95e11afe585256bcf232caa5ab40ed956b15ae34b42ea8b8c9e47414c5e3cd451ad617545ce4ad7ad5a55ac2d29148927b0764b3e8717064d14ee161951882e3090cad280cb04a2093430680b90df21c1c9be94370aa25784268851908e6579c49e86d30cb6194ca2581710a76393c721849727ca06e493194a52c4a2b5ca5992370baa42b47919003216a435401586fa95af2bc491b82b905fa2b5a29dc5fb2a3e14ea49ed37d2bce1be42a88519286e1c0436c83070a7658048ea8e4f1c8624f20b8c70f0e1a05c249ed5e1178e34b46988b8d1a6e175449e4bc7abc22f1ca5992370baa58925e3d23100da44c487a8f4b22aa24f41c88c25178e34349ff8d808a771c3c2fd85ff2416544420a809526d6003429d4957ab9a255ab4bd03108a6403ab42c2b71979582eb058b00ac0b00f4b0255d18e021c1cae855cd85865732a30d461099d59e6a9992e1a5c2183aa30d4610a51530e06e81029f7b0e147de508397362c0468394c31aad325e5cc8d67210635a2306d6790c1a078c1888c968c1b59e412182512c661c1cb42860cad0f0aec56a551f9d2e386a948d6a71ad13a5e183826b2b711836b3c93710486094474b824d0b761c04b49860d2d0e5a5cb4583f707d24cb427a951f1ab235ac5818d692d3257fc25880f50a12076c38c92910a85547e128967926e23a5c126951f2bbe1c540ed96930b9e17a49659474aa3f59e49b88e97049a5a9a306d6932cf24dc41288e97049a173c2f4860d20a735ac6b481db2a3e5aa2306d6932cf24dc41288e97049a173c2f496a703b651d430696a49a87350c5cd8b012d3a414c6835655ad3e5abc5ce8b031a8a35a45788d0903b65952b57d6ad03b61c54965956b9a862e6c580969d1a0e01e4ab556ad9732359c841cc1b1a6a34142d2820721055a7eb4d969ead57076cb54c71925955a9e15d8cccad4b0aec66056a39ba6577c6ac4e3981ea38e2b50ce1b15ed5a1e36a9686ad3f547c6b4569d9a86142c580565580f25952b4dc4bd097e34d2b4ac1cf27dd3a5e74b831103c659e464bc0890a4e325ab48c1e124071c742a3920327f95a06b408aed05de2a7ab3ac3f901993a5e38385bb04860944b1996791d2e5a1416196752d265a54b48824d04860944b3a967905861c1cb1996852d2a1c74b49967d0f9e20fcb2b56978e021be41839696ad335a4c38086f905d62bc4b4bc6db053a56e2b4ad5192d271be43839498ad2312641cf92f91ba637062528dc0ad1f30f45ee8d29040e089aa9dc6570d293a5e38382512a7612641619675049a173c37c85e90d323a5cb3e567b89762eb274bc7cd10da3a5cb3d53998e3a4e62b46c2fd05e22e2267ac2b719e95a0617e82f1170d54ee383824304a258ccb3c968505860934b3a968f03b2173c38086f90e0e54ec36d8693060e59f43e7883f05425a02a9dc1d90e0e195cb3e87cf107e54ec5ee8b3b05fa5a32b47c6f90e0e13e436786932cfa1f3c41f92ab2a315a3661e8ddb26022ceab40c4d52a7630f45ee8ddb167634a49ff9681228d5a2e1ce83a125f2133ab43c6cf07e65a1c1d0568995da2cdc54f940d156d5a1e2dd87010df21b6c1f984cf25f20e72b42c2b30362070406696838102021c8cd55b9a51256e47ab568182c24092b24c70f0e1a1c1c8ce942d0396124c2cc80e70c0a592400e567f83620704066553b8e3a151a960c7cd10da4b04b3d871d0c2254ec59e567d83b259f4af58af127fa4bac6ed567d95c254649fe82fd16f14b063e787cd107e21b4960967bace2376a585cb0b15ca2ab4a068a94acf316ec12896729b4f37242868da6acef12f4a12567584a216ec9b8967383f2179ab38c71b0c2159be19d83390735544e380814d2a260ba2570c2b715c1546615b8cf6997f0adc65f532796762f6469452f98b325462875c2f523fe4c9c9f9488383be4be21eac3d521d2220c1f083dd21d54be603a850b25f159b6b0e8f2aacd714842025669874a3efab33d1eb27c9599601f8202acc7432c2ba53318a364cc2b30c0a1013e30c2b2fc5012b41597620f902eacb707640e789d0acb3))) (q (ReplayFast.packedGroup 6 0xabcaf98d43a2aa350c7888ee704422de26a1cd43007a3f34010804d0e8a1ccc8fc905e9a8704b480d493dad16170c1ff470d84860944053860d26e21354b1984cf049a022404080c90196021c98184cf233a5694036942d0e1e1c34267919d039604dcb0095c12b32435426a84990e0e0d6c2cc836d072e025c00e83fb2a26380c27c8da105d624f42f48d4302da32843b98d4b2b92306a49ed0d5127a49ec3e787c70ef61ee40b696889b431c1cb118da11e364e660968ffe9b435804ae090d50bd22bc49cc8da119fa1c4c2a1883710721fec91193a926be350c5a282f718054ea66a393ef2d414e665bc82fd15c133f667e8afe823307cc1638118a607029c9b880c9048609442fd8365082a0facb455057807a00ec82b510d85e2259a572cae515e62e3417b8cfa9af758746bd50d583b2581a829c7010df21b64a0f9052a1071c0437c95ee814f5a4c0534f398e3253da6d3c71b26064c7a6a1cb032d422bfc5718aab15261c5429f8207106e48ac9d04cfd9a0a0bdc5cc4b0b89fe365a572cae505fa0bc45be4ae5952a0bbc5724171827a4ada053c251048658cc0b881bb0366070406480a70622460c0c880fd2b3d029e38081710376090c05295f3174e0944064824d0c1a17a486a80a719fa2c2c6d3850d0a16355267ecd45171e2bd46a08cfd2bbe0bdc6a14da79b421c0437c85e91616512c5cc8b9d1b4e1c5436c863f2a3644326d0cd6b1ace582c8414b0bac0e2bfc5808a932752400a053c171048609440559601037606cc0e080a5014e032458590d50e0257cc5d395c1224a09343068f391b424e64294963909ee523c1cd5399a1aa05c40dd81c1014a1c0412195f3174e0944126860d0e0e3ce424993991b431c0437c86dd0dae0bac6d053998a5210d40fb943e9e7343540b881bb014a1c0412195f3174e094412695cd05d63ce46d0c2991b4143560b881bb0366070405280a70156032458586f9286e130c86a52c1921a48628d4c2bb19894356b1c8f23921a0e725d3c30705cd2c2e12182512c024494126860d0bd2393c5858ba71e46435426a9628974f1c0438384d51afe0d44795941d258213e427a83d52c362c12585ce4f04860944b0095c1224a093430687010df21c1ca1b85511fc60d4426884f91c86125cb2894d9161648646964b0b9c9e58041a88e43224a0764ad991a92c4a4bac3e787c70f921f143dc879d174e2c2c9779398a81f48cca0c540dad0e2c0a9cccd0b184250346b94d0f827e04f468753278576330a8d4cae105fa4864670c2c317712b861618ae082e30944121824d0bd233840b882eb060e0c4479c82991b42369c57f8d411aaa14348d44da786220c1c17593269b4317a438381d9127a1f3c3e6883f10da503c6d38da10a16141c9cc8a9a9b431c742a38da123ca2f661618bd8a733142c2838b31165e12f48014da79b4e2ed454f850d1791369e6d39399058636a26d3cda71671503e974940f05862f72a07c707127a1f243ce95c3281e5a346d4540f8586568ca074f3986220c1c17582510486093430687010df217a436b84f91e7246a4993d3a92ab23a645c98b9d264e2dea9d4d5df27515566b038d431a8a35ac801c7192005350eb038d430e2a400c69e8af519fa4c9e09e95cea353581c6828aff1a82306c5cc8d671aaa04f403c85d5040e4fbc8d4822a9e731be4380860d0dae13e4128824d0e0e24f43e787cd0ef621b4ac8951b25d23ce4aac8da900f24c9a79ccf392af65a32ac8c24d0486094427c95c2aaf717a49ccc5d52ce12f1e25e8bb882e333840b8860d0e021be436c86dd283e194c5e381e3273203329ebc7bf0f564e829ccc1e30e1e1c34a41808500fe05ec0e58e1b233a133c1cd80432c712f1e38086f90c1a1b6431f86dd19c2094412685292b224e645e38fc3abbe4f5a5e3d6070bd23f0c6b48d6b178e5aa27e1d6070bd2350c389957b1a7a2e3c57a8d4119fa4b2c07a813d1f8555ee27c85e9221b581cb08910d2c5e2e645c98543259603d441d83df2af5581e0ed9606a21b5844b178b99172644345bd562f8baa431c96582f71a09584657f90031525350e6b396112c5e350ab46c4b71b3159f62588b14a10b3f3c863821d2109595617882fd16fd4e661288ce10e021be430686d90486507cb2a939902e259fc99690532cfa0e841cf87e1001258e2b3ec6f90e021b7436c941f0a525644aec90530e0e432c2498495012e10d41b6806b2cdb07dc00e565599c25736126824304a21be430687010dba13e436c85292b221264ae1c2c30e0e59f457887c924f61e745ee8da91bb6568e2ea968eab23055414e94d8a7331c0437c860d0db21b74670852909f205c41288243049a01b4ad2948329b60e843838499058659f457887cf24f61dec9934ce182e20944121860d0df207aca1b84c319c203342a895e70a32547c9cc556b85ee33f29ccd3992ad65804b1c91dd073955ae0fc8e1b052a5742a8fc70f0e1a5466071843ca733579c38086f90db2507c32994831c3658e41ce4ad7ad1a2a841778aee82e305c46c38d7f15ad3c8eb4d8f2295af05c46c38251049a183438086f90bd21c1c56b90d503b2546427c86dd05d60c4449e9399283954662f490d50e0e03340f192c1161a362c6ba8ba9289701e42ea8fcea5834aac42187d1058659f286acf231a6a34b45c68d370e2a) (q (ReplayFast.packedGroup 6 0x4c08156b780be00b404856b587e2017c04856b38986154a1d6c5330a5e0eb2b58c52f0a5a143ab57c1591c454b56229834925aa10b629785310c3e10b2404c52f0a62187c22796af101210b2b57c52f0a5a113c287486f8a5e14c4229861f10de4b5421656ad80b2017c8df43ab8a6614bc2d983aa86bf14cc298835e875b014c1d656a782c21442b52c3ad105b46e4416566386720d34b3156a18e5a152a0a0c18b25f501568d9805504120504398569f8c4e097ab4ec02100991e1e2ca87d50f0e469c9e7569b806e163c0fe54ff8bde1424a7f52558bf24954a0056998a321e52b49c64f0caa386ab47c3210ce21c42a64c069299141d618886dea0df19bc3494f09a0de41d41c58f08aadb01dcab644958cee1252b46c2db25895a2e31b86330e2118b6316862b0e215a2635582e8ad0f07449a8568181fa03fc957565b83ba0bbc19352dd81464b72b2ac7cf107e50c2b28c66d0cd615d2b24c71f2c67531c349562f8b823822b15c72b0615589639392b50cd6193c34951f386ca47cc0e0841888f70454255847aac430954acfc0b50c06567a185c30b1be1587e35486a50dfe131c70286552a8a0dac90f561d8e4a5262b0dc7192861584638f86d6910b0d94a08468b8e2650c441d883d110a21b434586ef0c25582e0f18ec10daa064ab03c64f1c0958163378494ac030a8ca8748298b0620a4310864aabdf1ca4264854aabbf03fc0458198aba316fc1e555cd86ea583cae4c59b0e21308e2f785f11845570e20083fd2b67161c1ab55ad8b1e0d5aad1ce7b0d524f1436b5167889a11948b3559fa38a497c11f404180820ddaaccc1dd064d56560ee871b1c420c9a85ac713216956461039512ab17442c22890fcaa6354c4209557b8c5e10ea8cad1952af62d7c1768b82aaf70be41778c58a32b2e4c8ca8c688a9b148c2a655738bde21ca99bd337018d513e050944eaacf23cc00e555986ea54c61bd8041237d54be01a8352aa3f0c343d351318e2644c2a03c2ef040e1c6c2f8951f046606840d39406aa3f1ea491587bb0f8e0b440ce92eaaa274e849d388030f59541e39491cea9ff1c64a7f54fd8a1213ec57e4e418afe39020cfc4fb033d38be0c58e2e974f1aac5d354ef83ae596aa47c29b29dd3f8e3548fe2a89719d4aca542d8ce2541a9afc5f326bd507e39495ac860b1abc18254198d5255ca9fcc67b2a0d3a0e08f8e82a26f0c249fc442b866e10aa79ccf392a7142f638a85429ba7440c7ec83d3226d37060ed90bc8763374c1d88dc11b954ebeac58ba2a7532f242528bc4a5f70fbc97d5303936e26f420f89aea237170c1e150dd971e595454b4381870243741c390f287030e341c0911aa5c743bc1ee8fc8a57f225c9528461088e40da841d0831b914ace6aa8af909fe354a417d25f07f91f66287882f0fb13efe1e78fbea3f314142858dc2a36f019c27581569f5f115c7d751279a7a0bf458a51238b0600ac23592bf0c99408607a83a5083e4082882c7192a5e54ca841c4b12a6133be089811519dd41de38c92e30c21414e1319288a0630f7c7584cfdad0233f280ed6212c3d21ce43992ea9f57195c26a4edf9dbe0e0c7734f5987220e14893487390e659c27aac44b08ba45927a0c46308b611248184f3b95ae2e6a789cb9315360bc45c14f05a566532a77fc465089a3d5277bc1e91dd70c349354e4f80761da26ddc5872b3932861fa86d698e731cc7778ef508a63bfa639cc7308d611547aa4c739e66115c794460d892e133a21ac1d5194105c632d817083931c0437c86d9283e05c63299282819f0bc40b840a78e3253f204bd5671e19021e78d90c50722428a01fc0a70c1a00fc043824304a210d404b834d2cde07249b88dbb019e0e7ca8d859918e6393c74b82211dd304cc0988eea9d2f3eac7704e4f826604c477e4dbb814e183401f80870486094421a8097069a59bc1e680b9019e0e7c2cc8e4f18e636ec2bc903b025a3d626ddcdbb2c563f24774907e9c9f3d6c701c12d207931ce2e282151d2e15d204bc39b012e0ffa21ac0a704a2090c043860d007e07249b881f903ee033c1ab8d7f079a02e41ff809718e6390c6d084350af216048824435886a36ee7718ef71e263c3a21ad62b1b763ec47749072812f166421a8096810f00fc04381c98df21c1ca9d4087817218340539371007e0204043824304a2032406596330391350e206809683930f340fc9083019e14741fa83a11afe350cae081c92c5236847a28dbb025a40326ddd0592bf93686883912322de58147ad4d439a860a5482941c99c9e072400984409a8717ecb248e1b2a3e574201fd693007d24f630f86448e1b18ecb284435881a0ffa067c7010df236ea01fc0a70c1a4dc426a870d2cfe090c1289633099e11cc1bf824d079a02e4383893d069e0d341cb84971b42029405595f3287e033c21a80df1caa588c01f8d429b434cb412182510c1a029c1e680b9019a078c7118e03082a10046d095c10a3a594422094d9019e576401fc03f0af23c147708f0d1dd2009c7794f13804e3ba2782cf05236e1bea782c5791f76008483b8ee98b6a088402893af00f500fe80e8f411e263bf47748f051e760cd402981f3004e00fc39a91f8a03b407437d802100463dda80ec12d2039380e1ac90829b430944121824d01721c1c20a84012b8214742209651002e) (ReplayFast.packedGroup 6 0x4e82bd9c93503765ebc45b97ab26fa26b40ef806d029626ac19c833b067a26bc38c8415133a50ec2f7899107f6173c90757afa6fa26b449a814b1356159c2b88253011226bc4c889030bce175427e9150af570cec19e809f01425eaa49ac9352f4f4df44d65655a9b21aac14f86da926b5e9c49a965512c22504bd98972acab5e9c49a9655128225cab2ac4f113565edc38e97af09fa2644a218903116e5954b2d57af8e3a13c44d586a302860c5cbd389352f6e076cbdd97af0a5e150c41b884310461cfc3e893412f7200fc45b965b12055ede25e84a52f6e26c433789a8af770cec19f8113022a5eb2bdcc33b067a026420d899d01420e9445b808913215ede24c84a52b1e26a2370c0b50dc15ed62e783faaf675e9c49a82c3056e26c44a697b18ce257aabd7d7a7126a065c0f289732f5e5ec44b0571984c65c62bd8d543056e253295ec58325795ebe0cb81e7135a07944b9871d03c622dcbd38935231a0cec19f97af1206596c3e7883f2f6226c438f86db0dfe125c4d484a528615ec63e7883f0e3a12f4a1857af8cae0b0c4d857ad929a4f944d457ab933a1b8449057a9848a085abd3d7a7058226c2bd3d7a7056a2532bd3c27f0ae6006cbd4827b0d5609fc00d800f020e5e9abd4c01b001e041c0ca81b12e315e9e338871f04fe006c36d97a72c820652bd3c1b902925454b8c57a5aa2a47ac072810aaf47051407e8194af4318dc21d579f8b0a179abcec6a9088113a638884e92ea15e6e36486bd0e215e662f383d4af2f04f428582f700f24c32bcac50926195e4e877914d08d64092bc8d02d08aa4512bc7c4fd0a16141c5954e9587be0f4c74a578d8e3e133434c578b8b7616f43885585abf25612bc4c71f0d312f1e5e38bb4af0f147408557858e5250e2bbad775056e0ad4638578389623742bc0c62f08815dfe38386f90d310f0605783c0aefb193c32a8574a2e745cc8b7577b8e565cd2bbcc2b518015dde08f8492a97f1c94a5f5775989e0af46675773a02a116c8075771842e084c2e482e4aedf166c337837cae435c847e640a5815602941e3576986760dac08f9768aedb01648df576b8c420982bb4c493086e15d2bb3c7230a42152abb2c3d122955d86bb0912aaec718bcb63576187a63f22002c2c7000a08221e0c3c1237d5d7e8f591e4aebb17e4b1c44a18142128497a939f2c355d6e0ea84ff0a895d662ea850b20ed5d5e2938404aadf077cab754978cc212ac08a85ef01421024a4b8478aeab1884142825e8f230e443c881f4908b137c3864421807a164c19b80210af207cc02885b5108a1e0c3f1873b08420d8aab6d56d13dd13962e384e507915d4e03485cb042d5d46b458440ae9f137c220574d883e1bb4942533783ba0bf40399336ae970bc498f5667acce4792abbc725061e55da9d5c3f525a13a7e2328e9e8a7314e49d557498c7209f2ba3c50d2b5d209e03c92b689bb0e9435181431d22137441381a110021022166c13d05995d16246837cae87472408342d585aa09f2a88c1eb00be105c37c870f0bfe5444a1b40c18182068406357418632044c3b2573f83720b92407c54308e2203c41c53e989fa0e9426e534983ba02849a48e1089bb15149f484dcae7b13242a943bb877654f2af6c7152bd9528e355875ea5c315f41c894a2a1b34b84967506da1b20884836573b8e5637c2b9cc1e5061e49aab5bc14b2832147c9088195032e0fc4b5b55f184260184af857378cae1a5ab9ac6710d315cce25d8546ae6317c438c94f72c355cbe38c93b32c354dde0e89376ae475c8c7e8572d8e1a4f92b95c96f00395ca616195bcae4f107ca1757258cf61342b4fc0d52d3d5c8e87b83df22b15c8687983df22a93f9e7f386851fd55c7e2df83c8ae3b330c15a8c64aa4f549c0e5571b87fa57442024ce199c22e3ab8cc67105615c5e13282acae2b4f340c850ff806e0d4a81ad03508c2112c87f57138b6a175a12fc595055616ac42891a70f62080c001825eab5b00dcad652bd88a63a9495e94aca7e71b3c3688fa08e1344dc0a492610e120652942c50325094d3628193f3269a222ab88c09f27a15c3e1818f56891f19bc247570d8dca1b8c20f847909b620564128814ae170c8c3008710a61b075498657098c020952b83c5e30c355c1639185190a955c0e28c810aadcb14741de415382a65b92b80c7210c355bfe14e82e4adb3135426783652db15bf68f2870d23b15bee16182bb19955b66b6c8418adf303cc64e56f582aa4d6c21f96f4adef0554b7ac6b505c95bce3e88326ade306d42a84cf599ea359ab77c32d04a95bb612689d4add7162c1a856e98bfe0dbc20c56e782ee040ab63c33d0b0a5b1a8f9c6f90dee47cab72c14f00395b8e1dd851d0bba0feab70c1e324795b7e1b385ff08315b7603a92b6adb7104c20a87072db3070424b564b8d5213da659c413082a1c04659535b82aa4d6a7f1c30d06591ac639185192c963f8a356c6ad0d6215d2b6bc0ab08315b5601a8356a5ab160c96a56d38e0e103424b56d1852a07f2b67c47d09be39dc2b7843aad9b00bc04656cb81be147421e56c98e52152ab63c5bf0ae95b163f1835ead8700a41d687ed068d541630b87108b730a6ca8240578a6614bc02b85b907655b0639194369d570a4475556bf8e46152a416c3ab105a5ac2b5ec7270c355aee3378690ad73))))) (q (q (q (ReplayFast.packedGroup 6 0x6c00a800f2cde559c839833d2fd6262c6d085d520b35d9489c4da1afd60cec82c90732e563682afec71900e622620fac78703e9368619c833b2bfa3682b95d66f03ae5cac15b84a0ae5702e44c5801900360054007956712365cac12a57eb849e0adc28d50a792f6260a839d801067e0ce487c833d21ce59bc00d8015003215c400798050942146c48d824f049a559c10b898b116241cc10397eb12b6135c18087a7214e262410e8e16b00b59bc15b82c3128e2634338903eb00719c4a6b5801acde24c4c00824f30056006b37893130020af42505801acde24c4479980111620934c01c2bd0a356006b37891b131602e412a81d72e575cbc2a98988accb17c42f7953b923a5f1c4c753478be217bc4d397c712554cd637f86f50d2940fe38f953a8b2f165cb32497b86720cfc952910912f340fc22a915e92ef54040cc49758d2625ce37f86d892e323f405188e292df0c6c05195dc92db093c28d4959849a146a4a2c5f12005246600c8571042e4eea467c4fd277d146e4b689790a5a146c25089190636006c00a80190672003c19e897d12e225bc051972b12b225dcbfe88cf03aa25ec99a83ff12ea01b44a2934712e55ff681080190672149cbe4c0892e354cd64bb9335106e5f224bbc015001e006c00c851b12fa25bcb95902112ee25b44bc833909f213fcb8d8089119d5f264b68979094a045400a800f0036006428d897d12de5cac4ac902112ee150cb868972a66b0054007801b0032146c4be896f2e562564250891912e2028c4b689790a5a0c6c08a873e92b340844bb851b026e04fc0a188cf12b2149c1849442a0431474beb497d86760cf4b18496f92da25e429684a112320c6c19f8971014625bc4bb8e7b2fae22bc46784f9026e07544be8541106e1cfc4a2811512e925f645781b912e625b44bc833b067e126424d897c92df25b44b889790942246427e83a51d264efc3fe87fb12b2209441b896f119e4eec102951292df20d4371975a92db146c00d800f06760cf419f93710e465fd44b78977266a25b4a1b84c312e658c49be810312ea25c481088cea66b5fd44bb851b26e225bc19d833d06fe58c44b88973074a4cd228dc4a104aa006c00a80190672003c19e851b2e56178c1ff8015001e006c00c851b2e565f24293808caf930054007801b0032146cb9592bf8bc65fe228dc51b2ff922be19e833f2c95146e28d88af12f123be24c92be915f22bc0ef84a112320cf419f88ef00ee4e249b28759040e1fec4ac8e932f91146e1e697b90a3625c2bffc1df01855ff6bdc8970a7b71c9c349507d83be4f6c2a24ff3a0fa11547f957fb8be241dabfcc339067a0fea4a2c33b067e4f940898944afef566c90c57b986760cf4bdc497b8b9e178c4bd85ef20ed4cd64b78339067a4cd44b657f58a325f5abf9c2ff2491128612184a0afe30ce419e80890a4e100abf7c1df20ed5fb62f39218afd70cf419f895b26b6261abf4c1d11346259c4d6853301420c5c09e97e9268f4d1c9f757e986760cfc08981152fcf254c9f289b4afcb264cba097e3a7ca2522bf0c5cf0c2122e645593e5117153dea7b853eafbf5f7c4e1871913895f7e38987151381128612084a0afbb24b449997db81425d02becc8cb27ca2362bebc33d067e533abeac5ef2d513bd646b8ef511a15f4e337958eaf9b20f48cf9432af6b088ca1944a1848a1282992d3e700320ce4007833d011a0ff24bec49112e9146e4b788af0032003c19e937d0d62233c047897700ea59a2250d7b512de12844b69325068625ca250c4a12f6a25bcbe3897112f617bc457897d03ae146c43897cd0c21146e05087611006030c9978075074a233c4bb84f18a3613c24bec71312fa5f3e264966ea64b25bc4bd85670ae20ce447785e70baa43d2250d7b512de22bcbe3897112f60ce44bc871909424c94be6c5d511dd128645781df0bde25b4250897d226312e489844a1915e25b425089750e3217bc19c866f2b1e12640258eb5274a0f4c79357b5915e5ed419c833b073a012c4b657b592f65ed438c97cf12f15f2e2649766af6b22bc4bd97c712e217bc0508339067a5f2c4bc81d70a4203143b088712f6a1842be5d7cb12ee0284be657cf8a425f3abe8c66f098a563abe7c339067e3c9c7a18f47089a25cabe6c1df018a467c41e92cf09f625cabe5c33d067e506435488cf09de13e428e851912de25e403a85b6af8f180cbe357c9a6b625dabe3c33b067a02d420d57c5837206c40ca57c388ae403abe0d16108aa4102bdfc33b067a17e420d57b3a2b6440c229916caf5f081c9b24ef586723bd444f57a7926a006c19c800f289231fc44f97a711a2040c77ac04b1dea3d4479684551df13d46228844d1ddd3bd619c833f1dea3d442338f28af4f1cb43ca854b119e132416188e089e3052c278493591ae0926bd38249126a052c4d597af116e0ce419e83fd2f655ef619d833d0bd217bc20d899caf67240c4c884fd00ee3f2abd7c903049224d40a589ab02922584bd7824d12e55ebe19c833d2622248412583fd2f33159c2b88339067a5e644c84249926a052c4d5814912c206ec9be89ad049225ccbd788b70112264448184fd05de430abd7c71d00da5eac48182ef263109269be89ad00da24d40a4896106760cf4bd788b72f6609244818921040e4d944ce97b98bf2104a9b2d43326ca) (ReplayFast.packedGroup 6 0x13744d589bb124a22ec28381df274a385c83b806d24192306bef8491118213744d589bb137a22ec283853f03c24e9441e9077233e4afa4b5d29f0a3524464e089bd119e24a2470c97d08da2444470896b131b17bc2f9892892d75f7c24884dd135626ec4de85072a6620f443693c91211189e19d833f0cc2198c31349118a665f7c18b81a109220cec19f8991132e2664b328995033e13ec35189930ab654ca470c97d08da14ccbef831703420cec19f84a111c226444cb89992cca26540cf81e109f61a8c4c988950ab74f9441b855b12912386250897d08da5f7c24888c109ba26ec4de81e12006242226ec8e109fa1372470c31703425374b2f89ac91831bb42f789c1137a07840a193e888db5f7c18b81a1092226744d189a5134214b40cf84fb0d4650f429f8663107e21342f8891f07530ae425041a183420ea44b541a1867e0cf49ad89bf092226344e1846d133623844e289b10a0e54cc41b87fb268e230449589a7074a4cbc0d09003122124aebe38918875312444c689c308da266c47089c51362141ca998837104623041d4833d283226fc74897f891c3230419f88e11cf626fa470c98d138611b44cd833b075239f44d389b10a0e1244129851b255620dc3fd8e93300923061d4846d133626344e1833b067a230429489bf11c239f4a1d89a691c3238446089bf027e24ac4c689c3136211b44cd85072fbe03d444c48c191c226344e1846d133612442b985670ae215b419e833f26b625ac5e697df11812f364b5892b131a270c47081d5075226c4236899b0a0e1244b1f825324f124ae470846d133615cc2b385710ada01e45e648c1af2e2f321d4c8c1075226344e1846d133626c4283849103be150441e919f00ee4e2449597c72866269a95fc3d9286511b64c689c313620ce419e92bf138a5f7c81089bf09f6604441e886d08da24aca1388c11c2e603ca28542788da24acc08883d10da20dc9159021137e4afc4e29347131a5f7c4e1849112fa269c30893a10b9e0ea410f8221284e5fc4470446da57e2714c0888430fa212841d4846d1d0e2382236c5272f910ea62b985670ae215b45e643a783c213ecb389433014238449d294f9018a164c1d383a90af200841c5803d0b561e44428812d085611b2c08c98d138626c481089bf09f64afcbef84910a7d5fe64be89a6af9326344e19021257e2714248801906725fe4b0d88c112fa5f22bfcd7f9107a21b42e792bf138a4d1c4c697df0c214afe81092beb01f173cc0752bfa57e26fc29388e1131a270c0ea89b109f612442a0813f131a270c0ea89b109f620e491180f50bc60ce419e8169301f01b41ff580d8a424c96a249324b0170cfc811580780ea3eb24c6c9b100320ce4007833d067e601cc05899b26fa23844c688c1011e01d490c8fc71f5a1b3c4dcc4531fa12636bfa89bf0e46602c4cd89b106720cec19e833f2c6250dc4d383a521c644a41a1841f131a130c4dc580b8a42601e19c833d300e60261fe8019001e4df49b8808cb00f26c400c800f13361c8cbfa937d265226fc470808f1182140403a8fcab00b092c4955801928e012c45557e7ae72146a71dc7151c755f4e18b831b122d5cbe050809f11aa5f1c464559992b6012c456558f83be5cbaa9dc9470b4a2552947c1df251d537619d833f0cc2198cbf354c18142027ca9d543d86760cfc4a593e5133d22e619d833f11714a06a60847aa14f0cec19f891527ca248a7b6c33b067e198433197d8936712446d0462793664f944a84491893212443134983aa9e49aa225c44b21f5189e31384992502260c4da90a7287a3db2853c98311b2189c00d8339001e0cfc4d4810301ea45f48078989888a402a313d0a71306189a248c33b067e12440d8958f0dee0ce48e783991311443688688dc9313566424c97d31311189e94089b50a42189a7b6c9b9096e26a2313cf6d09325374acd40d58c4e0352940c53d250212c44d457eb8bd2104abdbc0992f555cfe2f785f12a77268cbe389269edb260c7b654ed8142027ca9d4983a9da127c2548982a9db1264b37507b907e5d6a4c4c989097a26327b6d4ed20f63db4b9f507b893241eca765765849622f2b9fd73f097a26b2b9fc4992fa626c2accc4992fa612ec25f89c2a9db26a424c84b52cde26129f1c8dd0a4e265a940c49f094a26b289cd7c71241439e9f19598a17701d470b50a7a14e1264be9833b067e1244ac781b10dee42ec8e789c2a17712c4bdb50a7897a429c25b89aca14f126483dd58f0dee0cec19f9073a502124282cc5f113493db619d8499067e12440e0833d2b1e1c1c20d81b90dfe13dc37b97d30036003c25b84b1137e269c4e194dd0a4250dc08188e11336230407a8075074a3db23d9c073256d06fe0df871084c319c415740d581aa0b1c13087b324a1406600387f707653f0600783cd003202427a2c1df29da15026e9cdd31e8a439c1eb8fb09e8b0f3c1ee8fc09b430ce419d8f2b20e660046d0966f1e8a006400d8015001e559c2b8833d214e44e4b95901904320f4483d821f21753d1682c8f44ae57098c15782ad0dfe5cfa82cd14903ea416a6d0cf452cde36844a35019867a41626d0d0733002368489c966f06765cac152812d057640ec80c85930f215cae34b96591319429e15182a1214d44e600c8571001e0cf41e6967304a20244bb04da18032)) (q (ReplayFast.packedGroup 6 0x1d04b1893bf13491d0628d96dd117d1bce210937d06720cf4acd92190daa1e9a313c60d09f20924210937d075226bc4c888d72f722674748882b0efa189c9df89208c4f1284ac389028c1b13e4124842126fa0ea40d0833b067a1c4c30686f30c4e17a42f7841313391bce0d0833b067e1d02313c9910d4614bc18b80190672003c19d833d109a212cad087c510d226749a097c72c622484047920d28a118360d0871309f20924210937d07521a8c297831706760cf419f860d11a63db4313884d2b421f1446a888b2db62362313c33b067a17a42f7841311a91836303824908424df41d481a10ace15c419c833d0c1a1284acd97ed0c4d1a867d689b91f8d189e38984f90842050c351852f062e0cec19e833f2cca247431387c51116264c9f296db1292263c0e78e848c4f1c4c19d833f2cca213433086632fc6264a2d0c2f10d460ce419f85a08c1b0bc427c931f0f9e1dec07a929c8b431dec3e2929d250a03b422b90048753092400c8339001e0cf49be8421132a0ea404a921887530ea412484210ab7159c2b885e688430ce419e852130110ea64d582490342242419c833d26fa236c09e82f7301a2654acd850d00f248649f98fd10c8224dc1d4830d0daa146ca2487170f6622ea1d4c339067e3e5c2298f9c865f14841fd42498342092419789ab1376242438a849106720cf41d489950bc65ee44d0842111760ffcbf883fb00da236c27c813d05ee4c32210c491286220dc421922b0fa2596c2508c9712490ea638a84910a0e0ea445d81df09ba151c492884309421f44b2d43a984a6146c17792e8865f0ea4124832f084225b226ec1df2ade01dc9f5442189ba124495588371046156c74897b90841156e0d0833b067e26440cf899327ca0ae44a444dd89f613f44c84421834226740cf855a87530cbc12489970752068438b89ad0a0215cc2b385710ada5ee44d18e9109ba20ac2f987d1124e242cb2d97648753265c4d685010942249cbdc93bf13450cbe12481a1065e178c1e68143058a0ce419e83fb07fe13e49f1852700da0ea438b910d256d0ea619e83390bc60fec29383ff0032003c28d825301190cbe2f181a109220ce419e832f0752235c71d84ff1072488c1ff806d25fe240a1d4c5e306720cf41d4432f8bc60ce419e832f0753149c1fd432f89f606840cf87152f721a8c297831706760cfc1978f6d11aa23649f288cb0572128446485f3109620dc0ed8894865f1244197929f09410cbe24881a1033e5ee44d9896b03aa068438a81430d4614bc18b83a904a60cba1d4c491034238ec42181d5028614bc1d4891f2fb6429a1d4c1a10e2a0c5c248833b067e027caee810d075250f42f991870cbe18321d4c4911c76210c0ea81430a5e5d02197c8b5114622e405185f3269d09260d0833b067a0cfcbef8421049226bc4e089bd033e26dc9f28955065e0ae425089290be65b6c4d2432f86760cfc0cf89b727ca255433186a30a5a13ec18b8491067a461c42588df106e22540ef96db2ffa22fa124c421079a5f7c18b81a109220cbc12489ab113a26ec313852d07522684be3897d124a22ec2f881df2c36563cb9888372d52167c2d0884b0d3e1a848f743a98a5a189c18b85ef075248ac425869f0d4217bc44e83cd0de61244b2b88430fa220f443681e1065e0c9cb54861305de167c2d091ee8de7128449280a3263624221d4c5ef092220dc4348f1f2c36236c45d97e12fe10926bef831703420cec19f852f0d460924a6e89ad2e7e212c42686f310d21f143d583a91182254c9f289b5083e213a460c2bb0341213e94283cd27c6268c19c833d07f6173ca14446d883e558a1d4c5730ace15c42b697c712fa249c45e9245040e242a124d7df03420ea4236897d049217bc2f8899d123e067c250855b857250f2124d7df03420cec19f855b04921d0633086632f590926351852f062e12444259187106e235cb2b852704920c3c28d455bafbe1a8c29783170342124419d833f033e13ec29f88371096198c2ad85a50d0254ec9f289848d030ce419d839c8ab71244a7b446d8d4614bc18b81a1116e067c45c866308da212c41b930888db17bc2f888b52f8e228a1d4c1430d4614bc18b81a10922077cb0d8837075219846f6846c87531244b0d88370a5e068419d833f075226a49f2894d0cc611b642585ef0be244e44ce43a98922586c41b852f09f60ea42368663109617bc2f8899f2f8e248a236c4912c3620dc2ad884b0d0253e21d4c4912c36210c41b81df06760cfc1d4855b1096197c24b810d0eca027c050846c8ab717bc2f8846da87a5f1c85343a98922586c41b8663109617bc2f883a906760cf419f96db123d1086bef831703420cec19f88e1084226444cb89992cca2654459819f0a5a13ec35192cf0ab6264a210c1a106760cf419f88c108da10844d789c1137a067cb6d89b68843230423697c72fbe0c5c0d084210a5e1a8c3a094dd135a249cb9f88bd0de6213c280809f233e21b4412861126820f640eb80c28e831a8c29797c72fbe0c5c0d0849106760cf427e853f107e1d04bf5884c8e83198433190a70e8222e2210c3170342124419c833b067a0cfc4d589bb124a189c45d85070a5a14fc04f97310be2077c70b8837107a41dc915884b233e0f641ef82330d3e031486d842121c92306bef84910672230425089110bde) (q (ReplayFast.packedGroup 6 0x189e00c8571117624243be8075042e3e8417e84a08c1b156c129812909f2140428697a72fae259418488da82db094c0b684f92fae18320b6c25302520684248833d067e189c9ad89670e2a14fc41c92231cf622bc466813703aa05b41e993ee82db0cfc19e935b025239ec46681d5115e04dc35481a10e2a124429f88390ff2488c19f833d26b623341e680150672003c47694212b3601e47c383e5043e05b2427d10f07a63f92313c1a10ab65ee431382531182213c1d2949b2879213e248833b067e25449f284cf1b41189e4dd83a51345156e09481a1067a0cfc2ad896926b6189c42793028c4f156c19f833d025225a49ad89bd0676189c4db96db2a8e2692427c33b067e4f9415d89548c4f0684129855b025225a419f833d26b626f42808627109e270444e81490ae6159c441865d2a862554b9c82b90a352276330833f067a4d6c4de84910c8224ec35583092b4e25542368813106e4aac44a851b039a49aa441c33f2289213e9be86278ab60cfc19e812912d24d6c4de8883134a0e9442789c104a612446d0862711be006c19c800f0986040cada898a9107156c19f833d025225a49ad897d11be0f3400c800f067e023c45f807511064c0c7e3488386760cf419f96da909f156c19f833d025225a49ad89bd11be04fc1298501079a068424880190672003c29e87151e3e14a441b87fb109e24a474989a512fa023c45f882b00ea3ecc22a8898909f0cfc19e935b137a5f1ca1d89a48ab7156c1e685670ae20ce419e97ec904f0ce419f86a08ab70f3400c800f0122156c41386cf02520f3400c857106760cf4b18959b2832213c19e896512be23b42ea95d6904f0f3400c800f012a04a4129855b1f820cec19e9631003215c4a0c818b104e213e92793ba904f25944af833d067e0e94899901f08ae44a22adc3cd0ace15c42f3855a8efb5f5c2b39263035e49ac28d81a10ae6197482982b912a1156e2ad86ab2fae094c1e681a10ae6159c19c833d07aa209c36f93b10ebe197428d877d113a220c427489d857257ac4a848838ab61aac1e68339067a0f54413875f0a36094c280841f110617548a84883834256ec15c88ea904f0c24acd455bafae094c09489650a02156c413884f86720cf419f913521f60f448b1482784a604a4beb89650a02107c4b188270baa23b2413c33d104e44ea2adc3cd0ab520ae19c833d067e44d487d83d31fa9209e19d833d067e0e94b6d895e8efb0c1c19f833d26b61404286860d11b61c8c0f381492caa06523a0c33b067e258c9f289428de71bfc36d460d8a0e14044dd42538342094c4d7871302522584248860d02b20c249dd89350a4a26b43798921094208dc0f089032f7a400a379c30902b224d429289ad092213e429f88370ff60cfc19e935b13563a4c495899c8c1b068412989af0e260cfc19e812912c24d6c1e688d70c1a1bcc294959b2f31183619f833d26b626ac181851b0c1a240a379c72304a604a44b086ab079a159c2b886f30bce1b72379c72304a604a44b086ab079a159c2b886f30bce1b62379c3cd06720cf436797f684a7240c0d082530e2e0cfc19e812912c24d6c4d580190ae2183446b97a92775183609f850505fa209a129c12912c20cfc19e935b13560f3428d8253116e183437988d700ea5ee4b34899c8de7128448c460d8032003c04845a1931a416448f456d85e20c9a094c60d0b4204a4beb84f9115e04dc81097f5092215cc2b385710ada094412697df0a360bc495b927b132e01e4485460d8b4204a4beb84f9067e39ec81097f504a2234c46e88df12fa23542f78491220a175446345a182525f5c27c88af026e0cfc73d97f5062e068424885a111ba227c38a81df0a86210cb97852d06760cfc75d97412fb116860949021115e04dcbfa8317034212442d0860d132e22cc38a81d51e3e53b4421852d06760cfc75d97e48c1b04a4beb84f9115e06ecbfa82c50342183438a97df2f7e1bca306c741025222bc0d7860d1dd6146a3a0c01b067e04a473d800f02061684beb84f9115e06ec09b90212fea0b140d084910ae6159c19d833d0cba25eca3084cf08364f94379852d0e2a075478f88391086488cba397dd11511bce45e80752fd1183617881292fae13e445781372fea124430688bd2f2e2282306c5730ace15c42b688830f66242a2d0c1292fae13e445781bb026e5fd418b81a1092226b445b97ab0e2a5eec8cb43a983420aec4a6424986720cec19f85a51ebe3cbc2268f528253092409487950a36092e16181a0825309249be84210752050c35181a109f21834094899911a65ee44c7824b123a23e417b820727ae0b42125d37d0842234c250824b0e2e0bc445987b311f104a630683a9067a0cfc09497c709420c942d089a5109e0e94313d303225116860d0812909421c5cbe3862709f20924210937d0752006419c800f067a092c04792190daa1b3c2d088d5113e231c050937e8b430684250871703a60bc42d087cf064d04a630684f904924df41d4812912522324bdc891f1d2220ac3be86f30a36561c47141298c1a13e4124937d075204a446f97b9277e2352094c6270c1a13e412483a9028614bc18b81a10de6146c0e982f10e825ee4427889d133e3a44051882b0eca1df4094816a913b1c5c44596f31055213e19d833f27ca255a3a0c51b05e21c5c0a1833b067a) (ReplayFast.packedGroup 6 0x2360d0808f003215c419d833d067e023425082b7018e04acc0093e5048a04a413081b90382095c10c823f0e0213dcacc84a103b212446d0824b117e1c6c45082ef117650148ff424b8942076418a97c70036005400c800f009626044c583a70a66028438d81ad0f9e596cab340c78942076418a97c706760cfc21080c7117211dc3a0943d27ca092a23bc4a12f8e258c4a7899f048a26dc38d8e212cb656ea063c42109425f1c06388ad12be09141ae934912d1031e21084a103b20c54be380c7129622ac125c0a104960312063d7c7011e15cc00d8245025209840dc81b104f6031c19d88b506ba3cd2063c1150a6212840ec83152f8e124423b8813018e1d748cf876f0f9a04d407684d90e7e050c278832725d61b948e989a489e30bbc457890889b3023c19c833f2f6e195c63940c789420764be38491018a031c050806d134a136409a876f0f9620ecba592eb286a5cbc17594c10a4a065a26cc06d01425f1c07684d92e5e03d44ce44d98622064223bc4a103b25f1c248876d0eb21f1c09a80c5018e03b4050806d134a5d2c97587df2e5d108625081d9062a5f1c2488da106760cfc4ad8947116226049f28533014226141d381152785106e38086da87530e4483c43a7828604f44c388d109e21332046c08f011a19c40d085730036098413d829d0d261cac393825486170b24975408d803206842b8821b0ae6006c19c833b04fa0e9c28d83a9011a22b445888a31142081c20d830b0556411c1c2904886170ce419d9067070a4192046c1a1074e146c1d482b5011e006c2b9827d001e00641858913123658ac02588c9011a11dc471430b83ae06841d3851b07520ad4089808f003615cc13e80190ae2086c007830b0096256c498962b11a20234479820700e63e141558f7a8617023c39580190ae2086cbe9841b08420c2c497820711d1108600c800f011a108446688ed08ef01cc76a82ab1db1108604f8207118e04f42108de12785108604f82ab1bd24f0a20dcf0705563c021d4c0190ae2086c0078943300222ac48a973911960234475820700e63b5a1d3c1a12fa60adc4a19801115624540b687d30497076404784910eb2467c41e943512a65f444a78531022a1cfc0a1813d12a213c446541a1867a0cfc9ad824b056e0af40d0841b12a224b41d488ab074e245421089530e3a11dcc00894729e646843e94477867e0cf49ad89510a5e076418a808f09222534646883b106e205c915966f098e253c08a841f0e7e11e409b86ef046608145d34421811e5f3c12582b70836023cbe8894f0752108419f833d26b6254419c833b128e253420f8f371e520e0c7a943a7af8e252c1d3824512a90e9e455889b011e19fc248871b0bde11dc4a99431274a20ec41b883d074a20443fd919f10da0e9c4a64477915617bc38d852f03b20c5404797d1129e04542109349018a0d743ac89470ff61cfc12984090cbe13644254421811e1244c0084c91b410ea612582b708360cfc19e935b12a20b140d08243122a0ea41288954875325f44a581d9011e124421089532fa2507c4a78947022a0d7497a87ff102e0ea423b44218e3617cc9659539106e210c91587fb0fa24b749d0935f274e4bac2cb821f0f16494220dc08f2f62159c00781fc84a71ca426486988343092c15e82b7011e0684be382530142252cbd8893284a7092c15b82bd0342094c12188aa8753107c4a64253811e5ec412582b7057a068412188a883430cf4047833b02da19c40d095eb122622a405196311265068604c808f003215c419d833d013e0284489891f2e32098c0dc841b0e024cf20b6c33b067a245404f80a3115658c44a541298ce20aca047c1a104a6023c09488cd03420b0cbf3408f834205b438a808f025212441d4896112ba3c7c810883b12ca205c15d97270e810ea60d082538586092e28d83030e4a128435580190ae20cb40d7821705cd05b60b681290342259c125851b0e4a0c0c15d82c1065a254c49c81af2a8509260f4832c82db0cec19f816d0e46094c12484c320e5094e19d833f02da4f9404781a126e2094a124c33b067e05b49f2808f03420924290825385762522124c08f049210844bf4249801e094c04781290036159c19c8249264a25744c888b30ab6012c081860d1ea203d477c424982da003c129833b067e4f94bfa81a10036159c1d482490ab6040c30680f50c4e26f445f850300963be2313c339067616947af844d2021092609481a112d2092445642538842094a124c04b0491183600d800f02063bd22adc6ab0e460c24292913703ce052436d93cb0329094e9be825282db10849be816d04a7023c46989910036003c08180f5301505b604789912302023c094833d067e25749ad8994811f023c12985730ace0ce419e833f21c644a40b684552266407c152865c82db0ce419e833f21c6114c894408f82da5fd4094855b02da5ee43068253011e14944158627104e1b3c1d288db0efa2422415c525079a566a413c55b2f72149446a82530c4e1b3c47e877d80f2209a313c339067a4862306c965074a257a047c55b2892183412983cd0036006419c800f067a31fc047882b21d2189c18386d10212213c22997c28c4f183400c83cd001e156ca24825318fe023c415849106720cf46e986ab0e5a5ee436d97a70c4e0e9420f88b5133e01d42618e4b1301)))) (q (q (ReplayFast.packedGroup 6 0x1134227901498c35a5c8214bf58d560c0c36d4bcd80ca072a585c6710d2527161e383c50b8e13ca4e1c66f098e1a62499cc6f0606317203ec07d1265242e03e890a92b301f44ac449180fa12424e0c07d2b0926fe03e978a89d301f427449bd80fa5d424ddc07d2f3526e603e9526936f01f4ba149b580fa57c24d9c07d2e9126c603e970a935f01f4a8c49ad80fa38f24d5c07d2bf126a603e968a8c5b01f431649a780fa57324d2c07d2d1d268e03e91cc934301f4724469b80fa1a6a31cc07d0c71267e03e941491af01f446b40e380fa038a4cec07d18c1266e03e91d6919701f4465499980fa4722388c07d0e21072e03e81ca888701f4b458442932f23cc34a4853a38a2da2324c57b10a619224cac729098a5aea4c9c631293d26462588ca2931f1294699498d8c420aac75f91c71d5501f603e8df89317158c9264987806e46c24c2c56b0cb926063c3833092ff09e400681fc886346e4403843092fb47843ea87b10c423afc2c191e10fb60aeca49497b856a33324bcd51d079520a61458828820f002c00b810692e320f48cf97fe92db0adc66f496b872e16724b4d7291a8a0b046324967894a12c46ca496589ae11446cb496392c614245854963963213ec58a49618ade15942f3495f8c7a15d24aec0092971256e2578f1e8a6b0c7c29a87230d56242a348c6692ac5149629295e905621bd434849598c3254124abc5db0bc215d229bc537007e195c38f86a90dae1c444aac5dd0bca23ca4a9c2a32dfd196632c86510ae9254625884bd1871253e2528db482ab055435a94db05ca5d4c8fe935a929b081c04f87ad0f9e08cc373965a929708cc376938092930dec72149478d5251f23a8c75128d1250e81c917d201d24ee0398d1090c71c6430947af813e24823aac1df013e1c6429685f1100a1fec9ce87af0ec620dc4349245046a0314061854528a2184c01083e10b6a15e42eb885b10c646cc8d38755224252f4a34813d2e8124e628590ba926f5c4c8d694848b5f044c08a85ae8e5f1cbc9994935a75212c424f8bce9267010c726493182aa1ad4a20843f05c924be039931888ef052423b492d8bde1754439492b83ca1c94187814b1cf6147c9e3492981660072493c2fd25d12496369862f124754247ab492183be4b4a48fd73904a924761f5921b0ac645e21b0d4a106c1246e022801c92331aa436c491783aa5d6248ac1d70096244e90390b4922300d4a2c45afa4ce165a2d6c5af0aaa16b2485c5992b9116862d0801a801f003cbbe46ad801e1ab20a9c00f02a524260079714920f003c9164903801e4f3247ec00f2c3d23e6007962491e7003cb2848ef801e5a02476c00f26c123ae007969282e3003c0b841c9801e0722474c00f2d05238e007966c91c3003cb0648df801e588a46ec00f1c35236e007943e91b3003ca1548d7801e480246ac00f24b1234e00792b491a3003c94148cd801e49c2465c00f247d066e007819a9193003c90f48c7801e466a460c00f23390076007801c8aeb003c2ba48bf8b4a511a1aac35501dd22f62519690917713fc5fa48b989e65c6a0dfc1bd037d22de267839e916b19fcb3b48838962220a00cc1d500310e9e22d83a69167076cb9948b187a65b0a457c59b2e890b5607282d4915b1aa4ac148ab8b063a7a454c72b1fc5228e08e9716914319acb03489f860e414a44ec05d2d190f062fd83c09137003c957489783aa4a4a441c1cf258d1bee1c586fa909f14348fc482b88c63d52413c5e32cd5205605996448fff050c98e47df879a06640cb918b07aa4b3436f47cb815646fa3d2c0770baa483a047c719011d1df69be84ce8edb1c8c9c9475f83aa490a0f3c1e70a461d0639485508dcb0abc15686f70d2306c4196468f8e3217bc96d94328d035a2418946278e425c1a306c1c1047d17ce0ee95728b432054445457384a2179a0f0c5ef03c221ca2b8c6a90db5159e28592e88ab717f411f45258dfe1bdc18093f105c90d761ae87fb1026102c37791d28a37003c9968085279913c6301912489b30c3c3af44a1801e1c9c95344918d1a1a3c388447786120652236c7070df21a42222c66d0b391086952889711de25e21c0c3811e550e9e22f844921f50cfe22d8459088a440219dcf9b218605847ff433986723c5c1c590aa86730e141c18f2086174cb40c841a18b060d220b6c41f2045023e0ef9390811b4c2c2a0401b8cd211b200cc5092b5d00563d28842801f023419f800f011e507c19c833b04a2390c4c5400f811a023c126851b056e0cfc4be941f0e5214d40d0801b002a0064007860702da256c4a382432b62246cb47869d280e559a0b6c08d0486181c046808f049a146c15b833f12fa5f443948535092256c418586eb0d3a5a3c4a7894b02da0454ad491d286170234126851b12fa06841d3808d067e25f40d0808f049a146c0ec82b72fa2108429981d9062a23b44718971120e045497a88050f5e1f443b2830b274110864be86070b421c6c21080a3280e1d0497a88050ff61ebc3e8886927424bac10f8610884325f430385a1122e0bbc43985d526e224721d3c95f123e501c47e433f892202340d0833f0842076c126851b056e250c1d388ea867f1a042488da106760cfc9f284cc884302344a982b712b10e9e1779202867b41bc2668696849719c4063408d8d020232063c71f2931) (q (ReplayFast.packedGroup 6 0x56f45ce539d8bbe1c8446988c90a714e4e5ee82c317314e467a3812d204d10be27f842ea6ff4d248c650a1a1421c429b0cea126954d3e39086dca69723cc4cb86b70e214d2603f808500394d1e0918906a6834ebc25884b517514cf613195b8a6671aa438853278e424c9631385e3263b1c0436e48f991f23c7298cc0fd01fe0072988c1e301120332986d44301124cb2981d0c71f360f7c85152ffad222d6297ac34d073922d645a967b284923e647c866d018d19662fa85f70cb25542250d4d30caa1282979c1791d2143a648590e8a5b71bd49794ffd9a020bdc57c4f179e2e04b47fe52d3a9fa4aca069c45101a54b360dc806b118d26e648189b88a37146c0ca52cb85ee2b02963c2ef05fa2b9a955c07f010a4aaa961c43f08414afe62d8c5518ba50ec62b52b585de0bf455f52af8bbe176430c88f31dea1adc4ac52ab8642231c00e81cb01ca0ac2953c01729954a96044929fa65a439291ec375245e19bc4df8658a2c74cb4914923d22c526664cc81029b47258c6d18d990a062c6a4b1d78f12c523a6474967ea4ab4954a00801106f94a4e7bd84cea50b0dac2675283899e0e8293cc6770b3941ce33b9072887310e408550d78642186430b85d921ad49c600786d8a4cf1bf4387861aa4b31bdc9a544e79332565a1e5c3cb09ce1012928c06702a60f2a927c4a324f548fe02f83ef09ce0f128c4d3f909a117262e48214a0d341a4111821f1f1141a67cd822120d13b2e8c48ecaa45f3c0483789a6a3130f648c44f8d8446087c7c6522d923214a290fc295056148368f28c50a40f17642ef88c921a5480e3378126a40335cc6108d751a5a4c446854cdba94a0adc1618cda97b32f64a4651f983ae277a8f7d1ef050a0a447fb51efa05a477e141909aa3af405415851d3806a56ca8e6c06523bd472625e8c9c99ef0ad467b51c785760b046264e499c920b04bbc448989121c42741c5cd0ae939ae73597691d051ace316865c85d30ba435786b2a0873bc482151ad8b821b4447986cb0d29469633d88dea33b471c449518b8dfe462a16cc2d91369466e34290f6920f01fc483518b8b9a40528c3c6b5274546062ce8574a2ef1cac4e15173935602528b7c5e50bba40527f1c0111fc5458e03e837ca2b326a4934513b8622178c049513984260854005856303f944d6baf91d8a267120c26751299fb61a147ef510d80e62b4287dc72b161543a603e837aa1cb078c0c946cd8d821b323f4c7e91441436e2ec872121af177c35f90d3a02a1c427dec6ff05ae0ac27d4c9671b313b7e7d48edf07223ef2867cf7b039542ee85d839c9eb73d6c883839122dd42ee1d084c72c7142ce38f89a49f533ea47da838b1db942be6a98d3d09fa3552854c46718c1429e630846b24fd25ee4bd8c6ea14b16f43578574a14314e433b8574a13f284c15b8a0ea0f358cc26a507386d61672639cc731b19419e0178ec6a0cb0c6405095eca0b3003caa846b38d6615d2829c323121648d277ed1590d0a4552701ce031dfa04c47ad5049a2ee45ca822c6ad2b8d404e822901307223bf2823c45508d63f5a81bc9a92043038c9344f799ed63de42298f708d9b1b343884bd997b24c9a0c3c1870a9207ba80dd4112a2d401e6ab82b719d53bee53c84bd14e93bc6230846308ba443a777c90b06f10e1677790111df60e1480d4eef9dde0e441c18ef09ddf3bbc1c59006a02b19e433a8574a017054c27a5005843215bc13e45c78b8e1c426e0cdc111653fd62e085749fc7005c09342d985b2072a4c7c98f1a693d4e35f86cb0e213bb677681331ea52b4e0218ad29f832c0417b8d069f473e8c86b8687219d3e8e342868921a5300615b8c009e231a148574f0b9ce637ac1c88e6c9e132e2c4d9464b8c9603ea1d4cf091e220ea47854f1187060e147884fa18d4a15d277ac8f30d25274e03c807713a50ce619c8ef5213d3e767ed95e31f613e1e07e88da9f0b1a142bd97549ef70e7424283a09edb19f44dd4f5fa4c609ec1564f55a396486278ecf2b0dfe031a76aced51f45380e0998e029ddb3bb40988f1c9ea704b48004f0f9e1e04b47fa4f5188fa3cdeb25852892cb42848548ffd12ca4292797c0331c453cae32b8f218e3e1b6278cc1bb1e0f06cc0ca4f018dfe1bd43494ef9830a05ec0e54ef5a1660e4478c48cb91e6232a775c6c30c593b6631685749daf00ec2ca94a89dab1a147d34c1198220b0c6154ebf93560242755d72b15c93a7ea6b86970b0a23ca749c0dd00393a4606580c903953a1674280f501ee272a742ca1b01e6276273ec1bb038203aa726c8c90dad392e35684ec9c93576c0774e3d837a06d40c94ce59a9e0adc6724c4998d60adc6244e3b90421302710c70b0dfa1a523b3c63904f113b62e383ca837f13b40df40d5a27a425483f90c101aa44aa218c6ad09e9034e0698161004e10c43b380fa82a305440a6c14d00392b4e2468ad29c37019c1e449a19342579a6fcc3032ea6536a6f4c2ef2d21378646d80cc901b536c38647b788ae3d32292c26306021492217c6a303aa12f485e8837104604fc26d883924461ee416793c1085e20343db82bb2d3d374e39185190a9d36d646a8da1913608fa2fdc1bb245e462c2fd84189b2f09fcb4d4d458af6469266fd3f9087d32362c192c298ff0a2c75f4c738576335a630cc6118e640dc232900a98e7) (ReplayFast.packedGroup 6 0x4fe42f18bd88c8f191c26752558d36227c9e6859b0cf93c262ec8617042a49542cd869a8c8f0dac9ce419580c6072a0c2c02f0122016c2ec93bb032a191ca808185081d191e36d92851191103e77586b71216234a0cac06d03161b3c35e82a721a63c220c2c1b5032902de0c280b7081e223a272d56705820af46b4440f849e02dc207898f074249641ce824509ca2de432393a289cb0944b1b84e4a33301dc03c89df2d222742867c6ab0625061e15092c8816f093c207818524b2433c12280b70bf2189a05bc3a104a210140c38721016d433e4b4864717b1139627c84e493832a4c03a89ec89cb2424867440f830a263c12883a124b20e74127824509ca2704b1b840f111e13e44848b79219f28dc03b928293835d5c272c39d074258dc39084e492134fe426744e584a207bc92c92670c3617d405b83cb111e486470684e52786018c86743cb92d22f640fc82af04ce234205bc61b0bea0ffc05b8067079502de1ce926704a24f0c03e8f7b016e072a207cbd912d23a2c15782b303ee0a6c484418584a200bc0c29273049e594c1229267073a4664949807d1356072c4e08091081e0fea949d293074146661289653005e49cc1ce807d2332063ca628f7b2eba189aab3c0ef058631ba941ca370a76077c61991a10a8130ce0ef93892866304c1618c32830b0614941534f8dfe16720c2c24f048a00bc128926725b60e747bd836d06ca531448189c1030a4d3aa62c1ef2acd4f0e30d839d00fa5d724c7c499049e53146bf869729ae600c337898f0cae55ca4c7c98f09764f0aab9d3e309763132ab3c9ab2d99531624c83a0976709f4a3c9776976326a421d4b7f896e03ba484c1b112112a5e4f88bb1152e2ecc5d78b5d16fe07449a6499da4de267492f54a5a94a01e403b89d8a94b2c540398a5ca0431c8c36a854a8917122c8104fdb9e7609e27c0c3f90125345668a8d391bd23632108c211047d3b8ea5281ca9cb74fe41ba8e5b0b360aca768d4cd2b3a08fa3c3cee31fb63ec47c0857d0f0d22bea628ec30f1e01dc7684841855e22bc15647878f0e2102ab1c6032ac5422e337837aa0ff0abc56982aca0d7088483f4f8b9f1641ac845821d21a141ae111822120d53e2e7c58fdd043e3e7aab1c0b5047d530610794c0aa8f124c1d8553ba4d606bc5d355278e22242c33e551d80125ae2a8cc1b124d5541680a82ae99bf337ca3c54f7ab2e10a406d80d91d224a2aa76cf3b04f9537602e80949c77088c74b464d8fb61a0c71d4647852a0aba2acc64d0ab2191a8ddd429237638428bec2392be544b646e87caa1c70be493d50438be25aa2054c0a92571262679d827a9287250cb9d8092928707a4395832c85cb2374209414d85c60b94106814c88bb2cb46aa82f11a3d112e8be844b08ba2622225d17d0896250a806d00d205e113481c4ef1a0863bc27dfd12d1f7e438aa69c8d5047d530644d855a9a0b044c673484f909e2cb2666cccd1ac2356c2d08d04a9732a7c09e8b86a88f127c599500f898e58127d4c5f10bde2ac24b3c9671f513ece2e1857506ce52a26cfc5ef1cc5259e4b3849f1b3d3dae8078fb302c63daa807c16502be403aa10c6c30d6e434a9ebc6032c713efe1ee8fbe830706e4a104179830605e40e5518b8e0e462a93fd72d099d3cee07093d695af2b5c7e08f3aa20341cc4644c61a4fe31842349100974b1ca4b9a449d893a2e92841d447210552a62e183c29cef39dc2b7974ea94b06fc07154a18b860f22a4fc71f0d254cce63c80f31611395639293328b8f570431645c38b86171a276c4ed1caa2692a4dc4df0879438e7d683d721c53cde21f8f36a8cf43cca33912ea9331c1c3e5976e9323127c4c84ba5974a12ac5d651cba3965d4aa49caf7274e2aaaa46c71f1de951f62f89104a8d31c7c36d50d38642434a7e5d0c31f96057c813546787a63f32a30cfd902be40e2a2cc03f13755126934842089cb4494272871092fb11ac4be51cba822472aa23c49f2f05086e0a4821aa88b195c36f5443a04a3f240af90c0a87f11348af534b8e3e4d2a594cb2d094a2ca2a1ec5f12d5550ee46e8418a857161436189bf0bcd509e80a88eca84b00fc7a95421836206424c6c291131925f6145897c925f0bf449752b58d4a5e72548ca9105f24ad245fc713117d20a62358828a79b1abc9e6533f823a4cfa5fac72517e9256e38a895aa82b5394a3348af808622baa03c4df07ce158c1e480170aca1102a02c29505a615942b196130431406619a9018a1cf0744873405583e60152384c3090e111ece17e87b2a69b0bd49a64e4b8a3e568a45cc3ed1c9622e29f9c8d10b3902dea2280b69eab0f347aa5233a466452a821c45920853bc69f98ef12ee54fce881910908d24032821c45f20854fc686490a308d63ffa1e5c3cb07fd4f0609e93c0a7df231c158512da25a3f2c1e990f0a20311448549100a7d3405415948cf97c6314c6368c6f119e319a948c2c11ab114ee29d929092f725ec626c2b7057a31329f1c2bd1885335e66b82b71a691a560078694a7af03940e553cd84d60b8a718d3cd1c6231bc17a8d049c6338c417d8c5ca79b2bfc7188aeca7972adc0518b22a7934b8c8a353c7a45a1b7a9e1c4a91ab54a6646084928437019410d527fa4fe429c94c8c6081c7038c4de53af9e8e43c41c8914ea75319bcbc453a3aafa))) (q (ReplayFast.packedGroup 6 0x49a4953953c8303437c2494177830205dc0e546058d7a26ec4858604891349d427084891dfd45866a98c151a024efc6a3512f80d6230279fd12f07223cfa8a1d0f32282114c8ab510f858631a2885d147229a11948774d3f91921b6a53dca7b0a0e13ec69f5101965e2be44ec85f3164143f623e8bb0a1af1aa4bd04f298e0244021bbc4c9098a0dda77fc9a924d90e9e8b38efe867f0cfc1d34effa1fa113c8894da3a2ea442c229916099133bfc794844f1e6529fe64d84fd19050cfe19f8a7f08ca435a53fc33f287e4422427d143190e13ec644463792c6213c6d14447a3b20ec2170d4db0e1a0b821d3d7b3074e443c223916485c30b8c17086372a1129eea9a8d40947f28fc5198a7f0b4229ea280cda30a02143459b50f1a27e454c22990f0a36f076cbea4db584d236d2876c44f21d945fe37f87072141450e2838501195144ee1fe840d2e35445e07391b6a1f30c6cb8850e180ea03022cbd1bd0b2d437e37f87070e16428270dc5bf1c35435e22790f8901b2034a3c506b921615d2823d27f23c93fa607782c318cd2f8e5f182c1183d3afe0be8ebe9fc3492c79883e11db93d669ae801a9e7b0a4479e8f5921c20e2c8894fb9965a01cc53a46ad8d5a13da7d7c18d24f93de67bc90471f5e3ee27dac1bb038e43a27d8d2c72ad62bd27d2c7210392186a531ca6300e62c6a7cec6870d123fa27c1c2a1219d3b9e46486d89b8f0d0cc0342b999a634b415c8d78979b01845e6472da2fe0f2e0068fa4830b03744d640b7816e0f2c0c2872d0bb2177c77a92af0d9e5bc2660cc4d21bd0f2e6608dc7030a185c2c480b7049e1cb4128937d0bb2024c7ce8bd919b60f2caa94dc7816e4df46608185073a02dc1d084c306fe185c1278ee721ae1afc12880930e5a2f646288ae107960a8c14a86d50aa23e0c0d781b50a1a1414a9389a902165bec6e34ee7998206141ce80b70742130c30b8589049e1cb477385d91f3b434c80a86bd2b7e0aca784c00d22b13b9e12880930c2e09145ec8c5107963c2492a8f9b15c22de457882fd05ee33b615d8cb49983178c0c2465983a24cea2fbc4832a4d06160c280b70e5a3ec21e5ca3700ee2de2197cf9d065e3b9c1c68edc865f0e3c1c98fb4830b0cbc05b824f030a1cb430d91fb24b20f2c44792190a32446a197c0b7104e0616197837f016e1cb41289267030a002400896cd27ce0242197c0b70e5a094430d91fb24b217dc19783cd1982093c049943919da1964a87869299db13449fc8cda998302dc12883a109860e744ae837c865f02dc396861b0bee49648fd8cc1049e0cbc1e58d2d0cb20af463a432f865e02da660c0b704a20e8426484c3073a0df4004801111da093c5ec93e72d9931364e9956c865f4f9c12896cd00be0cba4c7c521264d11568a18455205516b6a5a8ced056e3562274c47f09d10b5e04f892e816f263c2d68c4d016e1c9c13081290ce24fe4090811d0d321a4c16b9514989b16b44c780b71fc23302303d691189916b605b85ad0ce21c9c1308693131e41aa2d6c98f016e19fc3038cc128da539c12792af037a06d418f946f1bde16b40c88a911c6e3892660c98f016e093c660508b8cda422a660c7270c3647ec93395510b1a07f400490bb030a310e62193e3056a330216bc2d7134a17e485d84cca0d704a408e95150d373c2c34d4fe1a82a4aba7d8cf0b0c353e5635d84909e1717d42fb90589caf0a74349498f931e02dc38580c68b5b38d46f58f0b1cda395c01d85ad0b2a0aac9a94f839f2a3e0c7f08f851fc9263e05b92af131d3cb615b8a8e96e32e3c15b8b7092db25b46a0498f816e1e1e32c96bc82472e6415b8b748167048c05945dba14642e41e890c68b534fe4266459387be3cb2205d72920d502ce05995e4816f263c05b824f0816481c91b440b849e1e1c2c48617016e263c128840b0b2616a419093f909a6585ca5992e30bb601dc7d88fd92ec226ec2df90149ddf507469a45db94860b0c52d45a9946e336c5ec80772aa5164e2f18786881702dc3c3824f048a185c4c782510c0e01b401785db01225ab42058cdb05524fe472d84d3222e4524877905b0b26165c2be85a88817102c72145db805e1e1ca3680b7049e16244c785db22764fe480a942709a60abcb0b829d1ddd44ee66d84d52c2d1e1e05b84d50f0d30ce0398ae195c250323c3cc33227602dc4c7824f19b64fe42698787246652ca3c3c0b72276093c66d93f909a648dc122898f0f0d41aeb218d388f0f0f343c383ff2ea641ac8a5520796f24fe42699616a27702dc26a913b1867263cb0b440b86b6396c51b853b18661d648cf87fb107a50d4a18956f0dce4e1c2058d4ea27702dc4c7824f19b64fe4269802f24b20abc476925d00be3bbcb2394b29ddf020ca4792c31b060b0c698464780c60f220c2d2db1c8647ec77740b7816e185c1d0839d030a44eca0a8646a277061493980b70c2e093c89d90d7279944ee128913a830b0e849e19273079a02dc1ce83a10c32185c2c4824f030a17649e68321240e4054869836713761aa4a548fbea79b0e741d0825116f228dc03b8e130c8d06162c483cd0c32185c12880932976419c0c253c3849e4e764848c50a59b0abc1569015038216fc9665293a37e0704156528583824b321e0c3690782238a939c0b70742093c93984cea50727b416189fea4e7) (q (ReplayFast.packedGroup 6 0xc741208605073909b602c826d1ebe0fe41f896cd08365db27afc589028a01647af841b1f120fa439286db11920d9c1ce4f8987fa0e5c2094f5f828a01641f68f5f099d36ce93581b10e4a0c745fa841b0de60acc4d9495f83720704897436ba02a3e220a2c26d03de05141b596cd099e1214a1889aa91730bbc575436b80b205141fb839c828b09b40a28059099e07dc1b583f3072e0fa445c8e23099e0a9c386932127f251e245cd3e511720a6c4af48b98a722b821b5c4cf2c7636cc2c4814500b20ff42df86f3083607dc267826d03de5b641ce836d06d6121492888c911721b6c03186fd03953ca67ba8fe508ae3f526dac26b1b69203640685c12b1936ce267826d04aa221427c84990b9e4fe486a8b7915c228dc29d947500e64c3c17e97d52aae353a4afc5dd0bca106c379859d1192257a4cdcdcb14f237348ba8db284db09b44a0814489af4174aa6911884db051402c84d7099e3ca4aef808311820fdc12a899b054e16241ce836d06d6007413685dd0ae9266e19188ef13353ca6267814509ae066414d91e50b1203f402c95df08e612641bf85cf04aa08bc4428f290bba106c379913720e63684a9f8575002218f4481847d039a14ec51b94752c365f5441e886d0c1e339434290632a9a447a26bc52700b105160a287a72d36135a481c903032d135e0a284c300b2173c29093f50bca106c39194a926fa06cc0da86db1762041435588c918c2465485583f12676135a855c3fd24be08fc12a504780e62b3a571c2ff15220bcc5714fcb8c1a0aca783cf29099d0516a7381449017002c4054145ad3601649ce8145099e16245f0c31d0bba106c39292788a733c1c7e541458a724e7402c83ed099e3d7c077831d0932173c1209739028a0aec0e7851d0bba179436490df0c0a411c5f091c69ebf18541b281b308261be419645398b1207f400684cf273a0c74120839d27f20d9429c8279239114e635295c10d9214e20a2cacf15a250f4552411982320bfc17d8b9882332a7c17c8afe81b3036424b4059828a0164a9083a080b305147af949512c2016439184c30f4e1624a059673023219f4a1889be9f633ec486e41198b121e9c965825480b305147af94950b1259cc0fb88c90b7e0164392894102321b6a02cd6730b7e1624a6681f72816548402c809302321bcca568f89a50a0ac208cce230a5254740a9964a80b359cc2df85b10b1253340fb940b2a42126413f89610b9e5064267927523ca046402c94ac823313e40c5853b146e2f645bc947503be01dcb5496791f363f447c98f891f8e17b42bd81189e233c4485554c58a0a2a7aa5ac07513e950762e095b926f14e3e4fa8bbb17262f2c78985f2a5c71b2435e85f7137512ce1618ffc828b24340a24191826204cc7794145874224340a2405981220164a0e41458b12179c0a2831d0e4a1e9c4df9133073905167af8589292a5334ace81450322130c2594191812607dc2c485e70b7e5334ace9495271e0e740c8836d08fa4b8c29494ad9f7e2f62a18c32304a94e3e2c494cd2b3a52549fc84b3873a06469a98254828b52542c488c909663d7c2c494cd277656741538961121209f40a294bb0322066426781b51376120c1ce4195832a3f8cb8f4fdb8b824de495c8fdb2b71039613c827701ca498a7afd38f0e4a0c74a18949512c216240fe969b0bce5334464800d0b7e26fc36d8f5f0cfa162493587a7035e14a41d0847f0d593d7e93581af03623d7a9c7cc510b1207f400694cd12c209549658ed1271e09ea965c2ad03823b42629ca9118a64b2c5ac54a98e4614642b84e1b80e62d7253fc077139508f611e92b8832b386c0ca971e909f213c53f8c9ca86351b4a18543f81de0b0c5ac543585663142a18d4e724aa50762c497391da209524b8cb7f12e112ce39184b2a82b1a146a2541388a652b2a06d28505653f7e7ef80eea7cf1bdc86f53e3a3ae31429eac0ef279b59649e1c6870d12455a40ac1211029466e80a857511ba0d9c2ce50a58b0e0e82627d0a505cd2f865f09043189d3d8e8cd90f2991332247b15387946e01d45704fdf85862f8a7e9c2c315813dce7b98fdf08ae3f4a9aec4c92f0936b62288ffe89af430c86490b9217e113c26b8daca6a748d411f4fb583663ed299dc36708254c9ea0995c4999b33346aa516da37e10542ff837aa28b4514234844f2045454e4e5850b14413c1e783833aa27f451489f8457204d4516816914508a2454a81cd03922da115c8ad4ee3a28e4534227913c8903120423f8ee284eb0c7c13a52e382a61ab2963c4291c464a62957c59b27a9473e0d991cea54f1c8c9944c2f95820adc55e4c2d8a9e06c4b024c05a01240a41c88ef297f32fe46028c2f0b4230b2783c16302ca3dba2fdc4190bf63c1a93fc8ef24a91fa63f48a1ca3930a1c7ff90c90516423a4b8d1c901dd14fe4b8853e937303fc4dc52799e5242824b1c7130c2112264d48488919f1ca44cb4637919e3192280c9630a0218da939cc691a020bd457c4287850e3fdc149909a850f0a1c144902ca4ab06ec0d981909b5b36b45398d530be63712925d61724960e341c98f26a49743cc1c78f48909b17c44265207881a0e72494cfa92d5102be0578928a37b455c87b83911e9945d60ef97d488371be420d51678df21672379c6f70de53c1678294dea2cb0dbc93c44938876) (ReplayFast.packedGroup 6 0x514443a9731248a15e4a5e81170b6a1e34101885e95271cc454f8a8d138e2a6c258961b107a21b48cf88372456210c38c88c51186090454585f128a25cc415d8116951b09343f3ca930fce2a8c79682bd04962a32398ce570e622a563ca87b78da61e9a398c7310f6e271c394824d15262c2c79647b78f6e2a3e26486968f6f2a6c8f98a8b151e2a7454a804b013e075c394849f022a03143ae876f102e04d4349865f0f6e11e248ac09f0be22452a56c4f92bdd4a063388252a3e7090472bca9305860af47968aa3151a19c43948e5704c12a3e5478aa3098a154c54993f91e59473e261836523e6473c20c4a8fa7f20aec54747438e862a2a1aec0a123da0d743ac4e99ac0a06c4a8347e785862a4a398caa305861cc211ac36504691cc654982c1151a3a643d341178af2076c296831b013e21d492297ff018a00ec2ca85b50042014402585ab10a2469c3988055279e045c3b242358df21c1c26194ea8407080c1278aa084070aec1208a8b040609344e34203a61220f48cf81db013e031402397ff151e21b441b87fb245620ec40b84bd0e2a51442f8973107b2102411a859f04064fe43c78a9d0fce4a02a30c5bf2f3d50c610b8680a8470abc3188574a81b16d410446958e3e25542ee869499eb094467a517b97360944a784fdd9fba45ea622c2b7057a311298ec6f926393f767ee957f220d4f6e8d080c09fbb0f741ed8fdc8087121402153c38a4e0662057c1bb015d4d8639185210bca34fa856c1d100ea05a2828d051115e42b23a6c5270dbd065e026874d291505de04494f681ff0de41ce40fd83c6065c07e80ff02ed400678a90990722424a7cfcf9f284651827cfd0011f3e05848664e059c0a4cd44aa8f2095d31264a8d8ae912694d3e27f8c9aa687179c2df912ca67b14d41bc533b87ee0fd436f4ca187ee32825b4c05d16d14b2e69882fd16114516044913e95c70db4571513f83c60c2a1bcc37909860df288cc6cb0d7e17748504d43a9fa44622ccc5991a85049e8a2913e8087010c0934cff802e09a4a9f499f830626d40c1899e95d319bc7024a99953233fc57482ef15ed33fe17b82fd19fd314e2858bd495c72304b164a91952213ac5718c52a58f133cb1d84d48ed31da4a5e52ab8b2a080a942c9bb0a5211fcb2550a9a4e242a293cc5892b3946468c885aa9ca708741118e5282ef236c0bb52718df21c0436c4f6d92c252547b652518e461b62917c90b06f5367e38c8d9ea2cf195c2f291669e4b0fc479291bea3c7564c8f188dca403428c8628f1b03ea41328ddc58b2da946a62c494cc9f0716242f34b818dae3e0c36f4a9997222a641788b80930b15844c2517f8d5254f28b3c8c928d145965e4969117250ea68b28b0c86730ea419c5165ad222bca897c509112d40160328f3b05ba40121d4c3a9043a3b7a88cd61915fd437e9f38496a1bb48045cf4ecb9d962a5417d8b8c9d970be417f8af29d930a540754ae396f60bd45494979847e558cb0740e79d963b22033c0e700cd13ae5718c5280cf019c275897897ab2f54a628bb4a15f17c448b451582c21452855c1d903ae293a057c1c101d602ba842c59b06f902f60d480bca0d341a484250a98db24d3c773506b9f9e40ac0af90c68927124c78243458afa0d123b3cb9516da2e5c2d08b7a84eb09d43b34ebf812600b475f4175937e41aa080c1750201429e1e595968bef16f42fb89bea0c726a4a934fe58cf226c2007c00f11e626c27eac6f722cd3f4e7e980ee9b4723cc9ed43a7874e368a73ec10518c1339611f8e7d1b41018e031943a934326844ae46058c0a33927c4c3032a75240e06d96e688971264225454d920613e42a64439829e10e27afc5ff22c9395618e8e54842302b41084f51860652fa11ec5c504793c1e38f93609de33bc4bc94ee383c64aaa735c5651cd537062618f509b6707449a1436186660d825f0d46f245d146e0f1851a94f712ec6e045378a3a14da4cdc307267925ae38f927092070d04853454d868242a21b3ca7b215d0536135814c867701642c48367028a0cec2a9899b06ce25ac2a680591ebe0d3c1f48e23067605142a9841b0b9e49ac0d9890292d70d9c19d8589028a01642a9896b13372f841d8496b9ebe5a6c15383670676051402c855308360fa42e7926b1b6606cc0748903a37e240a19dc059028a5d9c02c8f5f07d209548e2834f0a9a0d9c0a285cf0676388c48183b10de64b1a19dc0591ebe0fdc2a6836712d60ec4a8d8fc327f22b8417e833a92d73d7cb4d82a70a9a435402c83e904aa47142c48367069e0fdc0a285cf0bba25ac1de870d120525ae8e2896b1f11153678389410a99240e9e68ee3133515360a280590a9a0fdc1d0454d9e0e09542c483670836051402c81f70a9a173c8c1918d033208fc14d85dd226e497ca9f91d70022240c0e6839f237e0d6c7c494171f861c6c51b93c3237633927c4c53b28ea5964bea8ce49ebf05141d04f0786ce51b4a738198983f2fd49bc4c0190ce15621ded3210d520ef4a9f496ba02a50321b3c14500b20fcc1d0414580b217940a287230a421b6c464841b27ea52a40d986f30f2a4df44b58255073a0d9c11f95172ba60ff2133c267202a0acc46a860c8c0b0b0c8d4426d9802307a0a2c58904da05143928f070db509b602c83f304da16240a2831d0bba1c94267917f0e4a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5bec3898503268a50a468d42739abe35946ac801b19a107a639185e528e207a41f49753073a242c7fa8273047226a2139c5e528e21c8c0f483e9073a242c1f8806927ea06bc29087952ece13242e097032276434c4ce830718a10836039931283d314843ca80a904aa5d9c29080a919fe0ff41cb834f27ea06cc0d8820d12361484bb383bd27ea06c40d78723098613242f2937d28e207a4082827301d608e45d8427381520b4c139865d028933fe9be940300ba57dc94391c5267a0e725e6c6ab133758bc92f911f2a7d086e355830712a61b6a0f4c01719fe5364a9f40a98152086cb6040a9a35217942e081e90436090ca0e80a926f209ac2ba803f23525d4c3e592651336085ca01937528e241142e78e05179a0fcc6fd83a119b52f36702967f26ea002c5e683b12196570a5e6d0d50d2b14eca3a97d50c0907a62e091cd0152090c9bc957129b102a612191a90bca500cb3f80a9043617041269571235a4f8a054c2430b82085c00b80a9179a46a410d9045283a09e434a81e92cea307a34ac56b0d2a31425e6d1a90bca23a42e093e88437090c10d49b983d60e740668379abce0de2417d62f105d086e10d89b926f2411435594690b82085c0059178937326e410d8bcd2352170410b80652ea64bdc9bc800b28061794b3f83fd072e133c86f91790e1a50728bcc30714492f3626a89b9a54e086ea0185c1257226e410b86d5283a01946c3937904e2005c00597530642086c5e691b1073a1b2435e85c1121615d42f285291b8253525e6d4030b824ae48228d870d9241e24dcc6d504361704a38821726f25d4ca0e800b1372486c0f584cf087e4d6c29485e512aa51640fe49b9a8e2170410b80170daa5074ba984f90436126482285cf137226eca2c85e904f215acae0896126c258c40218bcd03d225ec88297749373019436485c10e0e19dc2438f43179a07ac942421b8b82078ca3882432806086c10b93792572582c0e5800b00220c2489b9261020e516413184871371447e00595c29dd751c4775863104725072822d0450b0a51c477585c128421b44121941d042e0a7400b8278a08b16148be803f001607f2610d5610f4d295638f800f2919023e047824d049e1c946bb8a550f4e37c46ba82411982411470b8c20a137081c17b93eca08b4114b9c8b04a08b1e9c6ba85091add023e1268b9f14aa0bac2e7830f060633046858241049e30846bb808f0ffe35d4b4c8d729e87179446490a09a6b3d0c38a87171a693d0e6c6871d1a713b3e0ef93691db13adea2997fe9d4f28540398ac29d37497c4564e7f905640e2715c2ab21351cd601e873506c537ee92592e31c85314e339904497ab14e408b4979822e2f54629921c92af06ec0d981928083558c02089789183230486f45e18bc24fcc4ab48ef87223d0a382d0a70e0a54040c5907502e6062c382829b054254046fd88ef083608fca6c962e9bf75ce47db911e99ef048415649819a520aec65d472dab1e3272387d1c719ed1c16a80946d23861cb237ec13d02cd070e37b86ff0e0e066a0c4c1892a023adc37e8705038639cc2298e2f1d351bf6382870f038639cc0c592672a020c7c18e946f28ba02e437e8dfb1c5637aa387c1c31ce6540471a8ecf130238020c4c06d03862e2c15081888e0b070c73992672a02517405c8ea71d6e11946fa86fd9c6a00ec9708eac8b9b062c1fa95e08387499c37e8e7f28e6163ca2e93ab26525404382870f0e1600b47db95ad25a245e42e680891c46070c31e83972301499e93391b59f6e02da0c4d473037a0c740c48680996346d4a5e476b8d3e096c65840fb88ce00ac07d876b06954e5e53a92e9149108f6209823d0829447e05b8254a02f405c22b911e85b306e40de82d88203036c08053758e4a09229a5d0c50d0a432206ec29701b94d0e1289342937326e44cc5347aefe4d2a8bdc5bf22f54c2e18c831516d94c160a89262a5cb141c882401989624ab400c5203a406083413187070e0256aa96cc57511aa0842948c6d3293d486e7f18bcc9f4316142de84909e130fa499c47f59e121f822dec5bd1f41037606e8de102fe1fd2901c017001608346d041b78b1606da600d1e1052230043ed4c8d88d632328fec15f022d47ce1fa890ca2f7161c1f485e6a2e319c4a4f511393ce0ad44f45109921a02da7b3c3eb23a93d76128917a9e6744247b38f33071a3d72884d109071e0e448b85109a2260e4c8844e81a14248ba0cdc71109224bf40cd486580a63a044329396a39f1264b7e83b09fbf492c6214be39fbe0af45f1510fa6164912874d0e9057a4a42874d10f01dd13f627e84bd26e93b6606197ff215517ee2fd921a92e71bdc4b94985930a163476c46e192f21b82796c48321d1395e2b4856325fa3932710ca17057a29125d0d4d304a92a8e46a825495433c0436b4a9fa68e463254ec7070e1e106ca15931c9537396c9f24a9397422e344f785f317552a36a5a8bae951703bc5b38b5b167e24544f349c783a201cc96c48c5a4d20cfa0e1c70b03863a847109546918706647cf811690bf47f4a2093b88fcf0e7c1a84235846a473a3c6c13f25c91d0e4d292028e630e94983464b907a06a498242038c42034432541178fce093c54689c70e622a7c54d84b103b623144618aa10e32586c41b883d108648ac8cf886d1526090454587430be2) (ReplayFast.packedGroup 6 0x120274ac1891dfd3a460c490fc8913062424444e9831213a20c2c189030939de0c48f94976306245d8440f8312103a739c1891df1122e0c4848a8d6706243594e6f8312549a736c18922b126260c489889ccf0624a504e6183123cea483c189120d394e0c48fb282f306240bc45c38312170a728c18928b1171e0c485c69c8b0624a1540e38312038a71ec1891ea538d60c494249c5b062491e4e2b83124282712c18925e51b360c486cc9c3b06248b948cb8312232a4d0c1891341384e0c48e90888706242214537831214da03ec18900f9242e0c4890a92b306244ac4491831212424dfc189137d26f60c489bc937706244dd49b7831226da4dac189136926ce0c489b2935f06244d749ad831226b24d5c189135526a60c489a88c5b062431649a78312269a4d1c189134518e60c486388e23062438841cb8312072a644c189206d22ee09f88ba87130e4c1c44a5794ae2e8c0398b08874f0e9c8de8c89072243b48784cd39a5a0adc6694e01831205cc98c817d00f937f60508ece9a37346c0968f4e9beb0e5c1fd4def85420cb2426c467109937ae1608bac9afb295c6c08d0d1afa1ffc6124de783ae4dea072c0e52511378e0c896149bbf076c0e78b1a9bbb09045f34cb180e650ca656ca8d188b04147ff4b8d8ca6196c2ba4b8b988a5c72546c0f301ea320a51cc00d04de4fba07dc0d1050603ea230c45f08c240b24dcc22324812636054809292930dfc4a4423da8225d4c11e484d88ca40b23bcc2bd17191c2e7658b5b18c60bf456146519f1e423410e8fea862b0c5418d8c14817b07440b787770ef21dbc8cf80bd02691786a528a8d022d0c8618d884c863b165465841c7a76a0e720dec685205906260c495ad038d06d602985b3262d06260da81891bea04b471241b59c2648a4a2e922928be51c472281c70b0e06d40de8321063a00dc0fe85e1146e2de403b821d00e62f647338ae107e653940c945e1838e161c38594d728de0e5c3f086510bc11da61f38e7686470bd451c41c7838e3ab218fc57d1959071e19181c71ce60c8418e87691bbe2634628831f2c0251ba4c6ce3505460a547008de708d6263218fc31f06421c2c18e831318a24a4471e4323816e0c8ca2e806d24511da6190831d05425404a378c508647071c05b945d1ce62e2c75680b91c6a00ec0128321063a0e445b5804d0cfe1d148d394bd18a238d415186851c55071e6fa8e73064651c405b945d0172378c71a803b0ed216242e781c706420c74a3a8ddd07223b0c97081f50266336c2f883cd25ca3a84a4a85e712c214ec2df912d26fa26e26eece6d1ca2087470e81891bb9378e71a867f28de54046ee8b6b807600942be8595072246423b4d47106420c745b5876916f251bca808ddd825a38b23b4ce3500760094190831d0afa16543b44b6b9c6a0c7c190831d1bd6378c5bc946f1bde379c15582c716d50c8e75680b728ba02e41918df5017238d42ca8e730afa0c8418e802500761da61c8804d0e9e2164a4e85aa864739cc71a8e5317160c8c6fe8e61004a00ec1c88768864715f471a831f06463b5c6ee8deb28ca087c6f14e538afa38d472982231dae37aa729c31f064639bc8af8e5328363a528afce3503ea37f2730ce350556398274fc5851d3e2344248511f88fa529a88bc28528ad432e342948a93bb11f44ee4f8f843e088c7c74e7f894642f2682c02f29b92776a4d80172d9d20ae4ec89cf13ba278c4ef819f13b514fe08a8d0488a31c6429f438b9cfe20ac234845122bd011602288e2832f0e2c01e8196a037497cba996f7203542aea6496f724bd00162bf85b52e26216c8d987b10c420012822c02f25f53b5e01d802507223b5c2ea8746a01b00bc04a499fa4aa267a7fac13724c53f5e03f8173118e3a427b8d16728893ca609f96949dd715d446489bf0db939dea0387e10016003473b4ebf8a3e1c32753c2a124ad39ae2b78e6a9c0b1b4477542d983760b623c6c5030f191b8605a86e09bf7062475f448b8362122a46bc18911ad21ae391886a9b5b0c0ca514d5f83b642aa108c5fd042102a612880a889d313a48ac445587be1152359c58b0d65241e0f18906877b14741de4c538ad6314a207c721081d122e0e0848a9ab30624a7b4d1b8896403267fc5852841165e2cb947e99a30bcc9a24bcd876a1f2a48dc84306361d9408682b290d71aa4b274835814204fc1d290ad0ee61fec41184090dda20d210ad117080507a67538b5a80c70f2403183c2828b02a42e085e5042a1b4435b81e90f4e05120f4c723001e1e9c12a4145828a5d9c05482550472134439185e528e217040f490a089670f2cb8d42158bca1704a469767028a17942e0821527ce134210ac0a90a421e54391814503d20954a3882390e2107a62908bcc828b5d9c05484c903d21adc35f814483d34fd40d781cd0a421e543919767098613242f2937d093202a42e085cf03d2085492f8e9b238a246c668886b271e12cc5784cd18da254fc00b843d26fa10a42e082152c5e1e543918cd10a72045c27586530aea3f94570486b842a08144354cd1a18636b485f491b8bca246a4cecf29133a40b42288fd6933b113c2348f7092371b6c175925f0b8208548e280a9040a173c435c23921a62de4a3a8ae1146e089c039879f0f461e6c3d0879d102e1dec3b087b90f9a21ac32c92eb04e6)) (q (ReplayFast.packedGroup 6 0x160c4588e8d0b7e3abc2448e270342119475484df271627741e18647240a2582244c37f00524b5474e858311623a342358eaf034300a40d08e8913ba116e1ee8ea8875b0cc41bf805708b60e5c70a8eaf1d120d7c3f287f1121a0f341f483ad1d19116e19880571d7214bc2968e151d4612241e683e907e60d3c7468ea9075a116c3f98739106210b437485111d3a5abc71344899d46015c70a83311d721224746805309c21a1c1bf85330a5e14c429684c1103a207c8dc887b0766155c2ae864289c3118ca908e2689133a8c02b8e150b0e0cc475c852f0a6214b42df917b04a21c8475789970d061224270970507860d946e744e197ba36a403b8a868913161c3f3438393523a5493a847f09c21c42198c64d1cea1f6475c858310a6143c2328ea90de2389c3ec88531d72160c287845311621fb474e8331070611f4b6543319d72160c3ec88530a1e114c74e88b107a61fb419885330a5a12244b086d50d9249d4a2d94a9254636445da963114c5122630c861709120e0e75783831d11214e02b8e148fdb1f6432680570fda3ae21a2c5310a5a1a0c1c684c129f60d123f6ce151cea3a8c2c1845f0a1d1f661988e8c8de3193419880570d6a3ae21e7c5310a5a0f3a374c52f0a5a0f5cb5346b59c2a3a3473a858308d6143a326c33100ae3ae42c38e151d1a1934a318ea88c9b14bc29683d7075a1fcc41896d51c4e11a4b53433180ae3ae470a83311e1239d2198c5bf1d5e0f7475483ed0d920cc422986b51d3a258426f89a90bf20f0a198c3ed00520684744864d0fb60cc46fb46b588d6114c713938b1d391936298852d0e7220842168e9d13ba3a8c341838d09810f76297852d11560f7423287d88a1f0f4c1d687ed1d4906861c181a123e20d7a1e7c38d0c9a068202bc05705270fc48da81ab8b7e3e0a02bcfb71d1a39d475c805708ca114c2358ea91d3a068e7178e2680af068c72380570fe620c439c88671d7210b474e81ab1d521b547178e691c4e0a4c2ac86851d5d06ae297852d079e143a0d1d403048a173c03680a90d6a068c02e85c12576214c01796b483471bc429981a303561ba42968a6d241e36e235ad403015201b42e786f10a6614bc0d181ab0dd22d344c683f1238a1ad4535920f1b6d2d361229402931b4df44c646b5ac5e1ad4054932126623e02559c0290b0251ea1d5c3d1075501ae996806a9413012c6f3936f02692676722949e92a340544ac48cba5b647d2461d41104a922e687f8e42864727441918a128d03230c60a86811171230e127973915661e8450481d7117230dc46188a90cae0c340f68c35169a01ccb9b949f09321bccb0d84f9107216dc2289223025a069c0b448c3969a22e45f582b517f619c4b9c8ab301e604143d08a0903ae01cc17f8fff0606301c09e89c702ce012c0999223184a20e4129961b186922860d48de68943228425048b9918630e416188b89187230c3d08254918730dc4658c350f4228244a8961b107a467c41c922318722d3446182bb17f61494603898f12822aca4c7c1d700e604f417b80c1025a059a461c8c31871232e61c951f11870b045f548b9849e305244ec3a326411e8eb7c8b2c8f43090c139479f864a3c4c17e88b88d6341644654659857a4012139c65904e61a0615e82b717d6092c5fd465984e60b0c61c462785ea4f02139c24d04863052116d3f90b59086e2619436843322d4461411f823e163c2908723006e5a6ca9586532b5a4fd42a581b3131e0e5c10c93b1263a16747754219aaca4dc40a28ba0823f163c9b8937d0a425594391889d0d02047cad697cb27ea06bc0d881b30c4e086c5c082190bba0fdc9f4908d1339086636f86d70432393208fc723023e0fa4358822d0a42152c21e84c32b5908b608f85210d021c8c2f1889d0b1e152c1f486b10e1a15440d884990b9e4df4ab29371001a037c1ab82a72f96130c1758bb10e0e487c8468b79146e2b84a3a822d0f3e1e8c3d088170ef61d843e686591d0e140cb7d8272823f163c2908723128e1b5c70386a70d4a435c4de800d023e0d5c26196629e831b7c86786d687173ecc1c58f4120591a06313937d113a041429095650e4640dc35586db0dae0fa40a285510d6206bc7ed868084eb434c13a5037a6fa55941899036a11b2de4619cc33146d2276290969b113a4234850d27d018d423644e969b20c725540634b81a9c62e0419d95ac913b418cab285ac84331a9c81c8219113a01a42005039a0720952831c5210e4615440d8908d0e4614842a881b10b1e418a313d3550c4d423693e82b2a0c717749f442cf827a0b3a81cc601047d40de9b885212aca1c8c36f898f083609542a881b3028a08fa802c2b7188d2cae8ff82cf027a2caa7f5cfcb04a93f6e38681269faf26f424b4fb3871640e4816844f205d3d0e50d8c9f18d2513c647418983123d0a7d0c1891fad3bae0c48eea9d3f062474f4f95831253b20e1c18903853e3e0c49548933306244cc4f6d83124d1a3fac1890fe926160c48984833706240cd4e8183123a02796c1891e593d4e0c48fa082ef06240bb4a9f83122a7a7a7c1892231267e0c4899e81fb062407e4f3b831248ba273c18909cd3bfe0c48f6c9df306249424ed7831240120bac18902e917de0c485f69d9706248314ec38312436a0cac18903293ab60c492e29d4306247ed44818312) (q (ReplayFast.packedGroup 6 0x1b3c4bb86b70d8600b438889590b0a567436880e70112020c04580e32e724fbc12a88d502e7194c62840e38c6223546f88254805b1b443678977064218ac36886cf01ce038c0be8173005a07940648e1301123e8454f94950cf90796071952507365154a44836d0b0a1b3c073937d02b20eb42ee916f27ce470426781e4875b038ca92839b28aa52241b683210b0a1b3c073937d02b253346fd93bb2a52079424384ce83cb44f48a3912b21de144c84a40e38736079422183ad08861b443678f1907361c1c36181e301c5110e221824d0da2110c367851b07361c1c03f80850b0a0c840f294cd27765f141b6862b01ce4df422d827f28d9116e121801329121f2c2c285e70d861b3c7db845b08be26cc8d284cf08e9117eb168cf70bee11d222dc637257e50fc6f484e488870c840f28585299a1b443678f190c561b0c6f88ba087332a2c5f28c7b142a563c63e41e58da21b3c78c839b064218ac38385850d8617748b7808901164f9c2ba844303ca11dc7ca8e0919ca5bba0f2c5dd0b0a4f9c31580e722de1adc01383f726fa079426783810732336a221d239088644dc0f28e0920710e6e31587070da21b3ca0c8e7b2d8e16fc2cd8677278a06641f885fa86db039c1b685850bba4f9c9be83b086db1b44367839b12ee18ac36885850642533436780e726fa0ec46bf848d06da116c6fd97391e322e8222dc0c9120d0e6e36786d105121264073937d073635fa207c0e70cb90c8631587070b0a176420793e70da217642f182510b0a1adc36186cf01ce0a243be839f08b635ec190445ba8325adc24981b328750c86031957b08e9039e07386d10d9e195ca80950f03310a267db95210331039e073870705125e22073c28901ce1aec38f8657134a0c3c00283a11fbd0a2607386bb0c9e195424888d52c02039c32a94e301ce1aec2488f0b123e1b4c94f41478016051a0a4c2392bb1039e32786550cae1c7c07386ab27760524346819b0d3623548be95a5123e041c0f1899e8293195ca8780e7226e195c9dd86ab02924704083917d2165052607381491d821c7c9dd86552f125dfc479820f0c36247a073c71f2422193c32a865726fa5ce4190950124aa4f0c22d845f27525e24abd86712d3602dc5d0925f01ce24d4a07828881cf039ca078b8a81cf259c84180e70baa40d48ca445f8642540489f445b8e3e195c32a864f2e720c84a8081990d72066c46a88d1227e0952190c6572a1d00060008320889f000448d4449800243e221cc001244d10b6000974087c300049e843dd80021e021edc0010efd06b600081ac87af000439f43cf80021d921e1c00110950efe36386bb0e210ebe9a089c312690eb6a5d97808757194c32d88dc86d33a4c9f7435f8e3e2a821a5c6ab2b010d167d7897286630cec26a42d59e0251a2144cb5d057a2e3a101c00d1359068e24c86971afd042e30b85df04a216fc71e88f30d7e38ac76186d10daa093c12281a32ea6042c7658e6f1e0a080c8c383bf087213cc72e81af01260c4c9c194e305124ce46c284cb08424f249258d6e85130da447142038b7e0f240058202821738f436a85bf051218cc78284190376042c32342898b7e177c35f86d51c56018c24984190376042c736800d04071f8405b41a391e638ac31c92af087e0b542798062834353d4322418b925e069c3d9414180ae1c9c327865511a2186a02bc0570c9e176435b8e9e80af3c044ac866b0cda234a029c39725cd00060008df72a0204b471340278b0a1b0c2ee890b0ae90016151969a8003001475c8e15004e00040298e9d00ae39d423581a280af001470a91f3004d014e22984571cea17347134001804e001470a800123e639d2000c027000a385402b8eb31d7214bc017818b1d3a10b402980011c4e0504746418b9bee00942bf818b03420d2c3ea91b90756411474641a1805e0f440d0418b82b2062c71388291d7e397a0d0d2fb1d19014e015802f0a5e10b4437880700020f3443c8e8d1c82017c8fb8e68804f3ae402b8eb30afe3aa401380531cea0f6cb5888310fb60d2c0128df680a73aa401380571d66001470a890d079a0fac4168e8c804f3ae40028e15089e11942348e9d1cea389c0188705121a03249888e22800b3ae402b8eb3000a3aa41ee8e75004e389c3ba86de804f0f7473a8d9708d2014c74683e10a5a145441888611122391c03485cb106621fc0b080270afe224c101855d1cbe26e4a688e68800b3ae402b8eb303423a741a28ea30a6600141448e750ed256b43ab8e8d06fe3a241d78eaf2d8a1fba144c1a11d3a15fc036834107be478423586b50faa1f6c42287b110ce397c1458c7f0576515a002ceb900ae3acc0d08e9d068a3a8c2bf85331c4e037c1988e69044646bc7468769108a526c73a8e5f08fa0f7c14480052036391a1a2c35f1cea0f7c22f83451d5d0d7e0d08e9d0a6614c429687691d1a16cc1ec83af0fe646e4410885b2b5a0dfc4dc8e690662389c231868709810cc606f8e708343068473a83311d1a0eb41af8ea8875b0f84404435f87ce2432198c1a11cea14cc1d787f30fde1ce43f1842d08923a8cad68eaf06fe0e5c1af8e88834300a41ef886e80a7014c299852f07ae5a9437440579d72015c19883ad1cea160c1bf8e1511623a340d083ed08b506860148eaf03423a8c22f83ce83430dfc01492d51d3a) (ReplayFast.packedGroup 6 0x435c878410985663f2c0d881c1231a235cbe24099ae7225a49d181072c9a01dc9be84e51abe03ec27c851f239e43a42a08839107a1fe48cf8ed9271202645f182450212173c2369579081504269be93f9099e0424833823f2a1e49c2084d37d0a3e473c1328e292d36503a083c0fb2e724df40f1810912d24e8c121811d01124bf40bd81930a3e02148e78265042e041c4cf426592123e2a0c9c0892a1e1f7a0bdc08905d61b4c0e38192823b0424b9c824317c643a49be84e512d2141c9d180fb02f6047428f818f0daa473c484969b2465060e874867b0cea133c21d890d0841047618482eb04a25ce49be811d24fa19ec2e780a90762133c843927b040e51f4683411d83c63a2c08e814703064a7a0bdc10903c6094407d817b0dbe1bcc384896129ce3c64be28989056105eeb9c810921d203ec9be851f010a05ec745913f020e060e019836882f71bdc383867b12e62ec4267969b29ce1082084c10901120c4407d88a302f61bcc23b417b81f6228c0f1808503ee3782084c31101f612241328085055e228c156867512e604240c1408582f6021403f88c71c25099607d831109120994246830b05660a6c0c1430b81f6078c188826312e654a4185448d82f6021403f9349118e2682244c31103c65e8c9d88477856604849bf419381f65ce467b91e526fa13940f182af055a4eb437b81b92692133c9be81931c9650247ee8451ad4613f4974411d9c4a04749a440fbae72122462883110b5a114429380fb261a095207dd7390b5a11449be853b091251d438c847718a20c445bc8243146e123427d80fb08da1d340719137091e4bc4a0c860507461f5a247d6fb093503eeb9c85ad26fa14ec24684fb0912090ca3a84771abe28dc228852718a20c44aef8b7919b6123c3a6863f01c644dc07d84a11e721a2c2f7849b25e21812250d37d2e7214ec24494750e3211dc5bc86090b4a126c97894190c0a0e8c9d2449b9aca37a469340fbae7216b4228852718a20c44aef8477091251d49be853b0486357ca9c883d10da123466d848f0e9a196c1ab80e30ca613541e681592faa183c84e91070c0a168c07d844d25e240f493a915c891f4df426a8527011256cc885448da6fa5ce424482430b5a11442938c51062211dc24680890662451a246d37d2e7212241218a37045e16b4228852718a20c44aef947508ee2de429d874d01c6196c89b848d19b613541ab916b219a440c11185b707220a948b4448d96f20dfc8a890c3228e087c267908108e6497c6fa84d688a34df4b9c853b091251d423b8c5106222de45ec85d50a0e4b94a9985f1107209b43fc8243146e01dc22883e52af20f8c04c834119b60e8c23691510742485c1ce8e732976010a244c4772e722de4628937d0a7609441228d5f146e09b42d6848917b2141c03b93eb0a81122639083110a4e4c9223bd73926fa14ec25885ac84db09b4161948088eb038c89b446d81120cea232c13d040e252a22fc2c31b250d7608a81d700960d721d3c477074e117c1608ac488bf045cb76846d2a3e117c58b83a70956119458d445f88ee117cb76446d849e2c7222fc46d160a0e9c1278b1d122a117a236c3a708ea093c58e83a7091a2c6c23689d5097a1222246d6b308ef0e9c23ac2c315e911b61d382c3049a2bd21d3c3a715ea11d423b43a7849a0e9c4ea967d074e11b458e848988ca045a23ac3a70a7a377c23a8489074e11b458e8719049a09044ea8aaf2c364ecc08b448988ea0e9c57a9691057a0bac7d8972b158911b612783a715ea11b4b4882eb163e045c17c88f9158911b658f84990e4e0e9c34c866f08da2c5a23ad67d074d11b624d8b14874f2c7c58d847504a227542448b050096075c394846d0932131458a8b17022a0d7458985f923f617642ef933911e626ec4ac90d70d6e0e9a236c489160a2c5425a848d08da5bac925448dae0217642ef8f0689131324b5084a10bb2177c30b88f3137511d658d8b1f08ea2c7223bc2b715b111d623a8af5056e2b6415e824b158911d60f6824d048227543d38117155e0bac181809f15ce1ffc1038b19248a374c3d684c90ec2379c5824465ab1e117e1208aae88b71e9c198872b20f1103e07a80f715850426019858d054a103c084444384a22b7c15b8b0088634f6cab74401891e18bcaa243ad8ef22d6a1c7c7151d6d0e361d6838f071a3d921d6d11107263cc214cc9ff057627a213cce7325f506fe2748e6d137a10c423f81be848f1c34492423ba4460f720e3c23b04f2071c3389788847718c414c93de838f1b4c363823b2652071c26a823b0d8e1b4c99481c704f250b426641c7ac0208ec36386d32652094413c863105324d8c1d6952904f65e94872800d002e004c20081c7048e1b4c36386d1099e395c33d92f9077d091e123831288031b4c36386d10d7626944758443217610048d543ad847659fc13c81290c620a6436983030da2071c1cb8405111e25a211dc6d108b6580413c82990da61b1c35d8631080a16340fe800d2a9e0a642c681fd001a264c005863126c602dc9fc82551742529c8298fe5282208ec4e28e8284f30a6431883ad04f1116e14c969a888f3f9496c44438d8e1aec4d288eb09d90eb6006952a873708dc10940e38b1a038a1b6c499088d0c8690c896883cb4684b0d417d813e3b3a071c63101ce0a7432e40898da2)))) (q (q (ReplayFast.packedGroup 6 0xd1636786972d820d1412881890d9226fc04c86d526ea02a4367834b0cf636141288099218245349e6828f15e2227c07743458b12094404c86d526ea179c2908345202a0d2e1218378868b0fcc0c486d526ea3944925840a831309440c486d526ea1b3c34b90a5068a1c1cace803f07f259fca1a4345a14a094404c827321aa02a436a86bd0b9e26ec12183790cf645bc33a83b1264e4d0c1be90c115ae0d141a5437d99fa43021a5c3b106fa410c1a5437da0065f5422f8d3a86f3435412884f90b9e51d429d97fb04d90d162f785f10f423ea45a58c13254230c210dd475068a17bc30241898436094436486bd0d9e0de42ee85e507e652341ce84cf1216062412192f886f3086c12880990d9214a4a4a83791f6e161c8bd8dbb265a1ab477c87f486f30944a4a89610d7a086c04c85290d921b3c1ce8379265a123c26785891dea4d0c2df837d00265352247c2510132120c6e089bb048616621bcc39d04a202a435e821b0daa4c9c04c93750d921b3caf0837920de120c72893a321d213ac9f8437984a20264a5b95e70d7a086c36486cf099e5544a4f94990e8616fc7068e1284371624364821b0a42094404c85730ad215bc2df912d1e4607ac1bc9162881f103c999448da6860d94b1e448ba2f60e72244c5e3221111de1d38a7f022d11b69be87a725962e8a228c0951fc63872223c6711c8a45c21b3c6672c350676147828d2059056eaaf8c44817f06740d281a7009602fc0ad8134869754345a9434597b214ec5bc900328e90cde1cb90fe86171e7c7fe42d18d6e1b0c3168026851309b45bc8ae128ea42bc29d4273a14a0e7c1d08273130e5a82139c273023e36ea139d6c10aa60954144902104e50a2639186cf0a9509ceb60833b0e52233c4ca9335121617049a942658d9e1b5402c402d811600b2115d18b055d0726815812d1e9506561e591d11b41064e09e81ad0f820b420c6c09f018a4b7c9d341839ede40241ef902a82fb1adc3618710821718640854109820a40b207dcbc305862e42048c2c11a9d022e1618cec805b32fc6844015802a039c016949f00ae4962016c02d002a039cb9c949f1e0219b43358099123e022c1888f2b0b1207dc0a592d9012249fa045c0fb002a026448f937d2e72357c073949f0cd6197c34b84991e021c7c8379171005a25ecbba871902123c84a3485cf09f25f542a1883b102e022c32c82bd18920adc625817b822a552a045c08b016a052e2c491a917410426b9c801501ce45c4bba937d12f603ec04c8d5f0d2e126438f906f005a0bac18495392d2220dc1b388232c6a0ad465a8cc9198e37b466540fb802a039caa8871f20de147c73d92a306be39b4188800d1449026600a80e7293e19ac780871f20de00b404c851f1cf650640a5835f09163e3c2494099802a1c7c0739171293e19ac0f1824301f6042434b84992aa241bc016973926fa02643e596e11316482a084c30927763a841a5409992f602644278367170a5a4204cd77512f602642e7897305d649ecb8e91610baa1d9a07dc24303c60054073869709325544780871f20de45c4016973926fa0c4479592a328d2173c054819509f24eec3e580991eba33d480381db0a8220ec40b80fb199e357400d8d6281f737a4b424099813244144b68ccd056e338c5fe8cf3277e32ea04cc5f10bde2fe4139408b98ce0ad4662402d805a17942ee801501ce5232016c527002a039c1af401581f60054293802d0116020c463809902124ec493e8147838e0ab2084c08b010623b204cd16f11d900b607d8015013245bc07d8015005a0264293927d0e0e1bdc3598404820f5a6c05b409981f60054016852701320acc0d88146813303ec00a8527056623b40198e58805b149c18895df005a3a2c46c8083231a0aca00ad73926fa041c6af809905d60c2418884e512d259349d18077002a09145f19389233e1f349fe8fc300ee357c9c487592456027c0be84dd0dce4c6c6844015ae720264188937d020e25a4272830905d603ec12a93f90212114400a41099cf650648f5925f055e0ab4383860c802b0264175937d2e720c44272969101f64fe400a86d5099e0d9c8a3401581320bac9be9739020e0c4427280fb061225a49d1964d00ee0054084809906220c24b9c810701f60abc15981c1036226242b291eb05d64df4272969112d24e8cb268077002a4fe487484cf06ce05ec19f94771fb105ee0c7818d1ee50426b9c8099062203ec9be834503050056b9c825527f24df46af80e3055e0ab438381c1047e081492f941908a25a44a5585d52a7200541154099820e03ecb9c937d0132042428f91cf02f609549fc944b1146133c0c981c90cb61ae436280e3088e33dc47141c9ae720954a25851f27f210ec4b992711f9638a413f905b2296453489e912b0afe16cc8a6861f066e07c48a493cd0b2a157c49e419382120264083817b01f6512c28f93f908764df426791cf011211b499c90ef229a4f3489e924b08a6360a0bdc109013203ec390811d02f61af42ec85df21a505ee7d2809882135ce407d8099020e042412a817b051202da0bdc02d20ea038c157411d8c2e0722084c02d1d16091454e8108805b4ec401686f281330264b9c937d020e25a427280fb21d2141c08e86df2762038c97e82b10362064a08ed73901120a24379841b1d16042412a895927f2) (q (ReplayFast.packedGroup 6 0x18b45eb463789f213fc36d86a917ad186eb9c8619802a079c5ed8117095214245e544a9973618ac5e884a50c3649ea0f3c1e717565f2cab2863917bd079e3158bd1022a12a40f3811726e21c8c290956513fa2e6c1ae8bc1057a38645b3855117ae2f2c0d8813f01ea140cb8690e70c322b5a0f3c1e717be0b0c3978b9a8c5b17345e5462b802a045c3168b670c6e18ac326961d173519365b3864d17b62f2c95482b7171255a45bb464d96ce195c4ca4643aa3e18e61618b9a8c572f7c15d862a8c6f19ec3378b770c670aec5ef462d856a18ae9fc8b768c372e6c17c8b6715ae186caa194f08c3706e430cc2c3056e2f7cb8c8b768c2f0ce40398bb688ef11dc28885148c1f327c5af872d143518361948254896b0e748bd91c5082612d4aa8833a8c13068c20d45ff84821a022fdc24f0482557c7cc958f216e1a022fcc8750f2e08ca2fac883035224822e6c78d0dd605ea1b5cfe106d5164e25b868086d73b942c98f6082e30814ab14149ad360e8208ecf7d1f0a3e42083c22323f902de08381f903ee091405b824f0bf21c8488485cd23f65c042fa811d02e2381c188830706b2052492c8295055e1e1c1b585f9a21217ec2fc8311020d17e62ff960104a2024c2f185f9016d17fe12880930bf7041c2f18fa48bf30fd446542f985f60be408b438b867e474c1c5400f8e3e003a001c285000505ee24f817a86bb12a41ae45578dfe155a1cdc6731cd50176005805c80c301841cd409984a202622fbc0171471177e2c5958885b306bc16c4531837614c22ecc56518a5173608f88268b6f171c2ba45a386661cd22b9c00915c515862b785f68abf141441a455d88d630021e8c3d110c9155e37b8f2c8a6717947a740fd81fa3b020a6c6af029912062408c888a6306bc76b452f84c60ab2296c52d2082404422690328a5b562c23397c08a3718b4b6345159c36285a288c51108ed144e19c89ff00f2278a288c33900f2279a287c105204d141e2bc831c89fb5504912875e89db32b41d344e98e4a3d4496286d889c311443ac44d7899209ca260c4c304e5105e0cc8416896b0954186969a80d7005c00588db00d5017600b805d1b410dae128836b0a7628dc302826d211a5ebc01644ab819a4a9a1b5c36b1b462de2250d729295512761618b3c89370af4581448f99f60adc65b44878e522c2a14bc5610ad25412007c655001d061637f8fbd05620a5c0c2446d8e3e2554388445f81ce041222dc10503c626da228d22b0f721192085c5bf0216179a20bc539074d10566b9934d1ae10fe60b283a6868f1d143ea969d00ee0d1a084cf9902110fc606394c72e6d0e0e38b871317350df65e989ff093a2eb41ae8bc286f30edc17240038f62469c155887d00064aaa1a5c3931a8906d6010857903690c2e1858f12834315ec34290cb051e06821a2c3db0f5608ca10cd411047a1b4404486cf0bba230cab2926b035e06c40d9888724c6106420a85ff20b20eac8bd83f12ec604141ce96d3099e35ec10c83811f3e2c34556882b2b1e2c3a101c1991db60e9a02bc015019a3e0410181a30daa1b2436780572a460d14660834b2aa21a5c1c190791f361a84236434b99b6093c3d38241011e555c5888a5b1856363449c8d8e868b548c00a80cd1f021b5436486bd0d9e390c48583452aa6492c84687a709a90d16837951d1291015e36a86c90d9e015c3d3833d019a1b540d180151f021b3c87f83451982555c7cd8fd11f5a3dbc0ce9122868b015c12780cd0daa068c4b080151f02080c3679553249630148de80871c860a44756815f0b7659cc23b433980ea01dc08b4057802a03347c0820303460ce402b8ae117b2336c51b94631b8e16b219cc015019a3e0410181a30d921b3ca4a896104aa0ce48378cdb211a43fc8d4814b1dbe558cafa4339819a00547c0820303461b5436783390cfe518c12a822f12c200548d4814b008206ec72192631982310c572827f1ffe1e248918f968673068c93c8efe84071af410185df0bb22542101c1a3019a080c19c8589235207dcace82551146368219cc0cd0daa1b3c19c801506761e9c9fc86e509a6523c6f1420383461b54364834524d606bc2c491a903fa5674372926304050d1606686d50d9e0ce419d840b034625a4b2680151f020d1412a93a327f201dc8d480411dbd0d1619d90fe86731b3c8b841a3868a0ce42f285dd0d7a1b240d190d322de0fcc29086cf099a265c7458f3b07020d2c12088d52896102a1a5c6d5034645bc2f180cd04aa59049354339a7f2068e29383f307f20fb4290851d0bc617942ee80cd0daa1b243678339068a116c4cb81a3279a43bc860914d22563f2414780ef257a44f43868f2f054d0d1636a85e30bca177406686c90d9e3bd419d43398a4e0fe429085e30bca177406686d50d9e523419d8331211a068c7e440cd8d921b3c0c48345019a148483c40cd83120d1436786c920f21b3c36486bd03120d1436a937506f226ec2c4833903ee0df41a5906f04a2179c2df9463013202a40f5841708a22f8406681bb272a22e45728f9b214642e41e99200869726eca31825101321b3c1a58b7915c23bfc5ec81eb00f211fc24385ad1c3a1a821bec379137606241a28251088e5c9219cc251292a518c054946d144a00241be84470cf6102c9d18f3b06710df66288c4320de25221bcc25124f1) (ReplayFast.packedGroup 6 0x33ac12086710d02094c04f8d81009622343ae875b0ede488c0b7816709f206947078499026904c631b82410261190e32b830d20c60912098c1310632372400a8b2f0ce629dc0e886810c86027c8bb8d810976282408993f919d5190e6df8115002a2cbc3398a77033e01cc0e88681089204f409f8d211b8a37e418196f482630c646e48015165e19cc53b819f00e6557c32b830d1e020904a34868109f204c4096809f1e890c6633d8dcd06320b0ca8f8d56863319ec6e6941706320b0c6ab43199b921c540cf8015165e19cc53b830d0c8649ac1208ceb035e1a0418c8113013e1374aee823b1b8a14744568887194e0e8c6d895911a4119ee6e682c1193d13863398a770e5658ac1968b2f033e0bac180888d09c2348233bc30324d5192e0ef88b30c9629ea046c08d274119ce12686378c6e355a328c365076a32ca321c6510c86355a328c2410d02190c6ab97390f4e14949358ef7165e372469081af14ee067c103809f05ee01cc228936527da1dcc6d88dc52a82221c11d464d80ae1b6a321c2c30496373231bd00705860af46e6824b193d18ce66f8c608c5b2b3c56484fb159912d61b284b48c570224049434b8d060d2a230c4612f25034e7ff8f9b2172430c06990be8c2b165418f450184e6132419d419983322f52266c49f20490ade0e781db23f1003e35b800e848b1c7c4ba423b848a34f411d824f1b3508ee1228d3d175e08ec6b7824d14ba075c15b8d9d0e56270c6ca8115099a337415a8c832c560e9c2f085ff26ee4e242248d170eb204dc9159385174d133611d8d6f048219c4bbd868104a61264ac78d98856f091469e824d14ba2ebc15d82c119ba320c12085250d02345c9bb9739074d091615e82b70586320c66e824b1b3908ee2668d3d0a02297402582451b361c6c11d83a7266e2eba11dd37d047514061228d9b0f4217c42668d3d04762ebc9be83a7224e369c2d28d9d056e0af466e824b19051336266824d14b913361208681013e09146cd823b1bce1d6491592450f4e2ebc10383031a2d08ee1228d9b1b321c64459883d233e08ec2668a5d1bce027c2ff44cd849a08ee1bf8d3d04760af41f88c82848b093c69e825114ba012c1618d9d048a1a045d787d30ec2253468b84cd056e3372266c6710d35123626296c887273c6c86283932181122e24586511f4d122e328906c8843108487443b1a7f20ec415984cd09a206c43a043b18ce2134205bc489016d0e6e74387c90f3a0bf497742e58ac615bc2df82e484fb0c343d38faa83131cac837409595ee0b0c593406b812a17942ee806b0e3e523435890630d6e242c1ce834f144901ae0c4824d00d506260c48095254a5394986406b812a17742f28189254e02a42e790d504fa0e841f483f72cfe01ac1cd83b127d2086c628803f0f950e6e1a7839b2cc509f60c492a704a2133c13e80ab06ca122c30a427d83124a9c26793f9093243542e7821b84a21a5204ac09504a224341d086cf073a161435b8e452b3a12449539132812b0254092c90d074102561288961024a025478081890e3e41bc2df953d0d261bcc95394e504360c44a36929e824b094404a94950b121ac204ac09504a225840c492a7099e123404c8105024a3c14a67821b8a024e42092c189254e24349634095848609340c492a7099e02541888e350cf60a2204ac251095225840c492a7099e123424c9495015216240fb9673119216fc10d8ec50c565784a5b8095054e09f402d81251c2518ae0f197a300fe15cc9a4421b83ee0934953825112be0acc73290d50435185e30b837a8c37527ca6386968c2f002451244a98de603344b9429f849a3142144c25105122f6211dcd3d058636720cfc19f047612a45cd829f04a619c4a78419f83ce05640cf861913fa185c0498bcb01ea2edc5d5834300963b74a978ed28c3312a45cd82bd16ce12a47ae824b047512a614f951f03ce2f2c07a8159033e041412689fd0126185c7b7429f833e2edc0f38bcb0a1a05645ed84a9049a2f6c0cf8bb703ce2f2c28680f50c562f4424f81cf02b227f430b8541107220f4911919f242642b211dc19f176e079c5e5850d01ea073c3158bd117be0b0c5cd823b17b639fc160883905762d9c9118b770a4a2e2409e90ad1dee27f211dcbdf0c860b045b341e7802a045a0cfcbcb0c32079c5ed823b0cfe18ac16182c1099e2e6c5b38725061a067c49586a9022e18cc36d86dd1c722ddc8b7829f055d067e11d862b17a20b0c5cd867f03ce133c30c8bdb094a2f5c0cf841f09f62e248ad957b17e918663158bd1047619840f38bdb094a076c27c851d217a2f2c5eb883b0ae3205c0bd423b8c562f440f38bdb094a04545ef86190e56186c08b823b17120c0c2b884f90a3a2f2c5eb813f2e1a3c7c41d8837102e208c2e645718d56045c3158bd10db6195c3278bcb1f320414498843b1c662f5a11dcbdf0c36045c30c872b0c562f440f38bdb094a045409e862d04762d9c18686570c6e2f2cb868bd70a3a15c211dc61b022e04f418b86190c562f440f38bdb03b6045417a824d048227f45a88bcb013e142411d92488c5b186c08b81e717b618b45b38019179518e60ed8543244a189a316cbdf0c36045c09e83170c321cac3158bd103ce2f6c25281db022a3bdc454830d0cae27f40d786370a86465c41d88370142205c4118bc1110e))) (q (ReplayFast.packedGroup 6 0x3e4a087c10f02221cea31bd1bd08d63012309d3f9087e0982304c5810afa45522f1c40f1ffd161e019845a89d30e6c3d14463a7f245c426941a58e3e06921c1d0432faa304a0cbc5790046065a158c71b07062e7206ac04b0c9500d606e85650c1e0cec4b9949f01aa00d49ba86df12e6163ca0593ab2cfe0ac45bc40358486243436f80350e9a0fd421494c320d24cb4bb840d581ba1594307833b0dbe00d406a890d069a1d341fa811f20d2502c081842901b613a47ab81ef00c2266206ac0dd01aa036608f890c81ab159406e860f0676182406a8973293e5a6c486874d01b24f3457895eb16f1036601a83970206388c06c84ce81ab1b7c01a87a72e7209047a8872515d2041423184291c46530c109827f069a0f9c06a839721510cee2c3950125a2178ca9186f300d6527c19d4609aa021824309952305a9184e304806b0b0e4b442f1833a8c13431c86285790b1e5404a0590c9269646148478609209902fe12680be8c1f56b406e45ffa3a646ec36f45778d0a3d222b2c77501b90826035833a81bb17fc06e90930c264024a8094e321e643dc7b1857720aa0a1430440dd8bfe183c2b28209006603722b2c60f1f5a17fc30990092a02538c15094e521e63c9c87b8f630aca43d482a863721261874a029537055241c416294bd0f16448231bc25705560a147c280ef04c2012c507460f8bfe082415087848bff428c2ff860f1f5a43cc30990092a0243dc7b1857b20aa184430490928c231c14017861d1f42523a307c60f21ea162485185ff21e6184487b8f630af6184c804940b2126182482a4613825a3c9a308d5010411183e85190550c1e402400a81068c1f43cc2bc85ff2a0243dc7b186092126187414d917101dd182631080031c1517fe147828d21ee540480445fba60e4e7c967409181223fa22fbd1572282115c814459987560b4410c455ba02e4452231c72524591186bc9846121ee118c804453f9e363bcc7a581071dc113c62e5855a89c330bc15e82b515a912967e9849b8582126a22ec4f10b31113e35496e487c309049d143af9dd23c3a1cdc0f501ee2b3a1b3c05f2d9904ee2f7813a867f17bc910932e815f02bca1d43198bb648c498142cfa3263d2a104cf27025a40220b3c5f102771c4c3094133918a0cfc06f8ef0818b00545968131017e031468f845d026604ec64e8d552e961f3c3bd813d14ea07740798166835b23ac1df413b9f722f22099c0bf1aaa04c40628d1f14ea2cb4ba587c70f721f3c3bd813d08ba1c6c0ee8657026608ec5e48fb90f66513c0b384f91b5e03b409d81ad2c22173c23693ff0c061a020d6c6bf06bd04ee32b9469054e1a749b6413387362f22062c0bf1aaa04c40628015165a195c35583071e5651a40d18bc9073608ea062c0bf1aaa0af464e40bf8bfe08bc31b9739018a2cb405f872b0262195c1868f010db6190c1f889c30a5213846fc96f4818b0c6409880bf0c6e5ce415b80c5026617fc39587190636027c09d83af178a240447f961b1d7604f45c183010ccd04ee04f85f10e325a1cac793770b9e129468e86571ea104ce0988319017e19bc8bb82410d0204cc24c903e8267027cb0d883d233e563c6f38ba2818b1c6408b80c522ee0b3c58440c5822e2ca4ac785fe817f5ce405f8ac9056a0d9c56d40bf8c6e5ce415b8319017e06b406280f3193212942fd40c5826217fc38c867f063617c404f80c50f5a21c443a924506ce1844431853f0b6a15e42ca8133094a3aecac78a09027604f410485ab0e6e1e4a099cce7056a3262062c09f107e1d84b0d813301890d9e87d872b025209840d881c7065906b63958131193a0ad467482410d0206b4922812903620cb45e482070606347a0d6cc9d165a0ad467482410d02027c18d86711b7a04543d681ad027a04fc68f8dc30bee43eca538df926b502fe31b80bf193a0ad49fc8ce8817f0c6431b9739056e04c41f082410d0202fcb9c8105063218dc395813122ee113c07983671ffd113e30784bb18f10d9e17f82f511fe24045c183af06cd02fe18c86372e720adc1818131017e0f8608b83e122ee2c221f0c719059f53cc9d985fe817f0bac098866f0e560f8489a966723ca12642638e5b04ae586c41d8837107a1dbc3dc919f017e04f4167869d0e22180c340809f089d02fe1758c591a1a03cc02580bf138e2e0a1f0c60902621c641f082b516e601cc75a917719a90f8638c813d062e311c0898b5f00e64ddc75a83e10d0231e40508885191d182662c82b519710c66b9c86370e560c6418186ab0c12195c4548f891e562fd40d781a300ae5364120975313863cda304c31906065ce44ec81051d0a286c7ff82ff13e90c662ff973913b218dc53a8673061a195c09883191e3a3c0411d860908d919ce51e89d90e5604147428a1b05ea3ffc33986711616071c157467394360ad45174637aaca08ec9be81ed1152041409880930bc218dc74289f50baa30847bb4637a6fa07b44549565047649ac17583030bc218dc0e782410d02027c061875b24461e7497681cf1f321bf45c1463793b2045c57581d726ce17fa270ca7517924ddc68f43198be224e448b89f4834b195c35583070c9a3caa098c637034a04c418c867314ee07b41208681013e1384025973d1b0106960cf8015165e327c17f8131063219cc53b807303a2557c15e82b51aae) (q (ReplayFast.packedGroup 6 0x5dc12681210cfe52c4602812d1e063d242ca85a710a221543d8886703c64004068800305563d34667825d05460bbc04341e381ba09fc14e86370ab246f2033c12703c6126406e8177038a094412682430242507c1ce84c702620d6c0338cf50426076c60e8ccf1aba4d5c40c8813100220dc9af85411a9a21348f18e771e39084e090941f049a019c67a81e3093207141094067824e07e40e2824d024204a4033967e84275a441758f1c83c705dc6f1412782425cdc09086572b5a0e5c09084c70932094430c941f03f205dc12682432aa21114b6b8127083a184c21f8cf5054e076c1759691183a333c6788d5d1a9a0c6c34880a31032206c1e787ab026e4e8464b820505d2341a093c12104a2186478084992b5a04c4a0f81f703f205dc0e2824d024e13e48ee83592cfe4cb427b812919ea076c2a0883b102e084c0f1913f1d923782109d41f19ea131c24c82510262110c78e92912542197c6ae817b1ac505de128824d024208ac109977480ff35640bb807f1c023c8a115c12904c21844b3f4213824254040e282a104890716128824d024201ac2c481eb038a00cca73857f0c8615a42b785bf296244b4721871f1c59071603595ad038907ae128844711d204a20e2c0dd038a01ac128824d024204c431b84b30c2652c20e2c06b04a2093409095010d6e378c248803f0d9e0ec4bba4121849a166c12884a128ea07ac0e283f7024247540188f670102237c8d287070cf21344aac8386838b0944250947503d60714121859b0242032c10988e91219084e45189ab0a5e0acc4718213102a24748c5412184a21284a3a81eb006e166c09041eb84a251d425081c50486166c0fb93f91146236c0f58067024359fc2db82ac80cf094445181f701ba019c09088e9118e4d24a6e805f04565b441318ad70bb64802033c0cb073a228c9fc824304a2384c4d582ad27d20acc1d4829d05ba0f048c5923f00ce153409841eb84a212840fb947507ee390c9258e5b09a607ac6c3951116d21a0c46386f7231609e42a841c580d60944250947507ee00fc1c481c50526390c3e58e5a8713094425081f728ea166cb3f83890b6f0accb68829d0951166e12881f90941165e0ec840a8aff163cb6a41c580d607122b6c4892e01159624492da85bb0b744da455d87460632259d79108a611ac8114387870e58a220bc0151ab10d2e2ae8f4c867702b4205428fa5fa26120d0c4b31dc204b47b7811106823f447e695531efe00cc7c285b91f2504460888fc903423dbc0978ee0834354047d6860f0aca0cec7e78f9b02223f247e8857f0d0e0a3c77081a10c8a21ec39b8fcd06963dfa0d0c6210c3e3e4c7e3829b122104467d684b30b1e105c7e8860f072e3eec7708fcd0aca3e6c0d0940b022112cea8084179ede04b4770439f80ea4f8216bc1d30ad907660568cdb182248dc1fb85f103b2005416b839f05860aa457981cf19f6081c09e841704ae0b343de87bf102e1eac11893a10b2e4fe423d8d32882f081c8f28cf71a6604541ed8d2f068a027c521803f2dae0dec2cd82ae868b0c6c1a243db8636028c64b87ab07b50b5e6ff8cda83b334e40ec80b72c060fdc608801516220b5c17e8e8726021f3c2ea883f29664dc47778d7f2a710fde05b9626873f0054572415182a2254a16bca5b18560b5c58840ad99b6512c1cf81f903ee235405694268753238c14d8cf6873f336c10885fd114607dc34188e304923684a608cf72a7e0b9614e897284fb07e414d95048493238c14a8cf6815b336c901800b1146368492f8211015a0044a2593f9049207e496c859d22da396a124c1f92029050e608840b002a336c0a182eb1d55050e66d824327f237fc91b853d1b0a34d40ed853d0a8e5a441d48839107a290c67d9223233e263a047c5090b59007e0a195ad0286059404785dd0da21adc04486cf0d861224721824904320b9400f839f0b6e164412a879504fa1354082840f01ba19fc18f9028873f295426884d51c56154446a81b10c5e437a172c6c30d9e1b440448e4305ca092695382491f560414207870b1ffd0b962ee86430bba122435b86cf0d86134471584d50f2a15440d890df0c5e2a8a15cc0170965050e0478165073a17741a786430d861adc2ee848900d608641a786d105ca4974a82856b0572047c1f484990112050c71588b68287177424485e911aa095475e832d039a06bc456839f16722cdc55b8b3b15da2b749e5831b0e261a8c0a18663022610e21cfc4890b9e5aa456f82bb16790b965c68a2485731b4436783f72a0214e20b2c08f073e1b3cb5f85dd011212242e78f6d02ca1a2c58782b9161a2c445848b07095e46da0b2c6d10d9e059472181c5237614e20b2c6d10bba3db4367808902ca0b9467f8cda82cb5afc9ba8d7f228e43040b281631f92429c81242e58912102c01f970917190ae636885dd09121b0c7b682192dae092401f840a811f0224367848904760e9c04796bf073e0ae417285e68573243424485cf1c8635b46bb8d750bde073c2849076811f243436886b70d9e1b0c2448e432b3a12440cd8417011e13449fc82b8882f01ac31582a5082d0e2696685c12a090e1e1c48f35070e3d2234ac37f0d1738fc307468383ee237a33ecc610b5919ee24896c88ce7288c886819e8ccf2554bc6464b80561852321c58911e6031c51241118c42) (ReplayFast.packedGroup 6 0x48415d8b6a8007378c0218243049a00e401080dd0006094401d8c05025a3d242d2804d0b12567425594951f06026406682891ea616fc7df834a809b04b401080dd24122e2c5ec86570695010e01c8021049a090c0268015201a52dc02f84171bc6019c027802b0076010c721404f81ba04b4b04804e80cf378c0c8805f0072005468295e7037200bc010800304a201ac2c4959d09565254a368ba7019a5ab47d590d50b7a4dac805939108c6390c4bc8cd721ba308c801404d819600bc01c80151c3900e6010824d013201341e680dd005604b401c804f29c63a9ca4782a10ac6005c06d8243286100e60268021049a026401c806b0b2e418c3858127188500e6026802b025a02649b88021049a43541e680dd000602e40279501006600fc25486df247649c42cb84f92a3a10a4711874707420da4b6c8039007a14ec6cf8604809f40a40fa8fee809b09349b8802101ba0dfc92583cd009a021c033804f1f560a8414a806480cf4dc4474814708c5013e010809926e2492c24c8607009d01361bf802126e2026492582eb00ce54047d5950f180a0684096828d02be01346174067a6e200fc26a4065a00230144be91bc809f38dc0828c04807f12a4a4f4035830611acb91402d839e045a011c01521a9008601b969b0042008c0ff890c8047008cad6804f004201fc1268037007e2bc401693f900ce497404091aa805b2de404582f715c1008ead6837f005601fc1cb806b004200dc01a80b9218a3ffc826802d004604849a582ab24ba423a01fc24d009e0084b4d972b16f256b41bf802b00fe0e5c0358035007e1aacb6b806500f64d2c01640658d5600dcb4d925d2356254c0a882e326e2133c032857280f7126436f925123e6435410d82230341013ead680212d3601ac78e402d817243147ff90c7032e42c2010d69b005a24341e680052aa23c0433f829500fe09fc01b8035000602e429b80c708da1c7c9b8866b0cde072430d8ca10eae10ec1bf967f265a0684b1680eb0056007401090572d3a013c3a587490e9e219c3a9885900f6174c05491570bee1562054ce790b5500b6b4d8295000a0bac03f8499049a090c04c803f060e02a4953802d08c60abc035927c805b4354001853b16f209b41448ae1005a1c64b4885470be2081c41b87c324561ee411893a1268a0aac3028bcd199502a6b4d803f01320a54002807f049a00dc2c78035000602e48f995ad06b2243436681a106fe0e5c3e59371010200ac45b86050a762b842d6802108e611fca7f86fb0ab5020647482ac80ff378c01ac3412a0200d2033c3970b1e01ac8548723116d00ee01d837f1c8619c47458e5b01564fe4094916d2cfe017c771900c8077492c1bf9188805700ac1a0803b00d6183a01dc02b1e9200ec0338f4d0aee01fc77982911e06505442a88670ab211a48f98f4680ff18447818f851e29019e015824d048600ec7a594831e8e5a6c15195011e363bcc0b18067228a2432033cf1b0006045c2ea821f074e3c340409465042e5cac2b48f7115c100ee015967f265a00ecb4d82a32a0203f429f403b9e9200ac7a6969b1e063e1478a829b052a019a015c24d0076037401580a916de2de4035867f1e963d24781859524b6215c3ee8ab3034201fc7798c8d0cae3d32054c02b007603745b7957d00d63d2c7a48f030b2a496c42b87dd15660684064802f2a1e116c7a68c8d1de500ae01d80030152310c14f806b1e96175401540a9848600ec00181770baa3d2c03580a919b63c3404c80cd034a3d1c953848f19ae081c2858aac82ef00ec12180dd000605dc78d81f71e9200ac66d826d17b201ac1ce85f103fe3d2c1ad8ae10446087c30582fd03423c349b880c90102085c5b4853b21aa5b8c30292d32bf500ae7818f490b2a037433f831f005200ac0d08ef30192032c00a84e6807700ec06e81c5031e01ac1258ef7246d063e01d80dd03c605dc1e69215059e482402f818f296e09220f1c0dd0076078c12681ea83ff45147c3931083d73c6c0e2809903d623a40fc93e90b6217747a58eb1005200ac0d08ef301025404254868283d75cac7d841e381ba00ec0e2824d03ee0264125923700d6485416792fb241107160e28f1b03c63d2c111821f03423c34b95824328c9078e035824d03d607620e2c00302ee17547a5806b1dee38d433881d882ef0a8c15082951e9a3bcc4be8f1480770374001803b038a01ac7a581e30baa093412181ff02ee25a20ffcf4b11d20acc156863526c6384c0d083ff04425d4c78641e381ba00ec0e2806b049a4e8c338817725220b3a0e2c24d075a09340e281eb0815071612680031e96175420581778cfe08ac7a48f030c963bca01dc24d0075019e89f853e8077049c033803b009b5404a8781771de500ee093806701ba0aa405c8025038a417c01d804d0e8a469c9e781ff0b221554117938d2a021634a87932d227e519cb909753189e2a420e2c025055202e409095012a1e3fbc0bbc1a12cfe44fc0af81290949049e06e82a90172021c78d90c5004a4134090ce4f2979021600a810480cf019c090924d005e51b42b182430e06049c04286de824f2a442548e8b26090486b3f84a90565019e15480dd2192160c8628f1b010e41349a5831c80070944090824d00065dd4094967f2a1e45c2001c1210496019c1288619038a049c06e860904fe))))) (q (q (q (ReplayFast.packedGroup 6 0x131c8b8810b04aa18d405f81bf04f61b6c9358529035e055413b81ab2c9509de21f926d054d055629483d309122584082815504ee4724240c477034109ee24482550daa183418684811cf906fe24480bf036649ac4548a250daa04142c4800d037e3182085c12506ea0164263890d091252544b082410b1246a430f9235073902c6058825480b312241ba826500b20494486862b0d9a25842c48f8302161b9c12a8bf5061a2894004800d04f61bdc1ce8561252600fa373c241016312248d4858912c2049430f80b1016a00fc1ce46cd891226747228e3d00b118ae244927887a71224049973904aa16e42b984890b1251b4471959d00b90dd61ba890d091216248d4815f29ca5404a05928900ae12247c185bf292a25848d485891f7e34fc90087251f62460c30f415f89123e0c2df8961235216240d080dd07a6057c315973912ae187a315c607074e30140b093ae82bf1b5400a8607074e30140af808687a70f4c79f80150c0d144e7ce912887f3144c1d38bb900e60942092c375121a049434b83a1249606849e68d79175a01dc1094375802a024a092c1250c564ce409280890da21b3c1fc83751afd0fe60d093c921820fe48a34375824a5dfc244949528c218ac04493a903424ce4a9883751c86181a32cc899034e41f22c3c659174513d6244864f0d6e009c10c44e38b0e0af415a81c4801f1794007948c880319bc80788fd098e06e4b0884f5080108560ab84e3042912ce25980dc8d9306f481444a9857612a21e7c31b013e0f3a0bcc1790b551af690c9491111d1ad629086b3a6fa024a358ce3724e63ffa03dcb651c2e2cfa001c00300f51abe00190388573000c15c4673800619ca2ccc0030b311a860018dfc8d37000c77d429980060a621b3c00306cd0ade00182b68a03000c28040c58006031225ac003096918ae001862a8733000c1cc41e9800607a234cc00314ad1836001860c86fb000c1be45138006144a288c0030a211456001851488ef000c23b452b800614aa0cac00303290866001821884cb000c132414b8006052a191c00306451a460018c328d17000c846468380063ee2338c0031e85198e0018fea8663000c19845e18006178232cc0031af9192e00194ee8c8b000c9cb464380063b6231ac003123d189e0018e208c4b000c54946238006444a30fc0031741016600180588c37000c8a9461980061fa2309c0032201184600193868c1f000c51f460b8006274a304c0031899181e0018cc08797000c1e545f78006298a2f1c0031381176e00192828b7b000c8cc45b9800625722dbc003152d16c60018fc48b57000c94345a780065b322cdc0032ba5161e001909e8aff000c742457780063b1a2b9c003297515a600196208ab7000cb264559800628da2aac0032515153600191d08127000c0494255800609522a3c003114d14fe00188a483df000c0f7453780062812297c003143513de0018a1089cf000c50944ab80062852254c003141d123e0018a1c88ff000c510446b8006279a232c00313f5116e00189ec888f000c4ff44458006289a221c003148110ee00189ea87ff000c4e443f7800627921e1c00314050f060018a008763000c50343ad800627ca1c4c00314590dae0018a7086d3000c5364359800629ba1a5c003148d0c7e0018a868613000c4f742dd800629a216ac00313b10b3e0018a2e8553000c53c429f800629ca144c003149109e60018a3c84db000c53e426380062a12130c00314a109760018a2a84a3000c533424d80062862121c003144508c60018a328457000c52f421b800628c210bc00313f1084e0018a5a8407000c50641ff800627da0f5c003142d078e00189ca838b000c51441a5800627420cbc00313c1064600189ce831f000c4e641778006278a0b1c00313bd056e0018a8882a3000c51a41478006282a093c00314c904860018a4a81fb000c52740eb8006294a071c00313b5033600189d68197000c51d40c98006291205cc00313e102ae0018a808153000c50f40a580062a0a04cc003149902460018a60811718848ce8c7e810b3fa415e809081071c6428492ad2ae9020635b8e05004d01fe1b5820280f7020c0f789aa80d704142f14067816e006600c8d3700d652c415e8671018e31f200cc01926fa2c3c0e781310f4e5594a8f82eb060635dc63e8d1317565d1c3b9922b0f7209341208a591852027c23240199b1604c42588015161e006403d8d368033362c00a8b0f00d61cac0338d13003231f432b833c803304f409885090032189c17a86e30ee609043dc8bab270230a2033c06b161e0c0c0d28c7d00ce056a03dd2a1033d01ae1fb806b0f4e363c160830d18f901ae00a8b0f1b1e04c46c580f505820aec63e8cd90a4a344c09e929505ee067a033c2ff033d017e89b830901c61b7a026d64909a9010e45188e2807f120c842403b8cb2331c15a8c688073350c959402b8c4618941e1402184fe0212001c039004209341218003008600ec01584ab007e0264144403faa02539401f404380065404126802b00d653942cb803f819a0b52015c02100860934001802b007200fc9cd8b8b0ac648640528586807f000ca80804d054200fa026c0030c3a010c1268039004231445ec8b79054248648559068805700ccb3f85b90559000e01080dd0086068401480b9000600ac09690291fde) (q (ReplayFast.packedGroup 6 0x3fc1048d8509a643048a386f3002a02ac01385cf0db61c9486a8039028e0bbc17e809515c25f54af48aec828f0b0c1be40ff80b2007c00440ab80b212240cf85dd0bca00240dc802701fe05940a381c105fa05d4055815b04da13fc92741c180b217742f280090372122424e80fe828f12240b280271bae2ce4131813f0f66140c09840ff8912067c01380ff1bae359c59c82631ba204fc12081d100e604542248c3a81ff122402c85dd0bca00240c081b91baa009c0e080ff015609841ac815b04da090438a811512de051a0e0c0590bba179400481b909122c0459e926b057606c49f48ade8373195ca46401f8d6e007a07fc4891baa01640cf8073030200242f285dd004e06e417b80ff24d606c49f481bf1a560aec65e41bf83462fd4355801e81ff12240cf8009004e3f046ff80fe837306e46ec813f09fe10d20dcc7b52ade5f346db418180b20024013848905d60c34183831120c643540dc819f0302358c6b582611ace35746838b0109fe128c49d4181804e12240b283270f9e20fc0df818109122cf445e8b34837f0c9c3e7883f004e12240c08b38837301641758009061a0c4483181b9004e06fc0e081c306962bdc6a481e189fe4c3a0e1c0270b9e17bc96990768383173c6b48aff1a9603f438985ef01424d420dfc05905d60024186831120c606e42e7871b25d61f3443681bf2852002418882eb0b9e2c8c1068368837f173c0f0894f2d2106e601384890b9e045c01682b1037221cc97585ef0f9e2ef483d8bbe8373173c5cc8b9517222e7425197d4830305d4055975b04c505d6039892f014236dc45d8db882cb1c5c38e8dda81ff358c6b582611a9a359c6ae8ccf20ca2c02022cb272faa2cf2013c17500b201140b286a9004e002407f83b5110e1b6ca67814f294d009e354801f091251a4104401f8bca0f343298027003d059602c85e502ca538c6f1416580b21b442ee85e5015b5234267404582ea0114056818100b20f3435485e50e4a418c36d84d50ca6009c0b2418180b2015c33384d2815b011402c86d10bba1794186948d0996015a022c1810912095402c86d10d5217742f286cb291a01141f483b50012269c056418180b205d42448255008a0fa41da81811262497a0c0c4890012016412a85dd001e0104056ce430159011622788ad077a1b840dc81bb029e0104022800882ff02fc5c941758a3a01620afc0730341051626a8056824b107c09040ff89121b0c365871f04110226194817f03dd006604984808013162400c805709122894005800d001216fca6595d107da476c42f93f927d206e40d881c1277a13cc9fa867704e2529c23182550112187a004d4e7144a0024b4d946d00ae12240a28125292a03fc0af4125ad3651b40924145a8da5a6c02c812583460ff2044c5890912170411c82df14aa0b4c13a86c3041100fe2448144803300fcad694e728da068401f801900ae0494512800906ee390c04480e70c12052a092c03f0032015c2688c2124190226a3681a1003200fc9be91ef03d1020663c81310a5e323caca8c688033022402c83cd007e51b4ad686d101ba4804a7381250032020471f4125851a0a047fb408980b20f3401f969b29ce037403291ef0033015c24c84890b9e00642558c7b22ea31da01fc03f024a0f34b4d946d2a021b441ce92010103122435b80890d9e1b0c01380810332494c2e3824109d5052e2c2801e824b161402b84890386391201fd69b00ae0e742c4946d144a0024005803f0912527c10486d50d7e1b2c71e81752b3a58e42ec913a80af0524070869727aa162409280e100ae1224b4d8a2529ce002c00682872802052c8f282af2a0a0ab433a86790b7e06e4569926928920ba41c086ad0b0d052e092848904aa03842a9969b0d2e35fc92584890032049412a855301c21a5c2e78e49287a31ca092c58901c21a5c02b969b02960904ab185c10249052e0a480e10d2e09040a583810815052e72d8c5081c31b44070855300b2161424481490e4a177493581b10482052c2b5862f0b8e060430b82188297161402b80e10aa601642ee926b0362475c0a48241039a3db4b4d86b70912173c2ba8027092a08641c094af1b0a308cb548c7281c35a6c0704125aa0a3142070c3a10da2022402b969b01c20494548870b251202041c04125aa021b4477640e18d861b3c2c28489024a53344b0854f0366187a02bc4890b12015c02c8a25001a052c318918f01c2095446a85dd19fd038602b8a25001a052c8c7863101c201620a5c14b00ae1a5c512800d29ce5a6c02c946d0912173c392973906ea068c8f58e1f135a18cc1b685e902623a5c15b96a90d062f220a5c0570d2e539cb4d805903463bc4874405784e610845d2855326fa1c8c02b86310c7609dc87f81be80af1c8c13984210aa6122402b854f036206cc159916f029510862c4897f0b1212242b797670bcd0fce244896086eb068c5fa427b80ae5afa070c5e50bba4fa40d880e1130509de2a98ba50a9650e428b83f3020a1c3421041bf820a10820d5c0150d21055624481b3016a49ac12a410b8b4a59e2058d28f2c350166486837500b21b4431584890d9a042c0d9926b0161042e1ba8059091216142f381250c5652547a994610d9a1bdc1ce91bf0ac200fc420800924b901661ba862b0d9a1bfc37b8489292a2584092890d00b2) (ReplayFast.packedGroup 6 0x351c9838e110af216cca45885d0bad01be0bf81410432193c32a88d511a204c434088dd00de0a246a381d1013e03c40618db30eb204f409f87fb1a02354c9838519113903c63278655043201bc14488dd1a8e05fc0e888d50d02195c004806d00ea08ec29097cb023e34c4201804b0ab901be0bf81410c9e195446a88d102621a0446e865701ce074c98f87cf0f8e1dec915806f05ba4e8410281050afe3ffc0b5929d038e04dcb44827880df05fc0a0864f0caa2344098821911aa4c7c3e78681062a23742f480810c7e01bc9ee8073177501be98f87c7245649140f98875013e074c3e7877b01e2200c3b087d10e3617cca2791ed260e38446d3818b0b6a01c40378335028e168c2fc86650d3e0964015862882ff050410c864f0caa234409888dd01ce0b5457c8b210c260774747871b064e513caca8b2d0f9e2c2440197cb260e0f6411d414181020864073814105f22be20a0c64f0caa234404082fb05fe05fa040c2190cae039c5648c6903d2086432b8c6901ce2b240e9852f02c2193c32a871f0102004464e81410262159c747931f047613e427f87cf0f8e1f3436e8c9b100648ac43681f10e2206b42f488d5191e19c443988630d024c1c0398579126e49120f8c66f077623ca0f2c8d10ad9020632b80e7159208640f28c9b0a3202dc0f8823b2f96386404041f198d204c498f87cf0ec214bc870804b2bde31e20f2c0b70cae039c564813f043231a429781310e3607943d98b5e83cb058410c865709f257bc04088eb0cf5058610c865701ce1ae435d86ab0d6e1aa40f88ac90a5e316464d8c6905e2082464e8565020a04c47ff871b03ca1f3c3bd87610f8a08340b095ef18f2087602580c0841b0bc409e944d256e4fec11d806d0746047c20142098432195c0f88c6901ce2b243558c5905e21aa464d852f09fe3a3a0f8c2090f721f1c35586bb0432195c07385650c96083409881f125d508261048219849e02fa104c6a90d561aec34e865701ce041410681f11ffe08241418b2a841b0414358420981e62baa0f8c2ed05f62baa0f4c2fd16bd079656482d718b1072e2448ed0801f1774007408b8516022a0e1c1d1073d07062c1941281ff1bd407f41bf82a63c720dcd361002106d62448f8281b3036400841998cda0aca0c9c501002102ae2b180aa830b12241324181984200420bac489235105960a684d882af0534abb4155829a484202fc14d00bd054e26b8010829b4df4008414b89820042012c025068d051e0f881b4828b0c5c0c9405980b24f1a099c2672a09044617b845081ff1c040c240e989720e3a06fd0152845034e2dd8560815b0f3428840ab8ade0de202dd72101ba0e4490440578d024d7c6a3404d84e60042022c07502224dcc06e403981ba46f48a1845311dd004e0ea81d108c9004600a848900221c040098059008a1aac2f2805704aa23248398f5f03ee1aa40d1835713360ae46d0401180ae01642ee80130bca4f9c244804504aa016c01c871f0d96082401c801100ae01642ee85e50912011412a871f00264f9c02d93f9034613541c585ac802301340088038812b0054345401181be01642f296d50d961be400985dd00ae01149fc848904aa068c0fb84170c3a368404a843301560044059971a81570164244804504aa015c0fb86cb034605344cd40958aea49d44918fd506e6054c74d404d80721b2c02b80590bba004c2f293e70912011412a805b27f20a9c0fb804d012a203431d8fd506e6233204ac05700b2177400985e527ce1224022825500b64fe438f95ad034619f2026c05700b2177400985e527ce1224022825500b6005c074804d253100e602b80590bba004c2f293e70912011412a805b034638ac36d804500ae0c4424482550c0601642f285dd008a015c00993e70912095402d948d002601149fc8489007251d202dc6c30d6e26c45c6404580ae016400f8057061a49ac0d980590912418c39297390bca068c00986db1a7e082435496e9008a105c2ff84292e35011602c85e50346015c186926b0366004c3928d3f2dd2090460f85dd03624fa483186db0d521a940df81cd2e724f9c13f82a7176651e49588499002e0f2cae885390342034c0cc8045043a1b240968f0c808b12242e780451675015e02c801300b6122412a80090156015c2f2836f1192180c23682d10a660cc202dc059002617742f2800901560dbc2ba809500ae016c32784d480b7016400980090bba02542f280ab06de23241b887251d02015c23e81a3081a533c20897390aea12149f383750db618f41948e610396055c005805b2b8502ae009805909120024a08825504321c9483780590026051404ac009079a12241b2814b0969009e0f297fe802701642f2802700261b442ee80ac804f004c0138057061a0c1c24485688027009c02c8489012a133c02b85990412009c02c81550912025426780570b323c940d1841b0de6179420c81f7015603fc2b58d3f06f61c9400880131d1609546d0953f060a336c345832e81ff016401381550346122404a84cf00ae166420d80ab1e4a04cc00a924b1b061a6428940ab87d246fa04ac0590bca177427a948c8073173c2ac853b0d164f4c30240278302122402c81a30bba179400481b901fe08246c284d3228e0054013803921ae0e2c9e6952c807306042448059034617742f280090372))) (q (ReplayFast.packedGroup 6 0x34b472d869480df020403780e7056e0234053807101ca0ad43278655005a234446e80e711aa1b4c27c80f101c62b72078c541107a467c07880e315bd03c6494958f2f6a2ac2072c0e7022d01c604082ff005a029c04680e7056e015c07b806f0c9e195446885e909f218fc33f80e501e2150441d881100e211c2078c081014e0bfc36982b501c62dd2072c64f0caa235436982b51682038ea8c8128814f023407382b70102015c07b806f0c9e195401688d111aa23742f484f90c7e19fc07182fb05fe0bd40728541107620dc40b88110ff6208c15a847108de10740388c1d18062fdc60985fb1c220e8c1ad935b27ca30642e68c1680e3027c2a0883d233e20dc91588752ffe379c03880750c2a029c0cf40e58caa193c01688dd11a2020431f80e700ae13e42f488d500de023407182fb056e03dc36986572cc238c460d80e50c861d643ad922b244608cc0b482051fe90396040863f01ce015c27c802d0caa193c46e88d511a201bc04680e305f6195c71880f7020a01d46a0851d048e25ec0728d5b23b2131c54d40e58a3a35840b6805681c70adc06a80f70a8220ec41b883d10221fec8cf8471057a2bdc5808aab0706524ca19958f07a10236040806f0c9e195401688d111aa23742f484f900ae195c073863f011a038c15e81a481c70adc07b82fb01fa098419183b106961c642a082b5014620ec41b81c51cc620443fd835b08de102420e83a326b64f940928098811b02043278655005a2374073808d019a0bfc1d6408d81ce0adc040806f0cae193c32a802d11a223542f484f901ca03c418b82f5032e0ffc0b1808d0a82028c38c82c91086398c75d842d06b6038cb33818e81e3064417f843a81cb039c040806f0c9e195401688d50d721b3c36984f901ca08142e2896b01e2023615b83ff011a058a078c2ff0cae49ac31181b10331039635c86d30c9e195c07282e324c609bc0d78982818749ac92281af127d0206037864f0caa00b446888d511ba1b4c27c865701ce02040f18ad1154a2b1c0eb80c3159e148428c83a7159a4efc1d28abf031a544c025820515864a0407240c38cae039c0f1958f022d0206037865701ce04143278655005a234446a88dd0bd21c1c36784f900ae18fc07a81cf0186090c12683c10636028c040847f0a821c6441d8837101e398c40b88110ff6208c1a0835b08de102420e83a32c1207ac28e80a92bba17340868497091d020612685210a3207ac88d80810151030e0e7805701ea01bc3278655005a235446e84f90cae0504290851901e2027c0618c91190204fc03a92d72159030e32b86550c9e00b446e88d50a42015c07a851901e223440a3809f0636073c38386b90da613e4073863f02ba321c0c584770185062e09f81cf01ea1d743ac881710221fec41183d708de38442e6810d083a0d6c24b8c8482bb157c0e187590eb648ac9119245215a081409b813d05ce316a0a3cc951916157c6554141839e015c07a806f0c9e195401688d109f2195c0a08caf0a8220e441e9223233e47a40cf412b8256465a0a0c6550c9e00b446e8657039e015c03788d50da613e40a38c9317e22d9417b807318ba4e240a08758828f073c07a85410e3217d44218659025601cc0ae83cf167d050691587fb1026208c9228e11040a0d6ca6d82e101ca32a49f285cd194503c65f78be90abe2f9a06ac2bd15fd02061d2901e80df1264bbf802d8d721b4c01687a70e3e1c4433780570cae039c037899101aa0bfc49a406f80de147432b80e70da600b4082871f0d72195424889a50c9e03c41468281010103c6248894308ee3a5a037c6d30d7200b493581cd0e3e195c0738105049e1e9c32a87110cde12444d284f900ae193cabd806f01e226440a0814719520e6cb2e8ca2828f051c0bf813f083e123c65280f52bf905fe0548cab01ea058603987190cb1051e08280f5205d050655e8acb159a2b3c7ac854081e30a3414082ff01020356258944680df195c07386d3005a041438f86b90f4e1c443378491134a193c32a806f051a0a0449a808192fe3fe2037d57b0cae039c02b810516c63e6449a965d16c100b635c871f0e2219bc36980810caa23cc32b89a50c9e03942e596f52af601bc016849100ae039c2708c4901aa0bf45aa40d598da38dc24f965c8103195c0738a9080df195c22f402d81ce0be432a86b90e3e1c44479866f134a1b4c02b864f0cae039c54880e5040a172c10796f5005a0bfc270402d822e2d14985845b005a2db45ca8b97013e046c09f83dd068a2094ba6405782c21c7c02b89a50432195c01d40578432193c32a80e70e3e237446a868100de13e406a808105122be46a3809f01e21d643fd805706b60504698835d1aa2131461641418c9e195446881310432020414488dd1a8e235406a80e715f201bc27c8681013e03c43ac87fb260e0e8c02b835b0cae00240b097cb080208eca9e85051aa503c610c82890386379c11d97cb1a61020615e808081ab195c32a864f11ba00240b0871f00de13e436e88d10e0e031406a82eb2d221264bc440d58c9e19544688131018a1c6403784f904322354340865711ba0024073828925a6351c3aa93071c220e8c1ad917f080238dc06a8d3080df0864327865511aa2344098868111ba17a4073867f028205fc03790d5018a4ba4322875512721ebca7c9077261e) (q (ReplayFast.packedGroup 6 0x545c780c9074e024c0af40558be2027c18d81df2a7202c4ac790432e62009c41b8843008e0124915924510ea16d402880c100aa01d43a840c1885a0f5ca5e810f0f1d01d604f813d027217e2022c04501c231bc03a80ef295a030203ac0e100ea31ba060c0c109ce02dc63880c506b6384440287630ffa488c00a8ac11c6e47a45ac40c581c603145bf8c6881c7038463780c5093231a424f8e9918d5038606284b118d1031606084e7016e31c400a8ac118d2031463785090142038c07040c581ce03bc03ac0b718e2011463480c1080e002427380752ece047c29080f301ba0fec261844d0746525c635407598d2139c00a8ac10182101c05b8c65018a01d428685191c6e04140498f7481cf011426480151c6e0414812404598c631a400a8ac1018202dc63884e700ae03bc2d2804529fe31ba022c4e701ce318c02b80ef018202dc63887130b4a01b402284070012028408f852108060e8c19f40e781e2039c02280f3802a148471b850e81e303c46318c69002a139c05b8c7108ce015c07785a5020a40a2078c0e7008a047c06e40e798d2005456084e7016e31c406080a118de1c64284907c808b318c63480151582139c0228c6481c31c6483e40c198ce030407080e5046a13249ae8c6b18d238dc08284cc81cb00b4038869681c3139c02b8c62818302dc63884e701de1c4c0708c6318a2075c02584bf27f22d64635811501ca50bc0608771111204d445f845718d10306273919f018201cc00a8ac081cb139c02588191026467c41b80c129e601cc637937d1581038e0398b5881c302dc6338c5104aa035640a8603016a08fc8e296df0ad213c4034933f003a07ec2ba82712a09031e05b8254818b139c6368c7118ca319c39887fb106e37cc63788050ec64df40e18ac0817f015c07740bd816e067a053c0930341015e04c80bd014e0dfc03882bd00ad02f600a802d017a02fc062824b018e418c29090a0818f024c0d08339074e01cc5b840c5802a013c18986ab003200b438f80c4817f0054027802d0e3e09fc18986ab134a02fc062c52108da1b5a05fc27f0126068419c8b8a817b00b4aa840a78a7a0dfc046c08d013300b434b408d805a592202bc07100ae03cc02584990022013c175802d06be13e405e8073173101161a1804480ff00b438f89470475015e00a8117002a01c406a871f002200b4038827f002a3d0427c90d50932013c17590e315e606942a0883b107a1dbc8cf80570096228409a40718932013c175801500de01c403f808d15825a44567408d8e3e004401680151e8213e486a804f05d602348b8897a811b1504493883d09ce467c0399213086901fe038806f002a1264008804f005a093c181835f09f2090403f8bf1159e11fc62e9377195d01fe02782eb005a1c7c04081d500fe150427b83c1106e344410387b908ee4d144a380a88103078c568958f154901fe039930f1a22317a038c06f09320054008804f05d62d9497f8117009e0bac016824f0606067c5ab835f0e3204f427c8f99112d01be1f8801b8932004402782eb00360c34188806f00e201ac27c8645016e04c40629691261e2be2038c01b00de013c1838311061a131c24c801105d600b438f9171018e01acaa88f010cbe13e403889471762020403f802d0e3e06846508d5909650206011808115ba2bb459b85a1166502062a0969110762bec2b88afc80ff008c039860f0a82249c41d81210ae20262038c01100d613e4037804f06220c3424c82eb012606842de85f7074e249c03980c880df02dc0278311022e0c1c186849900220bac016917100d613e48b2819f0046048c2a087191072210c91187d1064e2dec07a929a80d700b41af401b8e3e00b400d86930cbe00441af84f9049e02fc027830f064a1264120806f00d62b3c23f8933195e2d949bb8bf080d7131c24c81db0a8201ac41e919f1072488c2478acb23d22d82035c49903b6150441d8817005a1c7c0bd8019128e2b340bf8b628037131c24c804f05d600b400a917100d6015c01d802312f61504b48883b1072139c6358ac11882205c9118669023611e400d816f02d610746368075026e5e1c5c5406b802200b427c835e80af13a4b488e36809f00b438f82451e02054c3264037951a0e9a016c6570caa07f40168057001a00dc019804f0cde1a34a538d1a809f01ac368802f006e00b4202804e80df3e64aaf839b0afe563c85b404f80d606b41df86d1005e00cc01b800b005a195c073912507aa0e9c546804f1de501ae0178033006e003432786550cae01ac346806f02fa2374004406f8e3e00b432a864f0016003401b8033005e01ac3468eeb0b22015c073867f0dba1aa4220852d00de01fc73383d50f220e9c7b5896480df00b401b802f080901ae01680570cae039c38f80e10dba4ad42258fdd1f3e10141d3402d8c9e19540f2802d0da6195c073806b020a3ffcaaf806f025e3c6a037c0e70cae015c369802d020a3ffc2bf86b90c9e19548608491099223541cd806f216d01ae01686b90da6195c073807109220e4c0354071805a1b3c369864f0caa195c07388dd11aa04140358fff2abe01c4290851909da0d4418c407180ae039c32b90b70afe0e6c256806fab1e3e62016c64f0caa00b432b80e7020a020402b80f700de1edc29088dd0e0e1b3c12983510d6a0af415a81831986) (ReplayFast.packedGroup 6 0x1b4c9be80930f4e007c9608ce0803f00b404980c7238a4b041d3807505fa0b0c090825107f2513c6c9400d81c24df4049800b09f2034c00f925105d60c1c186800d0072045c0d085e10672178c10b843b01ea0b0c94e84470eee1dcc4ca8817104617340ff40398c96024c0e381a100f20ce40d280cd125a05ea006d37d0c960e9c11d8075001a2654547803900c6049c11580cb01224baca74888a80c7015c03980671a1e3b3201cc0b900ae2e7a00fc01f00161b0402786a50d561a9c37f80e126fa024c27c80d30e461e9c006890d03f248647298062801b003411d401f80161b0402786ab0dfe03849be809309f2034c391801f085254bc733921904761e9c006401f854e1c3402786ab007243fc0ec8087180a46f4578830b0d0a4a5a006c3a701ea01d47d882c302420944aff80c080171c8c2a881b12d7e1e5407080d326fa024c005848d0986003444794b3018e007c329865b11aa390c2418711077e1aac7d88086803f08ec00686df0dae381c7218e9118c203fc5ec400dadd60d4c19b927d1c0e00347eb400bad7e01ac26887950e4615440d980f900d603849be8093035e5afc069800b24fa381c00f82090c22068200fc20917b1002e5d380930ca6196cabd800b04760e9c03a801f02420fe46d28d190e36140c067400b911e46ac1cb80c7048e002ca1d88d5138a03c207cc06b01c24df4049879501a653240d083f92582007a070c11f0a4203661fd840526fa0d9a069c00f0eda0a8c43540b7a7b20f8a034c0f9225d01665f882b517f9014e38780ee809b048c039815a807f40b40de8687207500e639297390f4e0162018c0691df9007e1618074801f0044004c00f0f4e00c40c9804d0b0a1b3c36186b7018e15440d98009003e072a004c5850012180c0cd4031806209ec008403181b2004400787a7006200e4721804f03b100e60188011001e1e9c0049411018d00c6008800f0f4e031c3918031238a10342df80390a3606e40da40398a6a071a018c0110e46013c0048e5b01a6004439187a70b1206d401893f50a42007c0d982471a7d003e0c080c7001e054c01c91c501aa0a4c0d0814d0d1500e606c8009001e054c0638039007e02dc0d18052816f052c063839d03ee0534045c5ab27ae0652029c3fd0b7e0684004814d060e179441781330d1500fe0a983d300ea0684161814d07f100e60a583cd07a603841f980b71f7d003e368803f0062031c00880d90072003c02089950b2d003e0638031007e03640a6803905d6173ca0881f1001e0f3430580a6801f031ca088009006200fc06c801100720764243800f19a500e60088e43008211f44ca8039045900fe81080108063004401f8174800b022c486803100a65a6c2c58005006200542a681fc83935ce46ac408b882e022c816812d1e99022e48683f500623edc20b969b0b1e09fc12196d12b5a1d5c1bf81c9049e094c045915484a718842bd825308d21b2412f8fee84a73e1482e424fa12e11a47fb41c98392022c1278ff7025a3c52127ce790c421a14324408ba29e40a484c808b20bd090e99d890c83fb0fac1fa8fb726764ec498e86530b3a03c2045c2ab01150556823847e806f148401b40c583ba14ec570930f0ab102de35f8492815f08bc063406980d2014400b852707de147405b86d30d9e00b415280af2a2e41a408b88b509aa510a057c051054a0a74329865b002e1ae436283b707562e34715890b292207dc05740698d8a1ae405b801700a20f9c034890b073901a65c685c3005a0e7489983a080a31b4c36280170a3a014401692fd0b1a03140fe840d2a05014600b83e71c86149c1f780b70da61b3c1ce802d0b1a197431884d5203635fc0718f8b21822df408b82f516b5005e36286d304960554049824b005a014497e86c50da6055426f86b90d9e005c1e3890d018a090c9038e430c0e0682014c3a7047603e463a4017802e01a49fb880b2a2a41a401481a080a31b14369824b02aa024c329865b0d8a1b4c125815509be1ae436782a500a2093c834405183420a74014c02920d6045a014c90d01ba00a41ef8581047642ac7f985b52e260144818885b2366503480082c7010d093e8e5890b24dd092e05b80150a5102de01685190a4202dc97e83c9001651aa05bc5210a321ae4362865b0ca602dc5c6890b00c502de14e8a950a421464a6486d32512031c0e382110789020605b808081ab02dc06a4247816e1aba122c0b70ce5090e05b845c832702dc0c94131816e04c211ac0b70731083e05b84a0841b02dc3384209816e198a0fdc0b70c6907c605b862483d302dc2e341e5816e2b5a0eec0b728e9074e05b9774838f02dc2b441c3816e57520d6c0b719f1067e05b94ae833302dc5684197816e317a0c7c0b715dd063605b8d2a831702dc5f94185816e37420bfc0b7167105f605b824282f702dc0cb416f816e35aa0b5c0b7195d05a605b8c3e82b702dc0ad4151816e0542093c0b7024d057605b8c0c828f02dc61d4141816e2ae209cc0b7164904de05b8ade825f02dc5ff4129816e3762092c0b71bb5048e05b8b3c824302dc6d5411b816e322a087c0b7195503ce05b819f176a2d2405c88f500a903c64648e8281cf231c15640e3809e1634071829d2511038e929865c81c3054c0c240c9a3760cf2037c27f00de0262062c04f051d030638d90e680eb)))) (q (q (ReplayFast.packedGroup 6 0x8f41dc85a720d100a600b804f12e1006600b804f12e2005c02780ef003212a49fc8019002e013c077800d261220ec3b781db091e045409a80150afd006600b804f01de001c006843104463c6a003c017009e25c400b800709f200449d8931d001a013c077801900520b0c0224029848250f41e04019809e03bcab7958f10861f4400c82412e72395455284ff17dd006602780451d0e00542524007802e013c003800d0052077c38c92cf276603bc00c8be50482050a003c00d00524b3c0ef87192766001c00b804f006237744b44031801a00a4967801703be1c649d997ef0bde013c0188be904820212018c00d0052077c38c92cf276600c486c801122a2452c2938057154a1a0403990b70cb1015e7a59411238a0e5c1f780dd034222bc8304031802e00c401bc04f01dd00c600680290d124362014c017001a013c0778075001a005c02780ef002244142f485ef0be209341e080b522a200c48df4007800e00540564007801a001c00b804f01de01d40068007220a54cc2f785f1107209341e087f9016d006625c810a800f1c640ef92cf2fde436403b91a3107620dc41c884327661bbc37685ef0bda17ac83e87b910461e743fc81a70352026c04e804907c60f9419a83910afa00dc01484db076640643fb873d00321e0c12d876b000e2122014c33500520ecc80c91b90e7a1f543c18427069100de0f98228805310ac3ea8349084a108c92340078afa0e4419a8029003208a40f982c7000e00dc1d987f32372219c3ea81c1191a035a01bc4db085621e40e040298fee22041d981c109b500663cc820b0451005e00680290e3200640ac801706560bac0088303006e015c03184f7027a01fc0f583b500a2221c22789470a3a01e4a67814f0bbe085403697950a5d01fe00b830300c613dc014801902b2003430d84fc80f30034008805101de01d6257852e80c7015c014801905d60034008930f0a16142403f80ef097a018c006801905d600a498785092b1e1a0202bc01706060034014871900320bac03a82eb09ee02a409e86a32eb620dc3dc9381007100de00b830300520064175800d00ae090401b4075a61e14249a7403780ea00dc12640758e3201d4039930f014250cc27f875918b604445f7407589ee02a41e0975b0146044441b4057802e0c0c00c832b0022015c036807300f2145412684f700a2251c28e8063078207a4ac883a3276d015e00b830300320bac02b824d09ee018c1e080a30222081c3cd822480af0034014801905d64c3c2848057107a467ca198c8e80af003400c82eb00524c3c28580110a1201fc07780170606586c12080370d121a3a01bcc5726ee2fa2014c019001a005c1208029031500d61da8887128e1474a67814f0ca2529a014c17d013e056412281d527121d641818111032d006600c80172e72066200cc017006e005cb9c801705d60c0c55f801900522b3200cc01706062afc02b803508ee4d9c00c40358d52005c01a832b00220ed44a3851d00a213bc2ef83fa80c7090400b4057802e00340ef8036807309041e04035802e00d401bd73903c500d601a8037158e00340cc85ef03be1c6405087a5074e005c19580110072014601689468073005c00680390482020201cc0ef001a12bc5644037ae72005a01ac0172e72005c18182eb03322b3455f80298ffe00661208aa4802f0bac00680450e3a4ff43e7883f0ec2005418992e9002e0064316975b015232c46484019801a011497484f927fa1f3c401932107460064284852f00e6083200cc1e303324c1c563401785d60034022801525d213e49fe87cf107e0c4c00b93230031005e00680450e3a18b4bad85091935003600b800d08fe5ce456781d116ca0554192816b27124d9c3ac8c5d1266007e91586ab0185005e4bd8b65003e01140b5871b08fe005c4978015159d005e063847f0142005a00fc04508fe31ec16180be802f0354649400d84822fc2005c325018d0026005811f0a42002406c400b921a4df40058009001a154c00b801f0126041423090e9020a11841d08038803f005c006800b26fa0414230823a802f002c00696bf0aa6002401680510d660c82006c00b26fa041401b800d0012243406e801708aa029a00bc90d001a002401a801f2432005c447401f8052007c005937d296e5e0488f96991e46102a01ac90d00164df40828037001a0024049803501b900a601b800d068600a406e40378d664df42f081a0803f0034004800b26fa132401b801f012600e610c81050072015c2bf8182807304142078182803f00dc005937d020a0024016886b098a0034049801e806f132487f401f911e48642a4801f0d7a26bc2b78646803f3de422a80dc801b00342a481ed039a4df41d38009001608ec00f802d2bde1234b08886b0c4e1aac02b8d0b082a31d200fc00b001a07b44b4400d8e46154428c800900164df401b800d0986132400f896926fa041481683a7039e08ec7a887a705d616dc12080390236321c0f58c550ffe2f9a01cc641050a36948758d18803f0034264800b0e46154436987a712d10036005937d020a0e9c0e787230aa200dc28c800d098a007c6028029866e1a5200fcc75058235e2006c23b074e43fc6028c751ae635c400682bd269a26bc38680751a1606ecb87400d847600a46b9816d1ae1002e00780e10016034c006824b005a) (q (ReplayFast.packedGroup 6 0xcc150808913450106001822f218a3c6c0d080450082017a022cf1b000643140d0803706fe08bc2bc804100ca22bc0228f112a023c5a032c0410006068482583df24010106b4d80031e360684027812d00821a2a02fc00f20a101067ff803d914609f410883a8805f00bc27c85fd0c02003c0049059007a16340fc927105d613942ad84a5261e083a01ec6010bfa416411c88d5007a314437c800f2b6e037c1898ee6807b002430085fd20b200bc27c82390df2003c0998b8d1dce0bac062402f801e381c2fe86010b1a037c46a864f02e5000e01780150126169c01b803900820014007839d07f600f40458f7b0482000a020c01506cd00f601b84c30116148c2b985770b724f5c6d04039882e378a01bc01f006e010401c9601279900e61208041007a0a54b4d8067007100f61208041006e007c33f803d00be07e41518063012a144a02fc01f0cfe0004b4d838120fe340a020c03d006e492c01e803700be06dcad6804080bf00dc00f8fa3001e41241118513082e00bc01e819d000207e402f83571e65017e10f86870d0a017c8444063914609241089504807300e401ec2410079016e1868000807b007c33f833a806f0024018d487003f56b4018803d006e580400f80c7005e554400a8194807b00f4925803d1c86018c01880c700ea08e40368037003e00f400781c7180a0b1416982db00b6400424880d1247646f4bb587b110f2445c31b80dc80c701d40368037007a003c7aa8e5b00c6016c00082a300ca037203ac039007901b601b801f0542003c964806a806300dc00f803d0e560ca4018806d1bde54040198f010312390c7da89b680db00c400f872b00120322018d5ad003e00b4018405b980a0a0c8004039801e025c02d803900af08840d04031803e00dc39586930cd606247808697065200f41208057000200c42ab908b1f6a2b4c16c936302f2003c034902d20260a147b482211fe101a614891de80af007c01b832911510106007832f203a088c1c68f5a806b472401a4037809e007e0348041003e00f4004803709aa35fc860804b01d60bbc2214037807a01a400f8057006e012c2ad4037802a00246ff803680af005402b80011bfe012c2ac406980823c6c0078f4b043e088c78681a100bf00542cd4041807a010402f838680c70a541698e1e8083007c063806327f2010483f829500cf0054a85406386b60bac00f803d0356156410e855903ba031c3ac875b0ff61e74708822502e2181202fc00909a9015e17c82ff1605007e120803d0012015cb9c801f063e080c0bb871900c6069c051836b00ce49ac175830d00be0002033c5f1122e09440ea8719035e221c05288b3097613fc41c904324464a3407a82a880c717c438c8063035e0ca445988372456044411993150885018e38c926b05d60c341818001088604f402fc0690551007e01e80092e72017c02b80630b622cec0e89377271234a43ac8303003d018e01e80092e72017c02b958f095a003c0ef87192766151427c8dad1a4614ac9b3405f80ae30f455d871900e63ad202bc12502d25ce40ad809f03be003c02681232ffe1d648cf8111107a06346d684f90976150201ec009011a00f2023c3cd0c12029a022c0c7045e1654100403d9b1a084c0ef80670e3201146c195ad0079011696793b31856090410981df00ce1c6496793b3028500f66c684f909f614246c48b110d52059402f8d1508b2037201cc00f1e9603748aa81f520c100de0628ae1011e14ea01ac2a7000100c679e8384804b0094267402b80121c9418186ab00221b6423a830324d606bc2cd9262805314940004025876a0d94b6d841308664bd446e40199282000200bc57f1889001e28e800900224cac01a40018012001c0008b5e800f001c00081e6801b013c1878116800f009400b801901de00340ea80070a12490c41b882300020044027871f00e200b402896bb004a0c0c5b18b6111162d5a012c01901de013c175800d03aa001c284924310861f449fe80448033006400684af00020f3433f83e100022394473846b001a001c02a8b3e8033005c33f8001287d005e0ac800d0a12001c000846b08ee090403d4007817a000600b8001008a0b0c01b4001800205f400682410316001c0778019023601dc0124019801a001c077800102fa09040c5809f0022006400a8199005220dc41c81112446065c6d684f90a3a043c79481308053256c098402583be4fac9844019ae720912003c017009d000600b804f01de009416180450072000400b804f01de00340129309107a21b441b87fb24560b0c02284bd03b6001c2ea81eb063617c485a8031049a4d7c9d092dd0146325c10285af07ae3fd427b4001802e013c077800d004a4c2441e886d106e1fec915883b102e20fc1618045097a001c2ea81eb0a8e14fc00c85d10ba61c642478619022a198423d803d04820f0418d85f102ce000485a802b0b3e1a74423836102ae1fc49d080a3274e078caee9484804b003400b804f004a0d54b0d883b102e563c00c80ef00960b0c022802908f60d6c1208017009e0d5445b8234805309045f640258032005c02780ef000e17542e9800d08e600a4b0d958f106e20f43fd919f10da012c1618047008a377401880571c2250ccbda813b2a9a0d8c39980252d36412a02bc24117d100c61208017009e004411a8365002a) (ReplayFast.packedGroup 6 0x182036c67f001200b45a7801f00ae1a5a034c01700d219fc01680bd003e003c34b4069802e19fc29e801100ca1c64034801f009e01ac006830d168e13e400084bb0c7101a638c853d00220194035806f013213e40008499000a18e4006406580ca303c0048069181501960ae853700120044605804f005a019417586a92c2213e428f8aa9261e2d0a032c06503f62aa2032c04f05d60024605853700ca2d0a00bc015002e1a040348169157603d4284816116a501a602f80c680c30b04000405f85820004186926b0362250400b853d00220aec02f868100c22a9c09780f50a12058202fc4bd12821c5408b80bd00be14945a18317027a1a04b0d883924461424b4a85f5017604aa032c15d03c2302200bc20300ca1a040008017057e0ec200bc3f7000214f400880691ea20c0c23a83ff05fe005a034c53705e65384b9c83fe80cb080c29e8011018e0c3493581b105760f0c030c2b305ca1b9202fc2bb1681014e47b80f280a30a940004045806e031a01dd10f2c3500ce59684b71675006e00d839d06b60024008800f0932031c01784c70e3e01c4035804f00de00b4780810920a60a1414881870626554411f82d31fed00be05e8b792726176c06a961b2aaa03ea00dc00f00120e5cb4d806f16f24fe445b400f808a005400284990012003c8b8804f00de0bac02f84e112f6074c041803a801f00240028065000a031c0198015008a003c004801b03f20a54031853a8037001403284e4801f00240f780c7005e003c003803512e6006c028800100ca0462028c6ab03ee07e46ff826b04d236d446694c10a6201f48c0401b8036031c24c8052808b00140638015005e1264004802d00360144267800720e6011414e8b8d10ee014e67e81e500a61c64111959f0d422a62022c005005a00249ce4033802a00cc0029501018e000ca478045000a003c00486df03de240c4cc8f5700c241a2022d48f0066031c150810100120c4c022968880a7435406384992b3e2a6467e97d503c90146063802f0d8e0a8c14740078082031a002c00700ae14f4267805900ae14f400380150e4a01dc0298219009e01c41868005009e0c34082804f061a01b48b88e1f00d10016082800f000a024c1e58051087a12ca03bc0570a7a001c01684ce809b048c026818d02d2426c094405380ae14f402940578012014c02b804f00e200b48b88303056a32ea02cc303009d015e029824100ae00b4037917100b1015e02b8053039e001c03b809f00e200b48b882b5046101de10382f700ee1bb42f88145022a061203bc207027a0bdc11983450f52043467787bb055a095c1664057800e005402b8aed0606013c2674057802a05fc0b18241156e4d643d487bb040e1c9400780570baa0e9c029807100a2334459b405782fe058c9ac922b10d21ea43ce82070be2015c4b18b3a80af013c175822680a7001c2674025809e0c7a003c015098e130c012800716764fe415d8adc800f126400a84c70986009402b8007024605ec00e83a709ba09040a040078932005426384c3004a015c15b800704820ffc4a283a7003b0d941dc80ab01663d7c1ce834d069e15d446084370039001e24c8015098e130c0128057110a563c1b2847306fe001c00790612a9a4472003d58f0d02586c41b882306ca17541d38007047a2ad402984fb15524fec25383a3083a5b6a02bc2b70482015ca9c8837245601dc558958f019901de03c958f00ee2aea03cc3ff2742325c1028053032101deac782bb27f22a9a02bc141024604e40bd956f106e48ac9d08c97040a063c029c00f1ea20c0c071402580a6131c24c824127f201fc03d8057010203d403c87191e3e20dc41c922b2446009415a8077000101e60cf8077860201e202bc499098e073c029824127f201fc03d8715010a03d42848895106e20e491592230576009403b8150804b14249fc8241004a01dc1e140258932563c9fc81cf128a0974015802507125f5402b93a0804b14249fc84c3039e131c0128365043608f409f97f31f120002042d3f902621a04ac782bb059d01fe26181cf098e11cc24c82f7027a01fc38a95cf2f2e04c4340842f0476563c167829f02260f6c01282dc80ff020407a850900fd020609886812b1e0aa203fc13d05ee37943b992230f7220e42a186e30e324e040b4407b80fe03d403d8c0f031a563c221407f82621a04ac7827880f71c5428482bb088a01de039865880a7130c263807700a60bac17f82f700024fe44c08079801e01d63558f5100ea49aa03bcdcb27f20aec6744075835e254a029c0f527f2130c263801500a601d46ac8ffe80a701dc186805280ef0c348e34075802a3c6c03a948f273101d678d8241002a4e6400780330852040c06d977120d101b6120913880d3003c034902d050a3da47f882211ff5019600d8065018e00dc24c84cf27f201b4442860480db1c6404a86a080cf40542ce406580ca05bc48481c280cb133c9fc81ac8037006c07e8065057a01c2032c01b01fa0b0c18f401b8036133c9fc8558803701940638037057a006a032c065002a0692032c0c7006e019403384c701d60aec9fc81c480cf133c00d802d04fe45c4271406589320bf4b48405f818e00bc020806500020c4c02f82b5057a1aac0398ad521661292032c0c7001207e4037829500c61a2a02fc55b09c639dc8b84045846e))) (q (ReplayFast.packedGroup 5 0x126a011c07b0001003e000804500f5000e04c8001009a01ec001801b009d000e004804d000216a403495ca8003002403380af00be0174011800100ca005402b8053052e020c073400180ce02bc0118003002200d400d800f002a0104029807300022bc401f9049020e144a011c05f00ce008c01a80af017a176c5bc939327f201b401e927706b654e441b87fb1c2203ec40a919b00fa010a007c067006a02bc0078b79007a003c24c835b005d019e01a801b0101018671d8eec806b002401a403d80ba01c403b805f00da0214470804300fa019c0414035807a011405e80af004622d49c98597006a176ca9c93f91076134c3f5800100c20e0483f91e700ca4b0a030c8b5068201841ad838680c3012c1ca403d80120392016c02d22e1002e13f80608007000c0054001801600f40004037845e00da020c041001500be017800a80eb01d4000404380860002042c8d50015020e96c800a810306fc000407f845e172203ec211001501ee13f93a280f308bca3240779136002a039d72b000101c6451800080df09fc2ad406da8960002034c27f16a9019614e800080c70a6c000405f83f2000202ec1f70001015e32980008037015c00a801a80af052404c80c700120c440fc829500c62de4029c559002e2b82026c00f008900e693589732c8100de5e38052806b01145bc4017802e003c03980390341001e00b800f00e600dc0ac801100e6005c02b803524e21b7c27c804f018e003c076804d000e144c17e816f02c235a2026c05d0aa900d600b800f006a0c340a4403580ae1c9400886d91ea2005c007837f00e6056401a90c51dda09040e4948f0b920474245403580ae004436f84f90e4a1b644b98919009e3d4400b800f00e6056417b832d048206c400582b3006a26042898e170099015e00b800f2a0201cc01bc0391d2d00ae120800a802f005c039802b2c020682015c01700e6074401b800b2712467c41e809f0eb2044400f867f008a49ac0d8815f0056543c14e8d7f055a55bc4c0401780e60114392801f006e00440ac8f51002e25cc36c926b0b9206c4159803509163b543428f8d1fcd00d60e483cb256200d200bc15900e601140088f51006e002c04f81d127121d6408887250636007c19480170126169c4a389ab021a0f5c09f8d0f01d2349200bc01f0cfe1354289400b8012019406380590016017c00b400b8016306c02b806d002e0aec5fe852500c1005e00b8c3c80cb031c02bc06900122d3c034806d001230f40a3806500ae309c2d2801505822adc00082f7061a431202bc06900da002461e806f00ca01a40049739156e0bdc02b806d187a164c860406f861a) (q (ReplayFast.packedGroup 4 0xc00b800f01ca006400d84b10d35006e000872500b601d4011801b003a0724a808f8b00fe1b6200eceed003a0182011c01f02ee110c1bf82f7218a434478d904f0046141a00ec21f00f20eba007c00100b6009400882bb001e08c200bc001000600ac00b80e5003a00a425e84b100322cc2014c001003a005c00c8032803b000400b8011003a563c00c805b02460aec007813680473bb482780630556424200ec0010022006402d8b3b0576003c56e401ba092014470140038002004400180e50532016c007c03900ca1b92001c0e52a36000405e801b01ca00ac001809f001d006e00080e517ba00ac003955d003200049fc8bcf022a19840148b87017a1c4c0eb809f0be20c6c00894b908720d14165805b007201447764003800200ac05e85f10006119418480e5088e076c8984003800200ac0729341002a000405e803b03e6000c47880550032011a00ac0bd175224545ee4007800e00040028030800f000401580e509aa001c4848298800f000407280bd0932027c003800f804e003c00c8338801f02f4b0d88370ff620ec40b803b03e600dc02a8333121e384423d88fb003a2412003c0e517ba2424aad400383ae012c05e85f1000611948988446800702f42f8809f0162244c5ee40018002000c007801b004601bc0048015000e) (ReplayFast.packedGroup 3 0x40038009000a00540014009800e007c1608002800f00240038003001602640038003001a002e0058446801b000424c80bd000e119438c80110006013c035800d00b20bac27c80130876150c09e88392446492410c4007801e000c00380159b2e0e82003c001002a003c01581d7013e02f41bf80030932001c01d90430162009c6cb85b5009240c406e401581320004007867f0056075c04f837f017a000c24c8021043203dc15a80152e6200ec82180b1004e15e418e85b5009240c40018d971fd900560168b74801f0004046802b013e02f400188b5002a02c40258dea800f0b045ee4003801200040158011000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38299 : (runProg 6 (evenMask 217) (s38299,get4 s38299 0) p38299).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1.H4 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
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
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4283 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4287 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4291 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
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
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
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
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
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
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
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
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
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
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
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
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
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
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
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
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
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
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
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
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h12 h28 h40 h76 h82 h84 h86 h88 h92 h104 h106 h126
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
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
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s38299 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3684,Z7123,(R u1 Z4 1)⟩,⟨(R Z940 u20 20),Z4799,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1974 u104 104),Z5441,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u127 Z2850 127),(R Z6026 u68 68),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z277,Z3849,(R (R Z7470 u40 40) u104 104),Z277⟩,⟨(R u28 Z1289 28),Z4895,(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨Z2219,Z5551,Z2219,Z2219⟩,⟨(R u28 Z3080 28),Z6562,(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4287 u86 86) u106 106),Z7758,(R Z506 u76 76)⟩,⟨Z1527,Z5145,Z1527,Z1527⟩,⟨Z2353,(R Z5656 u106 106),Z2353,Z2353⟩,⟨(R u127 Z3254 127),(R (R Z6764 u68 68) u83 83),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z710,Z4560,Z710,Z710⟩,⟨Z1820,(R Z5355 u86 86),Z1820,Z1820⟩,⟨(R u49 Z2547 49),(R Z5771 u106 106),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3462,(R Z6927 u83 83),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3729,Z7146,(R u1 Z36 1)⟩,⟨Z1086,Z4822,Z1086,Z1086⟩,⟨Z2087,Z5464,Z2087,Z2087⟩,⟨(R u49 Z2921 49),Z6100,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z309 15),(R Z3988 u86 86),Z7689,(R u15 Z309 15)⟩,⟨(R u82 Z1331 82),(R Z5085 u86 86),(R u82 Z1331 82),(R u82 Z1331 82)⟩,⟨Z2247,(R Z5570 u106 106),Z2247,Z2247⟩,⟨(R u63 Z3139 63),(R (R Z6634 u40 40) u104 104),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4344 u106 106),(R Z7788 u116 116),(R u79 Z555 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5165 u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u126 Z2388 126),(R Z5690 u106 106),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨(R u127 (R u126 Z3292 126) 127),(R (R Z6836 u68 68) u116 116),(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4632,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),(R Z5374 u86 86),(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,⟨Z2658,Z5805,Z2658,Z2658⟩,⟨Z3531,Z6988,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3763,(R Z7167 u116 116),(R u65 Z127 65)⟩,⟨(R u88 (R u84 Z1213 84) 88),Z4847,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R Z2134 u106 106),Z5510,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2981,Z6316,Z2981,Z2981⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4044,(R (R Z7713 u40 40) u104 104),(R (R Z376 u24 24) u40 40)⟩,⟨(R u28 (R u12 Z1410 12) 28),Z5104,(R u28 (R u12 Z1410 12) 28),(R u28 (R u12 Z1410 12) 28)⟩,⟨Z2263,Z5598,Z2263,Z2263⟩,⟨(R u126 Z3213 126),Z6666,(R u126 Z3213 126),(R u126 Z3213 126)⟩⟩,⟨⟨(R u15 Z630 15),Z4416,(R (R (R Z7820 u40 40) u104 104) u116 116),(R u15 Z630 15)⟩,⟨Z1712,(R Z5314 u86 86),Z1712,Z1712⟩,⟨(R Z2476 u40 40),Z5721,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3335,(R Z6861 u68 68),Z3335,Z3335⟩⟩,⟨⟨(R u79 Z751 79),Z4712,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1913,(R Z5394 u86 86),Z1913,Z1913⟩,⟨(R u113 Z2733 113),(R Z5841 u106 106),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3595,Z7011,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3814,(R (R (R Z7381 u40 40) u83 83) u104 104),(R u65 Z232 65)⟩,⟨Z1260,Z4871,Z1260,Z1260⟩,⟨Z2151,Z5530,Z2151,Z2151⟩,⟨(R u63 Z3024 63),Z6442,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4184,Z7740,(R u65 Z446 65)⟩,⟨Z1494,Z5125,Z1494,Z1494⟩,⟨Z2327,Z5623,Z2327,Z2327⟩,⟨(R u126 Z3229 126),(R (R (R Z6724 u40 40) u68 68) u104 104),(R u126 Z3229 126),(R u126 Z3229 126)⟩⟩,⟨⟨Z689,(R Z4488 u106 106),(R Z7837 u116 116),Z689⟩,⟨Z1788,(R Z5334 u86 86),Z1788,Z1788⟩,⟨(R u113 Z2525 113),Z5743,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3397,(R Z6879 u68 68),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z768 15),Z4765,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1944,Z5418,Z1944,Z1944⟩,⟨Z2791,(R (R Z5967 u68 68) u83 83),Z2791,Z2791⟩,⟨Z3642,(R Z7031 u116 116),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3701,(R (R Z7130 u40 40) u104 104),(R u65 Z19 65)⟩,⟨Z1048,(R Z4806 u106 106),Z1048,Z1048⟩,⟨(R Z2001 u40 40),Z5449,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2860,Z6052,Z2860,Z2860⟩⟩,⟨⟨Z288,Z3862,(R Z7480 u116 116),Z288⟩,⟨Z1295,Z4901,Z1295,Z1295⟩,⟨Z2229,Z5555,Z2229,Z2229⟩,⟨(R u28 Z3091 28),(R (R Z6575 u40 40) u104 104),(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R Z510 u106 106),(R Z4296 u86 86),Z7762,(R Z510 u106 106)⟩,⟨(R u126 Z1536 126),(R Z5150 u106 106),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2361,Z5661,Z2361,Z2361⟩,⟨(R u127 Z3258 127),(R Z6783 u68 68),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z714,Z4576,Z714,Z714⟩,⟨Z1827,(R Z5360 u86 86),Z1827,Z1827⟩,⟨(R u113 (R u82 Z2574 82) 113),Z5781,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨Z3498,(R (R Z6939 u40 40) u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3739,(R (R (R Z7155 u40 40) u104 104) u116 116),(R u1 Z42 1)⟩,⟨(R (R Z1099 u18 18) u24 24),Z4827,(R (R Z1099 u18 18) u24 24),(R (R Z1099 u18 18) u24 24)⟩,⟨Z2096,Z5470,Z2096,Z2096⟩,⟨Z2935,(R (R Z6144 u40 40) u104 104),Z2935,Z2935⟩⟩,⟨⟨(R u79 Z334 79),Z3996,Z7693,(R u79 Z334 79)⟩,⟨Z1341,Z5090,Z1341,Z1341⟩,⟨(R u12 Z2251 12),Z5577,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u127 (R u126 Z3153 126) 127),(R (R Z6639 u40 40) u104 104),(R u127 (R u126 Z3153 126) 127),(R u127 (R u126 Z3153 126) 127)⟩⟩,⟨⟨(R u28 (R u12 Z568 12) 28),Z4360,(R (R Z7797 u40 40) u104 104),(R u28 (R u12 Z568 12) 28)⟩,⟨(R u88 Z1646 88),(R Z5172 u106 106),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R Z2396 u106 106),Z5703,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨(R u127 Z3296 127),(R Z6842 u68 68),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4652 u106 106),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1886,(R Z5378 u86 86),Z1886,Z1886⟩,⟨(R Z2670 u20 20),Z5812,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3538,Z6992,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3769,(R Z7298 u83 83),(R u12 Z152 12)⟩,⟨(R u88 Z1217 88),(R Z4852 u106 106),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2139,Z5515,Z2139,Z2139⟩,⟨Z2989,(R (R Z6324 u40 40) u104 104),Z2989,Z2989⟩⟩,⟨⟨(R u88 Z382 88),Z4132,(R (R Z7717 u40 40) u104 104),(R u88 Z382 88)⟩,⟨Z1455,(R Z5108 u106 106),Z1455,Z1455⟩,⟨Z2285,Z5602,Z2285,Z2285⟩,⟨(R u126 Z3217 126),Z6688,(R u126 Z3217 126),(R u126 Z3217 126)⟩⟩,⟨⟨(R u79 Z647 79),Z4436,(R (R (R Z7824 u40 40) u104 104) u116 116),(R u79 Z647 79)⟩,⟨Z1736,(R Z5318 u86 86),Z1736,Z1736⟩,⟨Z2493,Z5727,Z2493,Z2493⟩,⟨Z3353,(R (R (R (R Z6866 u40 40) u68 68) u104 104) u116 116),Z3353,Z3353⟩⟩,⟨⟨(R u79 Z755 79),Z4753,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1922,(R (R Z5399 u86 86) u106 106),Z1922,Z1922⟩,⟨(R u113 Z2744 113),(R Z5847 u106 106),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3615,(R (R Z7017 u40 40) u104 104),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3826,(R (R Z7437 u40 40) u104 104),(R u65 Z239 65)⟩,⟨Z1267,(R Z4876 u106 106),Z1267,Z1267⟩,⟨Z2155,(R Z5535 u106 106),Z2155,Z2155⟩,⟨(R u63 Z3037 63),(R (R Z6507 u40 40) u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4260 u86 86),Z7744,(R u65 Z452 65)⟩,⟨Z1499,Z5130,Z1499,Z1499⟩,⟨Z2338,(R Z5634 u106 106),Z2338,Z2338⟩,⟨(R u63 Z3235 63),(R Z6729 u68 68),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z693,Z4504,(R Z7843 u116 116),Z693⟩,⟨Z1798,(R Z5338 u86 86),Z1798,Z1798⟩,⟨(R u113 Z2530 113),Z5748,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3418,Z6888,Z3418,Z3418⟩⟩,⟨⟨(R u79 Z792 79),(R Z4786 u86 86),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1956,Z5423,Z1956,Z1956⟩,⟨Z2806,(R Z5979 u68 68),Z2806,Z2806⟩,⟨Z3651,(R Z7035 u116 116),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3710,(R Z7134 u116 116),(R u65 Z24 65)⟩,⟨Z1065,Z4814,Z1065,Z1065⟩,⟨Z2022,Z5454,Z2022,Z2022⟩,⟨(R (R Z2883 u24 24) u40 40),Z6068,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R Z296 u86 86),Z3880,Z7583,(R Z296 u86 86)⟩,⟨(R u28 Z1304 28),(R Z5076 u86 86),(R u28 Z1304 28),(R u28 Z1304 28)⟩,⟨Z2237,Z5561,Z2237,Z2237⟩,⟨(R Z3118 u116 116),Z6608,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u15 (R u12 Z517 12) 15),(R Z4308 u86 86),(R Z7766 u116 116),(R u15 (R u12 Z517 12) 15)⟩,⟨(R u126 Z1545 126),Z5155,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2370,Z5668,Z2370,Z2370⟩,⟨(R u127 Z3263 127),(R (R Z6790 u68 68) u116 116),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z718,(R Z4596 u106 106),Z718,Z718⟩,⟨Z1834,(R Z5365 u86 86),Z1834,Z1834⟩,⟨Z2594,Z5792,Z2594,Z2594⟩,⟨Z3517,Z6960,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3746,Z7159,(R u65 Z68 65)⟩,⟨(R Z1151 u24 24),Z4833,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2108,Z5484,Z2108,Z2108⟩,⟨(R u113 Z2947 113),(R Z6256 u83 83),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z343 79),Z4012,(R (R Z7698 u40 40) u104 104),(R u79 Z343 79)⟩,⟨(R Z1390 u92 92),Z5094,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u12 Z2255 12),Z5582,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u127 Z3164 127),(R (R (R Z6644 u40 40) u104 104) u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u28 (R u12 Z581 12) 28),Z4384,(R (R Z7801 u40 40) u104 104),(R u28 (R u12 Z581 12) 28)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5176 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5710 u106 106),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3317,(R Z6846 u68 68),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z743 79),(R Z4668 u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1896,(R Z5384 u86 86),Z1896,Z1896⟩,⟨Z2700,(R Z5820 u106 106),Z2700,Z2700⟩,⟨Z3553,Z6996,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3793,(R Z7351 u83 83),(R u1 Z200 1)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z4856,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2143,Z5519,Z2143,Z2143⟩,⟨Z2995,(R Z6338 u116 116),Z2995,Z2995⟩⟩,⟨⟨(R u1 Z414 1),Z4152,Z7725,(R u1 Z414 1)⟩,⟨Z1471,Z5112,Z1471,Z1471⟩,⟨(R (R Z2292 u76 76) u106 106),Z5606,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R u126 Z3221 126),Z6712,(R u126 Z3221 126),(R u126 Z3221 126)⟩⟩,⟨⟨(R u79 Z658 79),Z4452,(R (R Z7828 u40 40) u104 104),(R u79 Z658 79)⟩,⟨(R Z1759 u106 106),(R Z5324 u86 86),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R Z2504 u104 104),(R Z5732 u106 106),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3372,(R Z6870 u68 68),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z760 15),Z4757,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1930,(R Z5405 u86 86),Z1930,Z1930⟩,⟨Z2757,Z5857,Z2757,Z2757⟩,⟨Z3619,(R (R Z7021 u40 40) u104 104),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z258,Z3831,(R (R Z7446 u40 40) u104 104),Z258⟩,⟨Z1274,Z4881,Z1274,Z1274⟩,⟨Z2162,Z5539,Z2162,Z2162⟩,⟨(R u127 Z3051 127),Z6540,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z465,(R Z4275 u86 86),(R (R Z7750 u40 40) u104 104),Z465⟩,⟨Z1503,Z5136,Z1503,Z1503⟩,⟨Z2343,Z5640,Z2343,Z2343⟩,⟨(R u63 Z3244 63),(R Z6739 u68 68),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z697,Z4524,(R Z7847 u116 116),Z697⟩,⟨Z1809,(R Z5343 u86 86),Z1809,Z1809⟩,⟨(R u113 Z2535 113),Z5755,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3436,Z6895,Z3436,Z3436⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4790 u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1960,Z5427,Z1960,Z1960⟩,⟨(R u63 Z2815 63),(R Z5992 u68 68),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3665,Z7069,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3721,Z7140,(R u65 Z30 65)⟩,⟨(R (R Z1074 u81 81) u86 86),Z4818,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R Z2028 u104 104),Z5459,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u88 Z2900 88),Z6080,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨Z300,Z3885,(R (R (R Z7615 u40 40) u104 104) u116 116),Z300⟩,⟨Z1321,(R Z5080 u86 86),Z1321,Z1321⟩,⟨Z2242,(R Z5566 u106 106),Z2242,Z2242⟩,⟨(R (R Z3122 u92 92) u116 116),Z6628,(R (R Z3122 u92 92) u116 116),(R (R Z3122 u92 92) u116 116)⟩⟩,⟨⟨(R u15 Z529 15),Z4328,(R (R Z7778 u40 40) u104 104),(R u15 Z529 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5160,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u126 Z2377 126),Z5678,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R u63 Z3272 63),(R Z6830 u68 68),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z722,Z4612,Z722,Z722⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z5369 u86 86),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u113 Z2632 113),(R Z5798 u106 106),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3525,Z6984,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3759,Z7163,(R u1 Z89 1)⟩,⟨(R u88 Z1159 88),Z4838,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2128,(R Z5492 u106 106),Z2128,Z2128⟩,⟨(R u113 Z2956 113),(R Z6280 u83 83),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z353,Z4028,(R (R Z7705 u40 40) u104 104),Z353⟩,⟨(R u28 Z1401 28),Z5099,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2259,(R Z5591 u106 106),Z2259,Z2259⟩,⟨(R u126 Z3209 126),(R (R Z6651 u40 40) u104 104),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u15 Z619 15),Z4408,Z7810,(R u15 Z619 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5187,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5715,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3324,(R Z6851 u68 68),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z747 79),Z4688,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1901,(R Z5388 u86 86),Z1901,Z1901⟩,⟨(R u49 Z2719 49),Z5832,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3589,Z7000,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3800,(R Z7365 u83 83),(R u65 Z221 65)⟩,⟨Z1242,Z4865,Z1242,Z1242⟩,⟨Z2147,(R Z5525 u106 106),Z2147,Z2147⟩,⟨Z3006,Z6410,Z3006,Z3006⟩⟩,⟨⟨(R u65 Z434 65),Z4168,Z7732,(R u65 Z434 65)⟩,⟨Z1481,Z5118,Z1481,Z1481⟩,⟨Z2315,Z5614,Z2315,Z2315⟩,⟨(R u126 Z3225 126),(R Z6718 u68 68),(R u126 Z3225 126),(R u126 Z3225 126)⟩⟩,⟨⟨Z671,Z4472,(R (R Z7832 u40 40) u104 104),Z671⟩,⟨(R Z1763 u106 106),(R Z5329 u86 86),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2511 49),(R Z5736 u106 106),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3392,(R (R Z6875 u68 68) u116 116),Z3392,Z3392⟩⟩,⟨⟨(R u15 (R u12 Z764 12) 15),(R Z4761 u106 106),(R u15 (R u12 Z764 12) 15),(R u15 (R u12 Z764 12) 15)⟩,⟨Z1934,(R Z5410 u86 86),Z1934,Z1934⟩,⟨(R u126 Z2781 126),Z5866,(R u126 Z2781 126),(R u126 Z2781 126)⟩,⟨Z3635,Z7027,Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z267,Z3842,(R Z7458 u116 116),Z267⟩,⟨(R Z1285 u81 81),(R Z4887 u106 106),(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨Z2212,(R Z5544 u106 106),Z2212,Z2212⟩,⟨(R u127 Z3062 127),Z6548,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z478,(R Z4280 u86 86),Z7754,Z478⟩,⟨Z1511,(R Z5141 u106 106),Z1511,Z1511⟩,⟨Z2348,Z5650,Z2348,Z2348⟩,⟨(R u127 Z3250 127),(R Z6744 u68 68),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z705,Z4540,Z705,Z705⟩,⟨Z1814,(R Z5350 u86 86),Z1814,Z1814⟩,⟨(R u49 Z2542 49),Z5759,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3455,Z6900,Z3455,Z3455⟩⟩,⟨⟨(R u84 (R u82 Z905 82) 84),(R Z4794 u86 86),(R u84 (R u82 Z905 82) 84),(R u84 (R u82 Z905 82) 84)⟩,⟨Z1970,Z5435,Z1970,Z1970⟩,⟨(R u127 Z2840 127),(R (R (R Z6004 u40 40) u68 68) u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3672,Z7102,Z3672,Z3672⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3686,Z7126,(R u1 Z9 1)⟩,⟨(R Z941 u20 20),Z4800,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1975,Z5443,Z1975,Z1975⟩,⟨(R u127 Z2852 127),(R Z6028 u68 68),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z282,Z3854,(R (R (R Z7471 u40 40) u104 104) u116 116),Z282⟩,⟨(R u28 Z1291 28),Z4896,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2223,(R Z5552 u106 106),Z2223,Z2223⟩,⟨Z3085,Z6564,Z3085,Z3085⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z4288 u86 86) u106 106),Z7759,(R (R Z507 u76 76) u106 106)⟩,⟨(R u126 Z1530 126),Z5146,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2355,Z5658,Z2355,Z2355⟩,⟨(R u127 Z3255 127),(R (R (R (R Z6772 u40 40) u68 68) u83 83) u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z711,(R Z4564 u106 106),Z711,Z711⟩,⟨Z1821,(R (R Z5356 u86 86) u106 106),Z1821,Z1821⟩,⟨(R u49 Z2549 49),(R Z5772 u106 106),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3464,(R Z6928 u83 83),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3733,(R (R Z7152 u40 40) u104 104),(R u1 Z37 1)⟩,⟨Z1096,Z4823,Z1096,Z1096⟩,⟨Z2089,Z5465,Z2089,Z2089⟩,⟨(R u49 Z2926 49),Z6130,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3992,(R (R Z7690 u40 40) u104 104),(R u15 Z320 15)⟩,⟨(R u82 Z1332 82),(R Z5086 u86 86),(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨Z2248,Z5573,Z2248,Z2248⟩,⟨(R u63 Z3140 63),(R (R Z6635 u40 40) u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4348,Z7789,(R u79 Z556 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5168,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2389,(R Z5691 u106 106),Z2389,Z2389⟩,⟨(R u127 (R u126 Z3293 126) 127),(R Z6837 u68 68),(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4636,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1871,(R (R Z5375 u86 86) u106 106),Z1871,Z1871⟩,⟨Z2659,Z5807,Z2659,Z2659⟩,⟨Z3533,(R Z6989 u116 116),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3764,Z7169,(R u65 Z129 65)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z4849,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2135,Z5511,Z2135,Z2135⟩,⟨(R Z2986 u62 62),Z6320,(R Z2986 u62 62),(R Z2986 u62 62)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4125 u86 86),(R (R Z7714 u40 40) u104 104),(R (R Z377 u24 24) u40 40)⟩,⟨(R u28 (R u12 Z1413 12) 28),Z5105,(R u28 (R u12 Z1413 12) 28),(R u28 (R u12 Z1413 12) 28)⟩,⟨Z2273,Z5599,Z2273,Z2273⟩,⟨(R u126 Z3214 126),Z6668,(R u126 Z3214 126),(R u126 Z3214 126)⟩⟩,⟨⟨(R u15 Z634 15),Z4424,(R (R Z7821 u40 40) u104 104),(R u15 Z634 15)⟩,⟨Z1723,(R Z5315 u86 86),Z1723,Z1723⟩,⟨Z2477,Z5722,Z2477,Z2477⟩,⟨Z3341,(R (R (R Z6863 u40 40) u68 68) u104 104),Z3341,Z3341⟩⟩,⟨⟨(R u79 Z752 79),Z4716,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1918,(R Z5395 u86 86),Z1918,Z1918⟩,⟨(R u113 Z2738 113),(R Z5843 u106 106),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3596,Z7012,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3816,(R (R (R Z7382 u40 40) u83 83) u104 104),(R u65 Z233 65)⟩,⟨Z1262,Z4872,Z1262,Z1262⟩,⟨Z2152,Z5532,Z2152,Z2152⟩,⟨(R u63 Z3025 63),Z6444,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4256 u86 86),(R (R Z7741 u40 40) u104 104),(R u65 Z447 65)⟩,⟨Z1495,Z5127,Z1495,Z1495⟩,⟨Z2328,Z5628,Z2328,Z2328⟩,⟨(R u63 Z3232 63),(R Z6726 u68 68),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z690,Z4492,Z7838,Z690⟩,⟨Z1789,(R Z5335 u86 86),Z1789,Z1789⟩,⟨(R u113 Z2526 113),Z5744,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3399,(R Z6880 u68 68),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z786 79),Z4766,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1948 u40 40),Z5420,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u126 Z2793 126),(R Z5970 u68 68),(R u126 Z2793 126),(R u126 Z2793 126)⟩,⟨Z3644,Z7032,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3703,Z7131,(R u65 Z20 65)⟩,⟨Z1049,Z4810,Z1049,Z1049⟩,⟨(R Z2002 u40 40),Z5450,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2870,Z6058,Z2870,Z2870⟩⟩,⟨⟨Z291,Z3866,Z7481,Z291⟩,⟨Z1298,(R Z5073 u86 86),Z1298,Z1298⟩,⟨Z2231,Z5556,Z2231,Z2231⟩,⟨Z3092,Z6584,Z3092,Z3092⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4300 u86 86),(R Z7763 u116 116),(R (R Z511 u76 76) u106 106)⟩,⟨Z1538,Z5152,Z1538,Z1538⟩,⟨Z2363,Z5663,Z2363,Z2363⟩,⟨(R u127 Z3259 127),(R Z6784 u68 68),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z715,Z4580,Z715,Z715⟩,⟨Z1828,(R Z5361 u86 86),Z1828,Z1828⟩,⟨(R u113 Z2575 113),Z5783,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3500,Z6941,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3741,(R (R Z7156 u40 40) u104 104),(R u1 Z44 1)⟩,⟨(R Z1100 u24 24),Z4829,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2102,Z5471,Z2102,Z2102⟩,⟨(R u113 Z2940 113),Z6146,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z335 79),Z4000,(R Z7694 u116 116),(R u79 Z335 79)⟩,⟨(R u28 Z1343 28),Z5091,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R u12 Z2252 12),Z5578,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R u127 (R u126 Z3154 126) 127),(R (R Z6640 u40 40) u104 104),(R u127 (R u126 Z3154 126) 127),(R u127 (R u126 Z3154 126) 127)⟩⟩,⟨⟨(R u28 (R u12 Z573 12) 28),Z4364,(R (R Z7798 u40 40) u104 104),(R u28 (R u12 Z573 12) 28)⟩,⟨(R u88 Z1647 88),(R Z5173 u106 106),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨Z2401,Z5705,Z2401,Z2401⟩,⟨(R u127 Z3297 127),(R Z6843 u68 68),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z739 15),(R Z4656 u106 106),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1892,(R Z5379 u86 86),Z1892,Z1892⟩,⟨(R Z2671 u20 20),Z5814,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3540,Z6993,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3771,(R Z7343 u83 83),(R u12 Z159 12)⟩,⟨(R u88 Z1218 88),Z4853,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2140,Z5516,Z2140,Z2140⟩,⟨(R Z2990 u62 62),Z6328,(R Z2990 u62 62),(R Z2990 u62 62)⟩⟩,⟨⟨(R u88 Z393 88),Z4140,Z7722,(R u88 Z393 88)⟩,⟨Z1456,Z5109,Z1456,Z1456⟩,⟨(R Z2289 u106 106),Z5603,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u126 Z3218 126),Z6700,(R u126 Z3218 126),(R u126 Z3218 126)⟩⟩,⟨⟨(R u79 Z648 79),Z4440,(R (R Z7825 u40 40) u104 104),(R u79 Z648 79)⟩,⟨Z1737,(R Z5319 u86 86),Z1737,Z1737⟩,⟨(R Z2501 u104 104),Z5728,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3355,(R (R (R Z6867 u40 40) u68 68) u104 104),Z3355,Z3355⟩⟩,⟨⟨(R u79 Z757 79),Z4754,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1923,(R (R Z5400 u86 86) u106 106),Z1923,Z1923⟩,⟨(R u113 Z2745 113),(R Z5848 u106 106),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3616,(R (R Z7018 u40 40) u104 104),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z244,Z3827,Z7439,Z244⟩,⟨Z1268,Z4878,Z1268,Z1268⟩,⟨Z2156,Z5536,Z2156,Z2156⟩,⟨(R u127 Z3045 127),(R (R Z6508 u40 40) u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z455,(R Z4264 u86 86),Z7746,Z455⟩,⟨Z1500,(R Z5131 u106 106),Z1500,Z1500⟩,⟨Z2339,(R Z5635 u106 106),Z2339,Z2339⟩,⟨(R u63 Z3237 63),(R Z6733 u68 68),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z694,Z4508,Z7844,Z694⟩,⟨Z1799,(R Z5340 u86 86),Z1799,Z1799⟩,⟨(R u113 Z2531 113),Z5750,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3420,Z6891,Z3420,Z3420⟩⟩,⟨⟨(R u79 Z793 79),(R Z4787 u86 86),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1957,(R Z5424 u106 106),Z1957,Z1957⟩,⟨(R u63 Z2808 63),(R Z5986 u68 68),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3654,Z7036,Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3716,Z7135,(R u65 Z25 65)⟩,⟨(R (R Z1070 u81 81) u86 86),Z4815,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R Z2024 u104 104),Z5456,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z6074 u40 40) u104 104),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R Z297 u86 86),Z3881,(R (R Z7590 u40 40) u104 104),(R Z297 u86 86)⟩,⟨Z1307,(R Z5077 u86 86),Z1307,Z1307⟩,⟨Z2238,Z5562,Z2238,Z2238⟩,⟨(R (R Z3119 u92 92) u116 116),Z6612,(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z4316,(R Z7767 u116 116),(R u15 (R u12 Z518 12) 15)⟩,⟨(R Z1547 u86 86),Z5157,(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R Z2373 u62 62),Z5669,(R Z2373 u62 62),(R Z2373 u62 62)⟩,⟨(R u63 Z3269 63),(R Z6791 u68 68),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z719,Z4600,Z719,Z719⟩,⟨Z1838,(R (R Z5366 u86 86) u106 106),Z1838,Z1838⟩,⟨(R u49 Z2597 49),Z5794,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3519,(R (R Z6964 u40 40) u104 104),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3747,(R Z7160 u116 116),(R u82 (R u65 Z69 65) 82)⟩,⟨(R Z1153 u24 24),Z4834,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2121,Z5486,Z2121,Z2121⟩,⟨(R u113 Z2952 113),(R Z6264 u83 83),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z344 79),Z4016,(R Z7702 u116 116),(R u79 Z344 79)⟩,⟨(R (R Z1392 u83 83) u92 92),(R Z5095 u106 106),(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨Z2256,Z5584,Z2256,Z2256⟩,⟨(R u127 Z3165 127),(R (R Z6647 u40 40) u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u28 (R u12 Z585 12) 28),Z4392,(R (R Z7802 u40 40) u104 104),(R u28 (R u12 Z585 12) 28)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5179,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5711,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3318,(R Z6847 u68 68),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z744 79),Z4676,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1897,(R Z5385 u86 86),Z1897,Z1897⟩,⟨(R u49 Z2706 49),(R Z5821 u106 106),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3557,Z6997,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3794,(R Z7352 u83 83),(R u1 Z201 1)⟩,⟨(R u88 Z1228 88),Z4857,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2144,Z5521,Z2144,Z2144⟩,⟨(R u126 Z2998 126),Z6342,(R u126 Z2998 126),(R u126 Z2998 126)⟩⟩,⟨⟨(R u1 Z415 1),Z4156,Z7726,(R u1 Z415 1)⟩,⟨Z1478,Z5113,Z1478,Z1478⟩,⟨(R Z2293 u76 76),Z5608,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R u126 Z3222 126),(R Z6713 u68 68),(R u126 Z3222 126),(R u126 Z3222 126)⟩⟩,⟨⟨(R u79 Z659 79),Z4456,(R (R Z7829 u40 40) u104 104),(R u79 Z659 79)⟩,⟨(R Z1760 u106 106),(R Z5325 u86 86),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2505 u104 104),(R Z5733 u106 106),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3375,(R (R Z6871 u68 68) u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z761 15),Z4758,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1931,(R Z5406 u86 86),Z1931,Z1931⟩,⟨Z2766,Z5858,Z2766,Z2766⟩,⟨Z3620,Z7022,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z261,Z3832,Z7448,Z261⟩,⟨Z1280,(R Z4884 u106 106),Z1280,Z1280⟩,⟨Z2189,Z5540,Z2189,Z2189⟩,⟨(R u127 Z3056 127),(R (R Z6542 u40 40) u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u12 Z471 12),(R Z4276 u86 86),(R (R (R Z7751 u40 40) u104 104) u116 116),(R u12 Z471 12)⟩,⟨Z1505,Z5138,Z1505,Z1505⟩,⟨Z2344,Z5643,Z2344,Z2344⟩,⟨(R u63 Z3247 63),(R (R (R Z6741 u40 40) u68 68) u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z702,(R Z4528 u106 106),Z7848,Z702⟩,⟨Z1811,(R (R Z5345 u86 86) u106 106),Z1811,Z1811⟩,⟨(R u113 Z2537 113),Z5756,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3451,Z6896,Z3451,Z3451⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4791 u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1967,Z5428,Z1967,Z1967⟩,⟨(R u63 Z2826 63),(R Z6000 u68 68),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3666,(R (R Z7075 u40 40) u104 104),Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3724,(R Z7142 u116 116),(R u65 Z32 65)⟩,⟨(R Z1075 u81 81),(R Z4819 u106 106),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2029,Z5460,Z2029,Z2029⟩,⟨(R (R Z2906 u104 104) u116 116),Z6084,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u15 Z302 15),Z3922,(R (R Z7617 u40 40) u104 104),(R u15 Z302 15)⟩,⟨(R u82 Z1322 82),(R (R Z5081 u86 86) u106 106),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨Z2243,(R Z5567 u106 106),Z2243,Z2243⟩,⟨(R (R Z3123 u92 92) u116 116),(R (R Z6630 u40 40) u104 104),(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨(R u15 Z531 15),Z4332,(R (R (R Z7779 u40 40) u104 104) u116 116),(R u15 Z531 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5161,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2378,(R Z5680 u106 106),Z2378,Z2378⟩,⟨(R u63 Z3273 63),(R (R (R Z6832 u40 40) u68 68) u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z723,Z4616,Z723,Z723⟩,⟨(R (R Z1866 u68 68) u104 104),(R Z5370 u86 86),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u113 Z2634 113),(R Z5799 u106 106),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3527,(R (R Z6985 u40 40) u104 104),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3760,(R Z7164 u116 116),(R u1 Z91 1)⟩,⟨(R u88 Z1165 88),Z4840,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R Z2130 u106 106),Z5503,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u113 Z2958 113),(R Z6288 u83 83),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z354,Z4032,Z7707,Z354⟩,⟨(R u28 (R u12 Z1404 12) 28),Z5100,(R u28 (R u12 Z1404 12) 28),(R u28 (R u12 Z1404 12) 28)⟩,⟨(R u12 Z2260 12),Z5594,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u126 Z3210 126),(R (R Z6652 u40 40) u104 104),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u15 Z620 15),Z4412,Z7813,(R u15 Z620 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5188,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5717,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3325,(R Z6854 u68 68),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z748 79),Z4696,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1905,(R (R Z5390 u86 86) u106 106),Z1905,Z1905⟩,⟨(R u113 Z2727 113),(R Z5838 u106 106),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3591,(R (R Z7002 u40 40) u104 104),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3810,(R (R (R Z7378 u40 40) u83 83) u104 104),(R u65 Z225 65)⟩,⟨Z1254,Z4866,Z1254,Z1254⟩,⟨Z2148,Z5527,Z2148,Z2148⟩,⟨(R u126 Z3009 126),Z6412,(R u126 Z3009 126),(R u126 Z3009 126)⟩⟩,⟨⟨(R u65 Z437 65),Z4172,Z7733,(R u65 Z437 65)⟩,⟨Z1482,(R Z5120 u106 106),Z1482,Z1482⟩,⟨Z2318,Z5615,Z2318,Z2318⟩,⟨(R u126 Z3226 126),(R Z6720 u68 68),(R u126 Z3226 126),(R u126 Z3226 126)⟩⟩,⟨⟨Z676,Z4476,Z7833,Z676⟩,⟨Z1765,(R Z5330 u86 86),Z1765,Z1765⟩,⟨(R u49 Z2515 49),Z5739,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3393,(R Z6876 u68 68),Z3393,Z3393⟩⟩,⟨⟨(R u15 (R u12 Z765 12) 15),Z4762,(R u15 (R u12 Z765 12) 15),(R u15 (R u12 Z765 12) 15)⟩,⟨Z1941,(R Z5412 u86 86),Z1941,Z1941⟩,⟨Z2782,Z5869,Z2782,Z2782⟩,⟨Z3637,(R Z7028 u116 116),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z270,Z3843,Z7463,Z270⟩,⟨(R Z1286 u81 81),Z4890,(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨Z2214,Z5547,Z2214,Z2214⟩,⟨(R u127 Z3063 127),Z6552,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z484,(R Z4283 u86 86),Z7755,Z484⟩,⟨Z1512,Z5142,Z1512,Z1512⟩,⟨Z2349,Z5653,Z2349,Z2349⟩,⟨(R u127 Z3251 127),(R (R Z6745 u68 68) u116 116),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z706,Z4544,Z706,Z706⟩,⟨Z1815,(R Z5352 u86 86),Z1815,Z1815⟩,⟨(R u49 Z2543 49),(R Z5768 u106 106),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3456,(R Z6917 u83 83),Z3456,Z3456⟩⟩,⟨⟨(R u84 (R u82 Z906 82) 84),(R Z4795 u86 86),(R u84 (R u82 Z906 82) 84),(R u84 (R u82 Z906 82) 84)⟩,⟨(R Z1971 u104 104),(R Z5436 u106 106),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u127 Z2846 127),(R (R Z6018 u68 68) u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3680,Z7105,Z3680,Z3680⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3688,Z7127,(R u1 Z12 1)⟩,⟨Z1023,Z4801,Z1023,Z1023⟩,⟨(R Z1976 u104 104),Z5446,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2855,Z6032,Z2855,Z2855⟩⟩,⟨⟨Z284,Z3860,(R (R Z7472 u40 40) u104 104),Z284⟩,⟨(R u28 Z1292 28),Z4898,(R u28 Z1292 28),(R u28 Z1292 28)⟩,⟨Z2224,Z5553,Z2224,Z2224⟩,⟨(R u28 Z3086 28),Z6566,(R u28 Z3086 28),(R u28 Z3086 28)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4291 u86 86),(R Z7760 u116 116),(R (R Z508 u76 76) u106 106)⟩,⟨Z1532,Z5148,Z1532,Z1532⟩,⟨Z2357,Z5659,Z2357,Z2357⟩,⟨(R u127 Z3256 127),(R (R Z6777 u68 68) u83 83),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z712,Z4568,Z712,Z712⟩,⟨Z1822,(R Z5358 u86 86),Z1822,Z1822⟩,⟨(R u113 Z2572 113),Z5775,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3465,Z6933,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3735,(R (R Z7153 u40 40) u104 104),(R u1 Z39 1)⟩,⟨(R (R Z1097 u18 18) u24 24),Z4824,(R (R Z1097 u18 18) u24 24),(R (R Z1097 u18 18) u24 24)⟩,⟨Z2090,(R Z5466 u106 106),Z2090,Z2090⟩,⟨(R u49 Z2929 49),(R (R Z6142 u40 40) u104 104),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u79 Z328 79),Z3993,Z7691,(R u79 Z328 79)⟩,⟨(R u82 Z1334 82),Z5088,(R u82 Z1334 82),(R u82 Z1334 82)⟩,⟨(R u12 Z2249 12),Z5574,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u127 (R u126 Z3151 126) 127),(R (R Z6636 u40 40) u104 104),(R u127 (R u126 Z3151 126) 127),(R u127 (R u126 Z3151 126) 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4352,(R Z7791 u116 116),(R u79 Z557 79)⟩,⟨Z1606,Z5169,Z1606,Z1606⟩,⟨(R u126 Z2390 126),Z5698,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨(R u127 (R u126 Z3294 126) 127),(R Z6839 u68 68),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4640,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1873,(R Z5376 u86 86),Z1873,Z1873⟩,⟨Z2664,Z5809,Z2664,Z2664⟩,⟨Z3534,Z6990,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),Z3765,(R Z7170 u116 116),(R (R Z139 u68 68) u83 83)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z4850,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2137,Z5512,Z2137,Z2137⟩,⟨(R Z2987 u62 62),(R (R Z6322 u40 40) u104 104),(R Z2987 u62 62),(R Z2987 u62 62)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4127 u86 86),(R (R (R Z7715 u40 40) u104 104) u116 116),(R (R Z378 u24 24) u40 40)⟩,⟨Z1447,Z5106,Z1447,Z1447⟩,⟨Z2274,Z5600,Z2274,Z2274⟩,⟨(R u126 Z3215 126),Z6672,(R u126 Z3215 126),(R u126 Z3215 126)⟩⟩,⟨⟨(R u79 Z645 79),Z4428,(R (R Z7822 u40 40) u104 104),(R u79 Z645 79)⟩,⟨Z1733,(R Z5316 u86 86),Z1733,Z1733⟩,⟨(R Z2478 u40 40),Z5723,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3351,(R (R (R Z6864 u40 40) u68 68) u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z753 79),Z4724,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1919,(R (R Z5397 u86 86) u106 106),Z1919,Z1919⟩,⟨(R u113 Z2739 113),(R Z5844 u106 106),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3613,Z7014,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3817,Z7413,(R u65 Z237 65)⟩,⟨Z1264,Z4873,Z1264,Z1264⟩,⟨Z2153,Z5533,Z2153,Z2153⟩,⟨(R u63 Z3030 63),Z6448,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4257 u86 86),Z7742,(R u65 Z449 65)⟩,⟨Z1496,Z5128,Z1496,Z1496⟩,⟨Z2329,Z5630,Z2329,Z2329⟩,⟨(R u63 Z3233 63),(R Z6727 u68 68),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z691,Z4496,Z7839,Z691⟩,⟨Z1796,(R Z5336 u86 86),Z1796,Z1796⟩,⟨(R u113 Z2527 113),Z5745,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3410,(R (R Z6881 u68 68) u116 116),Z3410,Z3410⟩⟩,⟨⟨(R u79 Z787 79),(R Z4784 u86 86),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1950 u40 40),Z5421,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u126 Z2796 126),(R Z5972 u68 68),(R u126 Z2796 126),(R u126 Z2796 126)⟩,⟨Z3645,Z7033,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3706,Z7132,(R u65 Z21 65)⟩,⟨Z1063,Z4811,Z1063,Z1063⟩,⟨Z2015,Z5451,Z2015,Z2015⟩,⟨(R Z2880 u40 40),Z6060,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R Z294 u86 86),Z3868,Z7488,(R Z294 u86 86)⟩,⟨(R u28 Z1300 28),(R Z5074 u86 86),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2235,Z5557,Z2235,Z2235⟩,⟨Z3100,(R (R Z6603 u40 40) u104 104),Z3100,Z3100⟩⟩,⟨⟨Z512,(R Z4305 u86 86),Z7764,Z512⟩,⟨(R u126 Z1539 126),Z5153,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2366,(R Z5665 u106 106),Z2366,Z2366⟩,⟨(R u127 Z3260 127),(R (R (R Z6786 u40 40) u68 68) u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z716,Z4584,Z716,Z716⟩,⟨Z1832,(R Z5363 u86 86),Z1832,Z1832⟩,⟨(R u113 (R u82 Z2576 82) 113),Z5784,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3501,(R Z6943 u116 116),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3742,(R (R Z7157 u40 40) u104 104),(R u65 Z66 65)⟩,⟨(R (R Z1102 u18 18) u24 24),Z4830,(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨Z2104,Z5482,Z2104,Z2104⟩,⟨(R u113 Z2943 113),(R Z6158 u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z340 79),Z4004,Z7695,(R u79 Z340 79)⟩,⟨(R (R Z1388 u83 83) u92 92),Z5092,(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨Z2253,Z5579,Z2253,Z2253⟩,⟨(R u127 Z3162 127),(R (R (R Z6642 u40 40) u104 104) u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u28 (R u12 Z579 12) 28),Z4372,(R (R Z7799 u40 40) u104 104),(R u28 (R u12 Z579 12) 28)⟩,⟨(R Z1655 u92 92),(R Z5174 u106 106),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5708,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3298 127),(R Z6844 u68 68),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4660 u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1893,(R Z5380 u86 86),Z1893,Z1893⟩,⟨(R Z2672 u20 20),(R Z5818 u106 106),(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3542,(R (R Z6994 u40 40) u104 104),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3773,(R (R (R Z7346 u40 40) u83 83) u104 104),(R Z164 u20 20)⟩,⟨(R u88 (R u84 Z1225 84) 88),Z4854,(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2141,Z5517,Z2141,Z2141⟩,⟨(R Z2991 u62 62),Z6332,(R Z2991 u62 62),(R Z2991 u62 62)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z4144,Z7723,(R (R Z401 u68 68) u104 104)⟩,⟨Z1468,Z5110,Z1468,Z1468⟩,⟨(R (R Z2290 u76 76) u106 106),Z5604,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u126 Z3219 126),(R Z6702 u116 116),(R u126 Z3219 126),(R u126 Z3219 126)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4444 u106 106),(R (R Z7826 u40 40) u104 104),(R u79 Z656 79)⟩,⟨Z1750,(R (R Z5320 u86 86) u106 106),Z1750,Z1750⟩,⟨(R Z2502 u104 104),Z5729,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3357,(R (R (R Z6868 u40 40) u68 68) u104 104),Z3357,Z3357⟩⟩,⟨⟨Z758,Z4755,Z758,Z758⟩,⟨Z1924,(R (R Z5401 u86 86) u106 106),Z1924,Z1924⟩,⟨Z2750,(R Z5850 u106 106),Z2750,Z2750⟩,⟨Z3617,(R (R (R Z7019 u40 40) u104 104) u116 116),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z247,Z3829,Z7443,Z247⟩,⟨Z1271,Z4879,Z1271,Z1271⟩,⟨Z2158,Z5537,Z2158,Z2158⟩,⟨(R u127 Z3049 127),(R Z6522 u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z459,(R Z4268 u86 86),(R (R Z7748 u40 40) u104 104),Z459⟩,⟨Z1501,Z5134,Z1501,Z1501⟩,⟨Z2340,(R Z5636 u106 106),Z2340,Z2340⟩,⟨(R u63 Z3238 63),(R Z6737 u68 68),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z695,Z4516,Z7845,Z695⟩,⟨Z1800,(R Z5341 u86 86),Z1800,Z1800⟩,⟨(R u113 Z2532 113),Z5753,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3432,Z6893,Z3432,Z3432⟩⟩,⟨⟨(R u79 Z794 79),(R Z4788 u86 86),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1958,Z5425,Z1958,Z1958⟩,⟨(R u63 Z2811 63),(R Z5988 u68 68),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3661,(R Z7058 u83 83),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3718,Z7136,(R u65 Z27 65)⟩,⟨(R (R Z1071 u81 81) u86 86),Z4816,(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨(R Z2025 u104 104),(R Z5457 u106 106),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z6075 u40 40) u104 104),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R Z298 u86 86),Z3882,(R (R Z7613 u40 40) u104 104),(R Z298 u86 86)⟩,⟨(R u82 Z1319 82),(R Z5078 u86 86),(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨Z2240,Z5563,Z2240,Z2240⟩,⟨(R Z3120 u92 92),Z6622,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z4320,(R (R Z7776 u40 40) u104 104),(R u15 (R u12 Z519 12) 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5158 u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2374 u62 62),Z5670,(R Z2374 u62 62),(R Z2374 u62 62)⟩,⟨(R u63 Z3270 63),(R (R (R Z6811 u40 40) u68 68) u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z720,Z4604,Z720,Z720⟩,⟨(R Z1840 u40 40),(R Z5367 u86 86),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u49 Z2598 49),(R Z5796 u106 106),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3521,Z6967,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3756,Z7161,(R u65 Z70 65)⟩,⟨(R Z1154 u24 24),Z4835,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2122,(R Z5490 u106 106),Z2122,Z2122⟩,⟨(R u113 Z2953 113),(R (R (R Z6266 u40 40) u83 83) u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z346 79),Z4020,Z7703,(R u79 Z346 79)⟩,⟨(R u28 (R u12 Z1397 12) 28),Z5097,(R u28 (R u12 Z1397 12) 28),(R u28 (R u12 Z1397 12) 28)⟩,⟨(R u12 Z2257 12),Z5587,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R u127 Z3166 127),(R (R Z6648 u40 40) u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u12 Z587 12),(R Z4396 u106 106),Z7804,(R u12 Z587 12)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5180,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5713,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3319,(R (R (R Z6849 u40 40) u68 68) u104 104),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z745 79),Z4680,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1899,(R Z5386 u86 86),Z1899,Z1899⟩,⟨(R u49 Z2707 49),Z5826,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3560,(R Z6998 u116 116),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3797,(R (R (R Z7355 u40 40) u83 83) u104 104),(R u1 Z211 1)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z4859,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2145,Z5523,Z2145,Z2145⟩,⟨(R u126 Z3002 126),Z6348,(R u126 Z3002 126),(R u126 Z3002 126)⟩⟩,⟨⟨(R u1 Z426 1),Z4160,(R Z7730 u116 116),(R u1 Z426 1)⟩,⟨Z1479,Z5116,Z1479,Z1479⟩,⟨(R (R Z2294 u76 76) u106 106),(R Z5610 u106 106),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨(R u126 Z3223 126),(R (R Z6715 u68 68) u83 83),(R u126 Z3223 126),(R u126 Z3223 126)⟩⟩,⟨⟨(R u79 Z660 79),Z4460,(R (R (R Z7830 u40 40) u104 104) u116 116),(R u79 Z660 79)⟩,⟨Z1761,(R Z5327 u86 86),Z1761,Z1761⟩,⟨(R u49 Z2509 49),(R Z5734 u106 106),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3378,(R Z6873 u68 68),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z762 15),Z4759,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1932,(R Z5408 u86 86),Z1932,Z1932⟩,⟨Z2769,Z5860,Z2769,Z2769⟩,⟨Z3632,Z7023,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z262,Z3837,(R Z7450 u116 116),Z262⟩,⟨(R Z1282 u81 81),(R Z4885 u106 106),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨Z2191,Z5542,Z2191,Z2191⟩,⟨(R u127 Z3057 127),(R (R Z6543 u40 40) u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u12 Z472 12),(R Z4277 u86 86),(R (R Z7752 u40 40) u104 104),(R u12 Z472 12)⟩,⟨Z1506,Z5139,Z1506,Z1506⟩,⟨Z2345,Z5647,Z2345,Z2345⟩,⟨(R u127 Z3248 127),(R Z6742 u68 68),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z703,Z4532,(R Z7850 u116 116),Z703⟩,⟨Z1812,(R Z5348 u86 86),Z1812,Z1812⟩,⟨(R u113 (R Z2540 u81 81) 113),Z5757,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3452,Z6897,Z3452,Z3452⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4792 u86 86) u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1968,Z5429,Z1968,Z1968⟩,⟨(R u127 Z2834 127),(R (R (R Z6002 u40 40) u68 68) u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3668,Z7077,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3725,Z7143,(R (R u65 Z34 65) u81 81)⟩,⟨Z1084,Z4820,Z1084,Z1084⟩,⟨Z2083,Z5461,Z2083,Z2083⟩,⟨Z2912,(R Z6090 u116 116),Z2912,Z2912⟩⟩,⟨⟨(R u15 Z305 15),Z3954,Z7625,(R u15 Z305 15)⟩,⟨(R u82 Z1323 82),(R Z5082 u86 86),(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨Z2244,(R Z5568 u106 106),Z2244,Z2244⟩,⟨Z3124,(R (R Z6631 u40 40) u104 104),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z550 79),Z4336,(R (R Z7780 u40 40) u104 104),(R u79 Z550 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5162,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u126 Z2382 126),(R Z5687 u106 106),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨(R u63 Z3274 63),(R Z6834 u68 68),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4624 u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),(R Z5371 u86 86),(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨(R (R Z2645 u83 83) u116 116),(R Z5800 u106 106),(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,⟨Z3528,Z6986,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3761,Z7165,(R u1 Z92 1)⟩,⟨Z1171,(R Z4842 u106 106),Z1171,Z1171⟩,⟨(R Z2131 u106 106),Z5504,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2961,(R Z6292 u83 83),Z2961,Z2961⟩⟩,⟨⟨(R Z374 u24 24),Z4036,Z7710,(R Z374 u24 24)⟩,⟨(R u28 (R u12 Z1406 12) 28),Z5102,(R u28 (R u12 Z1406 12) 28),(R u28 (R u12 Z1406 12) 28)⟩,⟨(R u12 Z2261 12),Z5595,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R u126 Z3211 126),Z6656,(R u126 Z3211 126),(R u126 Z3211 126)⟩⟩,⟨⟨(R u15 Z621 15),Z4413,(R (R Z7818 u40 40) u104 104),(R u15 Z621 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5190,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2454,(R Z5718 u106 106),Z2454,Z2454⟩,⟨Z3326,(R Z6855 u68 68),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z749 79),Z4700,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1906,(R Z5392 u86 86),Z1906,Z1906⟩,⟨(R u113 Z2731 113),(R Z5839 u106 106),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3593,(R Z7006 u116 116),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3811,(R (R (R Z7379 u40 40) u83 83) u104 104),(R u65 Z226 65)⟩,⟨Z1256,(R Z4869 u106 106),Z1256,Z1256⟩,⟨Z2149,Z5528,Z2149,Z2149⟩,⟨(R Z3015 u106 106),Z6420,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u65 Z440 65),Z4176,(R (R Z7734 u40 40) u104 104),(R u65 Z440 65)⟩,⟨Z1490,Z5123,Z1490,Z1490⟩,⟨Z2319,(R Z5618 u106 106),Z2319,Z2319⟩,⟨(R u126 Z3227 126),(R Z6721 u68 68),(R u126 Z3227 126),(R u126 Z3227 126)⟩⟩,⟨⟨Z679,Z4480,Z7835,Z679⟩,⟨Z1770,(R Z5331 u86 86),Z1770,Z1770⟩,⟨(R u49 Z2518 49),Z5740,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3394,(R Z6877 u68 68),Z3394,Z3394⟩⟩,⟨⟨(R u15 Z766 15),Z4763,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1942,(R Z5413 u86 86),Z1942,Z1942⟩,⟨(R u126 Z2787 126),(R Z5954 u68 68),(R u126 Z2787 126),(R u126 Z2787 126)⟩,⟨Z3639,Z7029,Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z272,Z3847,(R (R Z7468 u40 40) u104 104),Z272⟩,⟨(R Z1287 u81 81),Z4891,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2217,Z5548,Z2217,Z2217⟩,⟨Z3068,Z6556,Z3068,Z3068⟩⟩,⟨⟨Z491,(R Z4284 u86 86),(R Z7756 u116 116),Z491⟩,⟨Z1514,Z5143,Z1514,Z1514⟩,⟨Z2350,Z5654,Z2350,Z2350⟩,⟨(R u127 Z3252 127),(R Z6746 u68 68),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z708,Z4548,Z708,Z708⟩,⟨Z1817,(R Z5353 u86 86),Z1817,Z1817⟩,⟨(R u49 Z2544 49),(R Z5769 u106 106),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3458,(R Z6921 u83 83),Z3458,Z3458⟩⟩,⟨⟨(R (R u82 (R Z915 u81 81) 82) u86 86),(R Z4796 u86 86),(R (R u82 (R Z915 u81 81) 82) u86 86),(R (R u82 (R Z915 u81 81) 82) u86 86)⟩,⟨(R Z1972 u104 104),Z5439,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u127 Z2847 127),(R Z6022 u68 68),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3682,Z7118,Z3682,Z3682⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3697,Z7128,(R u1 Z18 1)⟩,⟨Z1025,Z4802,Z1025,Z1025⟩,⟨Z1977,(R Z5447 u106 106),Z1977,Z1977⟩,⟨Z2859,(R Z6040 u83 83),Z2859,Z2859⟩⟩,⟨⟨Z286,Z3861,Z7479,Z286⟩,⟨Z1294,Z4899,Z1294,Z1294⟩,⟨Z2225,Z5554,Z2225,Z2225⟩,⟨(R u28 Z3087 28),Z6568,(R u28 Z3087 28),(R u28 Z3087 28)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4292 u86 86),Z7761,(R (R Z509 u76 76) u106 106)⟩,⟨(R u126 Z1533 126),Z5149,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2359,Z5660,Z2359,Z2359⟩,⟨(R u127 Z3257 127),(R Z6780 u68 68),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z713,Z4572,Z713,Z713⟩,⟨Z1826,(R Z5359 u86 86),Z1826,Z1826⟩,⟨(R u113 Z2573 113),Z5777,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3467,Z6936,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3738,(R (R Z7154 u40 40) u104 104),(R u1 Z40 1)⟩,⟨(R (R Z1098 u18 18) u24 24),Z4826,(R (R Z1098 u18 18) u24 24),(R (R Z1098 u18 18) u24 24)⟩,⟨Z2093,Z5469,Z2093,Z2093⟩,⟨(R u49 Z2932 49),(R (R Z6143 u40 40) u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z331 79),Z3995,Z7692,(R u79 Z331 79)⟩,⟨(R Z1337 u92 92),Z5089,(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2250,Z5575,Z2250,Z2250⟩,⟨(R u127 (R u126 Z3152 126) 127),(R (R Z6638 u40 40) u104 104),(R u127 (R u126 Z3152 126) 127),(R u127 (R u126 Z3152 126) 127)⟩⟩,⟨⟨(R Z562 u76 76),Z4356,(R Z7795 u116 116),(R Z562 u76 76)⟩,⟨(R Z1630 u24 24),Z5170,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u126 Z2394 126),Z5700,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨(R u127 Z3295 127),(R (R (R Z6841 u40 40) u68 68) u104 104),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4644,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1885,(R Z5377 u86 86),Z1885,Z1885⟩,⟨(R Z2669 u20 20),Z5811,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3536,Z6991,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3767,(R Z7297 u83 83),(R u12 Z146 12)⟩,⟨(R u88 Z1216 88),Z4851,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2138,(R Z5514 u106 106),Z2138,Z2138⟩,⟨(R Z2988 u62 62),(R (R Z6323 u40 40) u104 104),(R Z2988 u62 62),(R Z2988 u62 62)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4128 u86 86),(R (R Z7716 u40 40) u104 104),(R (R Z379 u24 24) u40 40)⟩,⟨Z1452,Z5107,Z1452,Z1452⟩,⟨Z2276,(R Z5601 u106 106),Z2276,Z2276⟩,⟨(R u126 Z3216 126),Z6684,(R u126 Z3216 126),(R u126 Z3216 126)⟩⟩,⟨⟨(R u79 Z646 79),Z4432,(R (R Z7823 u40 40) u104 104),(R u79 Z646 79)⟩,⟨Z1735,(R Z5317 u86 86),Z1735,Z1735⟩,⟨(R Z2479 u40 40),(R Z5725 u106 106),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3352,(R (R (R Z6865 u40 40) u68 68) u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z754 79),(R Z4752 u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1920,(R (R Z5398 u86 86) u106 106),Z1920,Z1920⟩,⟨(R u113 Z2743 113),(R Z5845 u106 106),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3614,(R (R Z7016 u40 40) u104 104),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3823,Z7414,(R u65 Z238 65)⟩,⟨Z1265,Z4874,Z1265,Z1265⟩,⟨Z2154,Z5534,Z2154,Z2154⟩,⟨(R u63 Z3031 63),(R (R Z6506 u40 40) u104 104),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4259 u86 86),Z7743,(R u65 Z450 65)⟩,⟨Z1497,Z5129,Z1497,Z1497⟩,⟨Z2330,(R Z5632 u106 106),Z2330,Z2330⟩,⟨(R u63 Z3234 63),(R (R Z6728 u68 68) u116 116),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z692,Z4500,(R Z7841 u116 116),Z692⟩,⟨Z1797,(R Z5337 u86 86),Z1797,Z1797⟩,⟨(R u113 Z2528 113),Z5747,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3412,(R (R Z6882 u68 68) u116 116),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z788 79),(R Z4785 u86 86),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1955,Z5422,Z1955,Z1955⟩,⟨(R Z2802 u86 86),(R Z5978 u68 68),(R Z2802 u86 86),(R Z2802 u86 86)⟩,⟨Z3649,(R Z7034 u116 116),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3708,Z7133,(R u65 Z23 65)⟩,⟨Z1064,Z4813,Z1064,Z1064⟩,⟨Z2016,Z5452,Z2016,Z2016⟩,⟨(R (R Z2882 u24 24) u40 40),Z6064,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨Z295,Z3875,(R (R Z7581 u40 40) u104 104),Z295⟩,⟨(R u28 Z1301 28),(R Z5075 u86 86),(R u28 Z1301 28),(R u28 Z1301 28)⟩,⟨Z2236,(R Z5559 u106 106),Z2236,Z2236⟩,⟨Z3109,(R (R Z6604 u40 40) u104 104),Z3109,Z3109⟩⟩,⟨⟨(R u15 (R u12 Z513 12) 15),(R Z4307 u86 86),Z7765,(R u15 (R u12 Z513 12) 15)⟩,⟨(R u126 Z1542 126),Z5154,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2369 u62 62),Z5667,(R Z2369 u62 62),(R Z2369 u62 62)⟩,⟨(R u127 Z3261 127),(R Z6788 u68 68),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z717,Z4592,Z717,Z717⟩,⟨Z1833,(R Z5364 u86 86),Z1833,Z1833⟩,⟨(R u113 (R u82 Z2577 82) 113),Z5786,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3505,Z6945,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3745,Z7158,(R u82 (R u65 Z67 65) 82)⟩,⟨Z1129,(R Z4831 u106 106),Z1129,Z1129⟩,⟨Z2107,Z5483,Z2107,Z2107⟩,⟨(R u113 Z2946 113),Z6162,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z341 79),Z4008,Z7696,(R u79 Z341 79)⟩,⟨(R (R Z1389 u83 83) u92 92),Z5093,(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨Z2254,Z5581,Z2254,Z2254⟩,⟨(R u127 Z3163 127),(R (R (R Z6643 u40 40) u104 104) u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u12 Z580 12),Z4376,(R (R (R Z7800 u40 40) u104 104) u116 116),(R u12 Z580 12)⟩,⟨Z1659,(R Z5175 u106 106),Z1659,Z1659⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5709,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3300 127),(R (R Z6845 u68 68) u116 116),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4664 u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1894,(R (R Z5383 u86 86) u106 106),Z1894,Z1894⟩,⟨(R Z2673 u20 20),(R Z5819 u106 106),(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3543,Z6995,Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z194,Z3774,(R Z7348 u83 83),Z194⟩,⟨(R u88 (R u84 Z1226 84) 88),Z4855,(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2142,Z5518,Z2142,Z2142⟩,⟨(R u126 Z2992 126),Z6336,(R u126 Z2992 126),(R u126 Z2992 126)⟩⟩,⟨⟨Z406,Z4148,(R Z7724 u116 116),Z406⟩,⟨Z1470,Z5111,Z1470,Z1470⟩,⟨(R (R Z2291 u76 76) u106 106),Z5605,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨(R u126 Z3220 126),(R Z6706 u116 116),(R u126 Z3220 126),(R u126 Z3220 126)⟩⟩,⟨⟨(R u79 Z657 79),Z4448,(R (R (R Z7827 u40 40) u104 104) u116 116),(R u79 Z657 79)⟩,⟨Z1751,(R Z5323 u86 86),Z1751,Z1751⟩,⟨Z2503,Z5730,Z2503,Z2503⟩,⟨Z3359,(R Z6869 u68 68),Z3359,Z3359⟩⟩,⟨⟨(R u15 (R u12 Z759 12) 15),Z4756,(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,⟨Z1929,(R Z5404 u86 86),Z1929,Z1929⟩,⟨Z2753,Z5855,Z2753,Z2753⟩,⟨Z3618,(R (R Z7020 u40 40) u104 104),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z249,Z3830,Z7444,Z249⟩,⟨Z1273,Z4880,Z1273,Z1273⟩,⟨Z2159,Z5538,Z2159,Z2159⟩,⟨(R u127 Z3050 127),Z6526,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u12 Z460 12),(R Z4272 u86 86),(R (R Z7749 u40 40) u104 104),(R u12 Z460 12)⟩,⟨Z1502,Z5135,Z1502,Z1502⟩,⟨Z2342,Z5639,Z2342,Z2342⟩,⟨(R u63 Z3241 63),(R Z6738 u68 68),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z696,Z4520,(R Z7846 u116 116),Z696⟩,⟨Z1808,(R Z5342 u86 86),Z1808,Z1808⟩,⟨(R u113 Z2534 113),(R Z5754 u106 106),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3434,(R (R Z6894 u40 40) u104 104),Z3434,Z3434⟩⟩,⟨⟨(R Z810 u76 76),(R Z4789 u86 86),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1959,Z5426,Z1959,Z1959⟩,⟨(R u63 Z2814 63),(R Z5990 u68 68),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3663,(R (R (R Z7061 u40 40) u83 83) u104 104),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3719,(R (R Z7138 u40 40) u104 104),(R u65 Z28 65)⟩,⟨(R (R Z1072 u81 81) u86 86),Z4817,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨(R Z2027 u104 104),Z5458,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u88 Z2889 88),(R (R Z6076 u40 40) u104 104),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R Z299 u86 86),Z3884,(R (R Z7614 u40 40) u104 104),(R Z299 u86 86)⟩,⟨Z1320,(R Z5079 u86 86),Z1320,Z1320⟩,⟨Z2241,Z5564,Z2241,Z2241⟩,⟨(R (R Z3121 u92 92) u116 116),Z6624,(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩⟩,⟨⟨(R u15 Z524 15),Z4324,(R (R Z7777 u40 40) u104 104),(R u15 Z524 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5159,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2376,(R Z5673 u106 106),Z2376,Z2376⟩,⟨(R u63 Z3271 63),(R Z6829 u68 68),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z721,Z4608,Z721,Z721⟩,⟨Z1846,(R Z5368 u86 86),Z1846,Z1846⟩,⟨(R u49 Z2610 49),(R Z5797 u106 106),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3524,Z6982,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3758,Z7162,(R u82 (R u65 Z71 65) 82)⟩,⟨(R u88 Z1158 88),Z4836,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2125,(R Z5491 u106 106),Z2125,Z2125⟩,⟨(R u113 Z2955 113),(R Z6272 u83 83),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z349,(R Z4024 u106 106),Z7704,Z349⟩,⟨(R u28 (R u12 Z1400 12) 28),Z5098,(R u28 (R u12 Z1400 12) 28),(R u28 (R u12 Z1400 12) 28)⟩,⟨(R u12 Z2258 12),Z5588,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨(R u126 Z3208 126),(R (R Z6650 u40 40) u104 104),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z618,Z4404,Z7808,Z618⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5183,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5714,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3320,(R Z6850 u68 68),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z746 79),Z4684,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1900,(R Z5387 u86 86),Z1900,Z1900⟩,⟨(R u49 Z2712 49),Z5829,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3561,Z6999,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3799,(R (R (R Z7363 u40 40) u83 83) u104 104),(R u1 Z213 1)⟩,⟨Z1235,(R Z4861 u106 106),Z1235,Z1235⟩,⟨Z2146,Z5524,Z2146,Z2146⟩,⟨(R u126 Z3004 126),Z6406,(R u126 Z3004 126),(R u126 Z3004 126)⟩⟩,⟨⟨Z429,(R Z4164 u106 106),(R Z7731 u116 116),Z429⟩,⟨Z1480,Z5117,Z1480,Z1480⟩,⟨Z2300,Z5613,Z2300,Z2300⟩,⟨(R u126 Z3224 126),(R Z6716 u68 68),(R u126 Z3224 126),(R u126 Z3224 126)⟩⟩,⟨⟨Z669,Z4464,(R (R (R Z7831 u40 40) u104 104) u116 116),Z669⟩,⟨(R Z1762 u106 106),(R Z5328 u86 86),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2510 49),(R Z5735 u106 106),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3380,(R Z6874 u68 68),Z3380,Z3380⟩⟩,⟨⟨(R u15 (R u12 Z763 12) 15),Z4760,(R u15 (R u12 Z763 12) 15),(R u15 (R u12 Z763 12) 15)⟩,⟨Z1933,(R Z5409 u86 86),Z1933,Z1933⟩,⟨(R Z2778 u62 62),Z5863,(R Z2778 u62 62),(R Z2778 u62 62)⟩,⟨Z3633,Z7026,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z263,Z3841,(R (R Z7454 u40 40) u104 104),Z263⟩,⟨(R Z1283 u81 81),(R Z4886 u106 106),(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨Z2211,Z5543,Z2211,Z2211⟩,⟨(R u127 Z3061 127),(R (R Z6544 u40 40) u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u12 Z475 12),(R Z4279 u86 86),(R (R Z7753 u40 40) u104 104),(R u12 Z475 12)⟩,⟨Z1508,Z5140,Z1508,Z1508⟩,⟨Z2347,Z5648,Z2347,Z2347⟩,⟨(R u127 Z3249 127),(R Z6743 u68 68),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z704,Z4536,(R Z7852 u116 116),Z704⟩,⟨Z1813,(R Z5349 u86 86),Z1813,Z1813⟩,⟨Z2541,Z5758,Z2541,Z2541⟩,⟨Z3454,Z6899,Z3454,Z3454⟩⟩,⟨⟨(R u84 (R u82 Z904 82) 84),(R Z4793 u86 86),(R u84 (R u82 Z904 82) 84),(R u84 (R u82 Z904 82) 84)⟩,⟨Z1969,Z5432,Z1969,Z1969⟩,⟨(R u127 Z2837 127),(R (R (R Z6003 u40 40) u68 68) u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3670,(R (R Z7100 u40 40) u104 104),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3726,(R (R Z7145 u40 40) u104 104),Z35⟩,⟨Z1085,Z4821,Z1085,Z1085⟩,⟨Z2084,Z5462,Z2084,Z2084⟩,⟨(R u49 Z2920 49),Z6094,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3980,Z7688,(R u15 Z308 15)⟩,⟨Z1324,(R Z5084 u86 86),Z1324,Z1324⟩,⟨(R u12 Z2246 12),(R Z5569 u106 106),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u63 Z3137 63),(R (R Z6632 u40 40) u104 104),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4340,(R (R Z7781 u40 40) u104 104),(R u79 Z551 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5163,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u126 Z2384 126),(R Z5689 u106 106),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨(R u127 (R u126 Z3291 126) 127),(R Z6835 u68 68),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4628,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u116 116),(R Z5373 u86 86),(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116)⟩,⟨Z2652,Z5803,Z2652,Z2652⟩,⟨Z3530,Z6987,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3762,Z7166,(R u1 Z104 1)⟩,⟨(R Z1181 u83 83),Z4845,(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨(R Z2133 u106 106),Z5506,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2965,Z6312,Z2965,Z2965⟩⟩,⟨⟨(R Z375 u40 40),Z4040,(R (R Z7712 u40 40) u104 104),(R Z375 u40 40)⟩,⟨(R u28 Z1407 28),Z5103,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R u12 Z2262 12),Z5596,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨(R u126 Z3212 126),Z6660,(R u126 Z3212 126),(R u126 Z3212 126)⟩⟩,⟨⟨(R u15 Z622 15),Z4415,(R (R Z7819 u40 40) u104 104),(R u15 Z622 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5313 u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2475 u40 40),Z5720,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3327,(R (R (R Z6856 u40 40) u68 68) u104 104),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z750 79),Z4704,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1912,(R Z5393 u86 86),Z1912,Z1912⟩,⟨(R u113 Z2732 113),(R Z5840 u106 106),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3594,(R (R Z7009 u40 40) u104 104),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3813,(R (R (R (R Z7380 u40 40) u83 83) u104 104) u116 116),(R u65 Z227 65)⟩,⟨Z1259,Z4870,Z1259,Z1259⟩,⟨Z2150,Z5529,Z2150,Z2150⟩,⟨Z3018,(R (R Z6423 u40 40) u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z441 65),Z4180,Z7736,(R u65 Z441 65)⟩,⟨Z1491,Z5124,Z1491,Z1491⟩,⟨Z2326,Z5621,Z2326,Z2326⟩,⟨(R u126 Z3228 126),(R Z6722 u68 68),(R u126 Z3228 126),(R u126 Z3228 126)⟩⟩,⟨⟨Z688,Z4484,Z7836,Z688⟩,⟨Z1786,(R (R Z5333 u86 86) u106 106),Z1786,Z1786⟩,⟨(R u49 Z2524 49),Z5741,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3395,(R (R Z6878 u68 68) u116 116),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z767 15),Z4764,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1943,(R Z5415 u86 86),Z1943,Z1943⟩,⟨(R u126 Z2790 126),(R Z5958 u68 68),(R u126 Z2790 126),(R u126 Z2790 126)⟩,⟨Z3641,Z7030,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z275,Z3848,(R (R Z7469 u40 40) u104 104),Z275⟩,⟨Z1288,Z4894,Z1288,Z1288⟩,⟨Z2218,Z5549,Z2218,Z2218⟩,⟨Z3071,(R Z6558 u116 116),Z3071,Z3071⟩⟩,⟨⟨Z502,(R (R Z4285 u86 86) u106 106),Z7757,Z502⟩,⟨Z1517,Z5144,Z1517,Z1517⟩,⟨Z2352,Z5655,Z2352,Z2352⟩,⟨(R u127 Z3253 127),(R Z6747 u68 68),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z709,Z4556,Z709,Z709⟩,⟨Z1818,(R Z5354 u86 86),Z1818,Z1818⟩,⟨(R u49 Z2546 49),(R Z5770 u106 106),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3460,(R (R (R Z6925 u40 40) u83 83) u104 104),Z3460,Z3460⟩⟩,⟨⟨(R Z938 u20 20),(R Z4797 u86 86),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1973 u104 104),Z5440,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u127 Z2849 127),(R Z6024 u68 68),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3683,(R (R Z7121 u40 40) u104 104),Z3683,Z3683⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38299 ok38299)
