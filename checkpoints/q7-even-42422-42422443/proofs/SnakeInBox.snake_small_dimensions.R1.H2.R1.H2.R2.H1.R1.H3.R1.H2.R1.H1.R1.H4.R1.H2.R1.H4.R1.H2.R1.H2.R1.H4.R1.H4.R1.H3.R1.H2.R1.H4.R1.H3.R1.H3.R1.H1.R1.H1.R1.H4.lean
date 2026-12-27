import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s22375 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 107214866546746) (lf 90117) (lf 90117)) (node (lf 819750800901554310) (lf 9298167931624653324364) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 51133398212635) (lf 8559955857719852957704) (lf 51133398212635) (lf 51133398212635)) (node (lf 2056415) (lf 114362497597510) (lf 2056415) (lf 2056415))) (node (node (lf 83572548509830) (lf 95667712540696) (lf 83572548509830) (lf 83572548509830)) (node (lf 9076653868811560468630) (lf 134148203995148) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1597603) (lf 114361557778444) (lf 1597603) (lf 1597603)) (lf 3440927)) (node (node (lf 1946361877) (lf 7600977378459460927516) (lf 1946361877) (lf 1946361877)) (node (lf 1613893) (lf 105014501015590) (lf 1613893) (lf 1613893)) (node (lf 7584210991) (lf 91263491948580) (lf 7584210991) (lf 7584210991)) (lf 3473761)) (node (node (lf 51131384569877) (lf 136353267253326) (lf 51131384569877) (lf 51131384569877)) (node (lf 114912858267791) (lf 1004418178778546244) (lf 114912858267791) (lf 114912858267791)) (node (lf 16577650871) (lf 114361155158066) (lf 16577650871) (lf 16577650871)) (lf 918841536568459288))) (node (node (node (lf 1597587) (lf 1117004870861127756) (lf 1597587) (lf 1597587)) (node (lf 1581201) (lf 122608834625599) (lf 1581201) (lf 1581201)) (node (lf 68725718605853) (lf 9002812823478508863496) (lf 68725718605853) (lf 68725718605853)) (lf 8657969217)) (node (node (lf 9887797112474035109892) (lf 7527136356769936703512) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 105565532897432) (lf 1004411578487455764) (lf 105565532897432) (lf 105565532897432)) (node (lf 7047274567) (lf 127557308317708) (lf 7047274567) (lf 7047274567)) (lf 3359035)) (node (node (lf 10268893319) (lf 113261375242286) (lf 10268893319) (lf 10268893319)) (node (lf 127008023109831) (lf 13959421994) (lf 127008023109831) (lf 127008023109831)) (node (lf 202318730371182) (lf 1098979471933243428) (lf 202318730371182) (lf 202318730371182)) (lf 3482023)) (node (node (lf 188431) (lf 138555109113976) (lf 188431) (lf 188431)) (node (lf 132506252353681) (lf 1044943972181205062) (lf 132506252353681) (lf 132506252353681)) (node (lf 141303956283625) (lf 936856486981173304) (lf 141303956283625) (lf 141303956283625)) (lf 927831143905607708))) (node (node (node (lf 107762072748165) (lf 7895891089861657165840) (lf 107762072748165) (lf 107762072748165)) (node (lf 4094058533) (lf 1004411577682149384) (lf 4094058533) (lf 4094058533)) (node (lf 1827023) (lf 936856483759947784) (lf 1827023) (lf 1827023)) (lf 3260675)) (node (node (lf 1187857) (lf 9298122867041077215256) (lf 1187857) (lf 1187857)) (node (lf 4094124061) (lf 6375686180) (lf 4094124061) (lf 4094124061)) (node (lf 108807751488355205487820872) (lf 801722101559345172) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3211591)) (node (node (lf 10330428900450345582600) (lf 112162668904506) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 58829979639883) (lf 101161445589048) (lf 58829979639883) (lf 58829979639883)) (node (lf 7986896947) (lf 1098989367538040868) (lf 7986896947) (lf 7986896947)) (lf 3506557)) (node (node (lf 8191210140627507527822) (lf 1135012667535720512) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1728709) (lf 13959422044) (lf 1728709) (lf 1728709)) (node (lf 16980599019) (lf 891820483057057852) (lf 16980599019) (lf 16980599019)) (lf 13825761358))) (node (node (node (lf 13356032135) (lf 7084369458605781860368) (lf 13356032135) (lf 13356032135)) (node (lf 1499191) (lf 122606686879756) (lf 1499191) (lf 1499191)) (node (lf 942187) (lf 114359141564428) (lf 942187) (lf 942187)) (lf 3457297)) (node (node (lf 3422724115) (lf 7084333436405832597532) (lf 3422724115) (lf 3422724115)) (node (lf 11806208975238779568160) (lf 13960208420) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16040943819) (lf 114359141892116) (lf 16040943819) (lf 16040943819)) (lf 3195219)) (node (node (lf 10537361555) (lf 14630469704) (lf 10537361555) (lf 10537361555)) (node (lf 51132458639373) (lf 122608834625596) (lf 51132458639373) (lf 51132458639373)) (node (lf 16980582645) (lf 1044936275599491114) (lf 16980582645) (lf 16980582645)) (lf 927831143100301328)) (node (node (lf 12953329817) (lf 981902372551442504) (lf 12953329817) (lf 12953329817)) (node (lf 9076798001593970114710) (lf 666607512983797768) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17249050869) (lf 1044950569250865212) (lf 17249050869) (lf 17249050869)) (lf 927848737299611694)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008911880586788928) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8486322024707295297670) (lf 8265123242996786741326) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 138003407855819) (lf 74770817515528) (lf 138003407855819) (lf 138003407855819)) (node (lf 2023615) (lf 1098987168514932806) (lf 2023615) (lf 2023615))) (node (node (lf 5033271307) (lf 10201137176) (lf 5033271307) (lf 5033271307)) (node (lf 8120639543) (lf 860278798225293332) (lf 8120639543) (lf 8120639543)) (node (lf 7047258149) (lf 13959135244) (lf 7047258149) (lf 7047258149)) (lf 3178789)) (node (node (lf 10537312403) (lf 9298077833243826683932) (lf 10537312403) (lf 10537312403)) (node (lf 11953940559313576148996) (lf 1004413778718703654) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16175194343) (lf 97860561813540) (lf 16175194343) (lf 16175194343)) (lf 3162467)) (node (node (lf 85837127663781805736280076) (lf 131955757547606) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8781650092566125297806) (lf 1044942872669577284) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 70926621122665) (lf 9002893911361545863218) (lf 70926621122665) (lf 70926621122665)) (lf 981891931351760920))) (node (node (node (lf 1409359877) (lf 981902377450422358) (lf 1409359877) (lf 1409359877)) (node (lf 131954281660560) (lf 1004384089891045384) (lf 131954281660560) (lf 131954281660560)) (node (lf 68725718491165) (lf 936849886690082824) (lf 68725718491165) (lf 68725718491165)) (lf 17249050849)) (node (node (lf 5301739535) (lf 918817891968155672) (lf 5301739535) (lf 5301739535)) (node (lf 1116998273120780440) (lf 114359142178836) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 16040927463) (lf 828743699055018004) (lf 16040927463) (lf 16040927463)) (lf 3408193)) (node (node (lf 12282159239) (lf 131953073193006) (lf 12282159239) (lf 12282159239)) (node (lf 963883583311200390) (lf 134155384815658) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16175194321) (lf 6174507044) (lf 16175194321) (lf 16175194321)) (lf 3277173)) (node (node (lf 1319067) (lf 864791188845625398) (lf 1319067) (lf 1319067)) (node (lf 1080987069898670224) (lf 1099000917913403462) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 136905641238713) (lf 936857586492817464) (lf 136905641238713) (lf 136905641238713)) (lf 1116999920441557020))) (node (node (node (lf 2617319431) (lf 95667175669776) (lf 2617319431) (lf 2617319431)) (node (lf 7852154917) (lf 1004418174752014344) (lf 7852154917) (lf 7852154917)) (node (lf 12987084341976450695200) (lf 9002902895471056437256) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3350935)) (node (node (lf 1224988445433233416) (lf 95667980976156) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 8389140541) (lf 101161445556260) (lf 8389140541) (lf 8389140541)) (node (lf 1117024664621465828) (lf 9002812830075578630164) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3162443)) (node (node (lf 101715094446217) (lf 12885491776) (lf 101715094446217) (lf 101715094446217)) (node (lf 99740291233317385788735498) (lf 891817741928415288) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16443662515) (lf 134148203970596) (lf 16443662515) (lf 16443662515)) (lf 3506559)) (node (node (lf 6509830173) (lf 8855365002464456196160) (lf 6509830173) (lf 6509830173)) (node (lf 2007237) (lf 134154378797172) (lf 2007237) (lf 2007237)) (node (lf 16846315707) (lf 107758314094652) (lf 16846315707) (lf 16846315707)) (lf 14631067738))) (node (node (node (lf 40133852209159) (lf 1008885487811231760) (lf 40133852209159) (lf 40133852209159)) (node (lf 93696104730989123407855638) (lf 6375833612) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1925349) (lf 107756703219724) (lf 1925349) (lf 1925349)) (lf 3277077)) (node (node (lf 5570256915) (lf 8855274910680699322396) (lf 5570256915) (lf 5570256915)) (node (lf 11806492703664705568800) (lf 6376095780) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 2072811) (lf 7305793440084505690132) (lf 2072811) (lf 2072811)) (lf 3424599)) (node (node (lf 12550627475) (lf 16912449608) (lf 12550627475) (lf 12550627475)) (node (lf 14027432133) (lf 14966980668) (lf 14027432133) (lf 14027432133)) (node (lf 2023543) (lf 909834881834975274) (lf 2023543) (lf 2023543)) (lf 1080953530431176720)) (node (node (lf 15101075617) (lf 1135026961187029064) (lf 15101075617) (lf 15101075617)) (node (lf 16711950551) (lf 891787497707765768) (lf 16711950551) (lf 16711950551)) (node (lf 1007735) (lf 7453376426261984362564) (lf 1007735) (lf 1007735)) (lf 1116999921649516590)))) (node (node (node (node (lf 1335429) (lf 113262784528456) (lf 1335429) (lf 1335429)) (node (lf 11142328850567594852366) (lf 9298167937122211463254) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1126021967331868826) (lf 1044909887320260616) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 8658067577) (lf 1044946171204436042) (lf 8658067577) (lf 8658067577))) (node (node (lf 13624270987) (lf 119856968712216) (lf 13624270987) (lf 13624270987)) (node (lf 4362543129) (lf 1004400583371014164) (lf 4362543129) (lf 4362543129)) (node (lf 1908965) (lf 114362363183116) (lf 1908965) (lf 1908965)) (lf 3326245)) (node (node (lf 702645114753925252) (lf 8265105201110486532124) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1630279) (lf 1098983323579875366) (lf 1630279) (lf 1630279)) (node (lf 16040911055) (lf 1044932977064558628) (lf 16040911055) (lf 16040911055)) (lf 3211625)) (node (node (lf 10738704538) (lf 131956025983066) (lf 10738704538) (lf 10738704538)) (node (lf 132505178595533) (lf 1099000917779185732) (lf 132505178595533) (lf 132505178595533)) (node (lf 13872496543863466164280) (lf 882806686598266936) (lf 13872496543863466164280) (lf 13872496543863466164280)) (lf 10940022812))) (node (node (node (lf 2483134469) (lf 1117010368419266646) (lf 2483134469) (lf 2483134469)) (node (lf 1089973376620322978) (lf 1004393985495842824) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1826911) (lf 882780298319200264) (lf 1826911) (lf 1826911)) (lf 17249018049)) (node (node (lf 9731956875) (lf 8265060162915189489688) (lf 9731956875) (lf 9731956875)) (node (lf 138001260109979) (lf 122605479362580) (lf 138001260109979) (lf 138001260109979)) (node (lf 16040911047) (lf 114359141695508) (lf 16040911047) (lf 16040911047)) (lf 3522881)) (node (node (lf 1253401) (lf 12214403126) (lf 1253401) (lf 1253401)) (node (lf 57729259987013) (lf 1004410480989077554) (lf 57729259987013) (lf 57729259987013)) (node (lf 1974505) (lf 909834881834975268) (lf 1974505) (lf 1974505)) (lf 3424633)) (node (node (lf 1826977) (lf 1116992771199664182) (lf 1826977) (lf 1826977)) (node (lf 12470512453668972421186) (lf 111057050501194) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16712016057) (lf 936859785516105784) (lf 16712016057) (lf 16712016057)) (lf 12215148598))) (node (node (node (lf 9597689991) (lf 112159850332176) (lf 9597689991) (lf 9597689991)) (node (lf 7852236857) (lf 1044957718224109576) (lf 7852236857) (lf 7852236857)) (node (lf 15101206689) (lf 1098992667415445512) (lf 15101206689) (lf 15101206689)) (lf 3260681)) (node (node (lf 9731956873) (lf 112160655638556) (lf 9731956873) (lf 9731956873)) (node (lf 516155) (lf 14965768228) (lf 516155) (lf 516155)) (node (lf 136355549880548) (lf 7453313349478921994260) (lf 136355549880548) (lf 136355549880548)) (lf 3293515)) (node (node (lf 12416458905) (lf 119859653066816) (lf 12416458905) (lf 12416458905)) (node (lf 8634058124478226456770) (lf 122607895281720) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16846315699) (lf 936849888703348774) (lf 16846315699) (lf 16846315699)) (lf 878287698908119056)) (node (node (lf 4362346513) (lf 9298167925027583557696) (lf 4362346513) (lf 4362346513)) (node (lf 1761367) (lf 1098993765584724050) (lf 1761367) (lf 1761367)) (node (lf 68727732084829) (lf 1044943972181000252) (lf 68727732084829) (lf 68727732084829)) (lf 16107462768))) (node (node (node (lf 9740205143286557491204) (lf 85772107743256) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 135802102669491) (lf 122608834625548) (lf 135802102669491) (lf 135802102669491)) (node (lf 1925351) (lf 134148203511820) (lf 1925351) (lf 1925351)) (lf 3473689)) (node (node (lf 12013707411) (lf 918820090991411228) (lf 12013707411) (lf 12013707411)) (node (lf 565315) (lf 127558314950692) (lf 565315) (lf 565315)) (node (lf 2072817) (lf 8560181044298291658772) (lf 2072817) (lf 2072817)) (lf 3178845)) (node (node (lf 14698373275) (lf 123158993305676) (lf 14698373275) (lf 14698373275)) (node (lf 43435743043599) (lf 127558314950716) (lf 43435743043599) (lf 43435743043599)) (node (lf 16712130803) (lf 114362765885482) (lf 16712130803) (lf 16712130803)) (lf 10939990040)) (node (node (lf 417827) (lf 8043708269816829296716) (lf 417827) (lf 417827)) (node (lf 1843353) (lf 666607514057605128) (lf 1843353) (lf 1843353)) (node (lf 115457138689183988937637950) (lf 8560199085085080240196) (lf 115457138689183988937637950) (lf 115457138689183988937637950)) (lf 927848737836482614)))) (node (node (node (node (lf 1335431) (lf 131954482479176) (lf 1335431) (lf 1335431)) (node (lf 1581231) (lf 122604673818632) (lf 1581231) (lf 1581231)) (node (lf 68725987057755) (lf 882780298319052808) (lf 68725987057755) (lf 68725987057755)) (node (lf 8658034801) (lf 134154378182748) (lf 8658034801) (lf 8658034801))) (node (node (lf 9887580933094851559428) (lf 138548666662936) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 106115288719513) (lf 882786897200971796) (lf 106115288719513) (lf 106115288719513)) (node (lf 1876165) (lf 114362765885452) (lf 1876165) (lf 1876165)) (lf 3506479)) (node (node (lf 3691175955) (lf 100067235512366) (lf 3691175955) (lf 3691175955)) (node (lf 98530627489893313900199942) (lf 6375833642) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1974385) (lf 891813885987192868) (lf 1974385) (lf 1974385)) (lf 3285391)) (node (node (lf 270351) (lf 136354475212896) (lf 270351) (lf 270351)) (node (lf 132505178595473) (lf 1004418178912763974) (lf 132505178595473) (lf 132505178595473)) (node (lf 16712130805) (lf 1044936275599523896) (lf 16712130805) (lf 16712130805)) (lf 864780749122306076))) (node (node (node (lf 4630814725) (lf 5756068777307456864272) (lf 4630814725) (lf 4630814725)) (node (lf 4094107699) (lf 105012487749640) (lf 4094107699) (lf 4094107699)) (node (lf 778319) (lf 74772965195784) (lf 778319) (lf 778319)) (lf 3162371)) (node (node (lf 13892706443) (lf 8043744270026546003992) (lf 13892706443) (lf 13892706443)) (node (lf 137451705688218) (lf 1099000914557960212) (lf 137451705688218) (lf 137451705688218)) (node (lf 15503777959) (lf 828743699055067156) (lf 15503777959) (lf 15503777959)) (lf 3260741)) (node (node (lf 10330320810210796666888) (lf 131953610063926) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1477237857281687560) (lf 1044940128856637490) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 17248952553) (lf 1098986069003108388) (lf 17248952553) (lf 17248952553)) (lf 3187075)) (node (node (lf 1826971) (lf 1135009369000837178) (lf 1826971) (lf 1826971)) (node (lf 14698602707) (lf 1099000918181838922) (lf 14698602707) (lf 14698602707)) (node (lf 8389615675) (lf 1044949475108126776) (lf 8389615675) (lf 8389615675)) (lf 13087801408))) (node (node (node (lf 11208351879) (lf 123154966773776) (lf 11208351879) (lf 11208351879)) (node (lf 4093943829) (lf 122605478772748) (lf 4093943829) (lf 4093943829)) (node (lf 876647) (lf 81366276538380) (lf 876647) (lf 876647)) (lf 3293453)) (node (node (lf 14027071633) (lf 123155772080156) (lf 14027071633) (lf 14027071633)) (node (lf 1564859) (lf 108858027065380) (lf 1564859) (lf 1564859)) (node (lf 13355992209000575352874) (lf 9002839851673342902292) (lf 13355992209000575352874) (lf 13355992209000575352874)) (lf 3457359)) (node (node (lf 3959660571) (lf 138551351017536) (lf 3959660571) (lf 3959660571)) (node (lf 1679437) (lf 107764957872188) (lf 1679437) (lf 1679437)) (node (lf 13724936103172250681444) (lf 909824986230177834) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 878301992559493136)) (node (node (lf 10805813393) (lf 1008918473160097864) (lf 10805813393) (lf 10805813393)) (node (lf 12618104422856248573974) (lf 134148203995228) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 114852675792889672658288700) (lf 115462680231996) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 16912769148))) (node (node (node (lf 684626317392527492) (lf 7895909108658213191704) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 7010591510958326464662) (lf 115455096930316) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1990891) (lf 101159096745996) (lf 1990891) (lf 1990891)) (lf 3391773)) (node (node (lf 14161240211) (lf 1008892084880998428) (lf 14161240211) (lf 14161240211)) (node (lf 1614019) (lf 122606686912550) (lf 1614019) (lf 1614019)) (node (lf 2072781) (lf 1098992668220751892) (lf 2072781) (lf 2072781)) (lf 3318163)) (node (node (lf 51129505521685) (lf 117661569302606) (lf 51129505521685) (lf 51129505521685)) (node (lf 114912858300615) (lf 1004413780731969604) (lf 114912858300615) (lf 114912858300615)) (node (lf 16577880279) (lf 828760191998033970) (lf 16577880279) (lf 16577880279)) (lf 878304192119652376)) (node (node (lf 1368103) (lf 8265123241897275113548) (lf 1368103) (lf 1368103)) (node (lf 1794139) (lf 7231790284410349322248) (lf 1794139) (lf 1794139)) (node (lf 2105567) (lf 1044942872669552708) (lf 2105567) (lf 2105567)) (lf 1080971125167358006))))) (node (node (node (node (node (lf 90119) (lf 1008908582051905594) (lf 90119) (lf 90119)) (node (lf 1035927981531652258) (lf 9298239989218691383372) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 67626072694859) (lf 9002677715489687502856) (lf 67626072694859) (lf 67626072694859)) (node (lf 2056383) (lf 1044949476047650886) (lf 2056383) (lf 2056383))) (node (node (lf 83572548509828) (lf 100065759117336) (lf 83572548509828) (lf 83572548509828)) (node (lf 1515577) (lf 134155384815628) (lf 1515577) (lf 1515577)) (node (lf 8929278100447367282850) (lf 101161244229644) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3473695)) (node (node (lf 1677893637) (lf 7896125283639350624284) (lf 1677893637) (lf 1677893637)) (node (lf 11953940561512800755778) (lf 122606687060006) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 7449960527) (lf 101158828195876) (lf 7449960527) (lf 7449960527)) (lf 3490145)) (node (node (lf 51131384569869) (lf 138552290541646) (lf 51131384569869) (lf 51131384569869)) (node (lf 131405532717255) (lf 107758515617860) (lf 131405532717255) (lf 131405532717255)) (node (lf 9150697582724241866934) (lf 97862709379122) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 927848735823216664))) (node (node (node (lf 7158066364012550996100) (lf 963883583041880142) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1974465) (lf 122609103093823) (lf 1974465) (lf 1974465)) (node (lf 68725987057741) (lf 828737102253850632) (lf 68725987057741) (lf 68725987057741)) (lf 8657838145)) (node (node (lf 9887797112474236461060) (lf 7896071238244798824472) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 136352328261814) (lf 909808494965243924) (lf 136352328261814) (lf 136352328261814)) (node (lf 7047274535) (lf 134154378182668) (lf 7047274535) (lf 7047274535)) (lf 3391803)) (node (node (lf 12282175639) (lf 117659421818926) (lf 12282175639) (lf 12282175639)) (node (lf 118211393151111) (lf 122609640030250) (lf 118211393151111) (lf 118211393151111)) (node (lf 1657395039200723048) (lf 107756703416356) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3506545)) (node (node (lf 778263) (lf 7084387489496965791790) (lf 778263) (lf 778263)) (node (lf 1080987069898670284) (lf 1044957722384859206) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 17249018101) (lf 882806688208945208) (lf 17249018101) (lf 17249018101)) (lf 981870486713819164))) (node (node (node (lf 1105927) (lf 85771570872336) (lf 1105927) (lf 1105927)) (node (lf 4094058517) (lf 1004413776705437704) (lf 4094058517) (lf 4094058517)) (node (lf 1843297) (lf 9002893888271801679880) (lf 1843297) (lf 1843297)) (lf 3285391)) (node (node (lf 9346855575561) (lf 8265123213309972791320) (lf 9346855575561) (lf 9346855575561)) (node (lf 8389107771) (lf 105015306240036) (lf 8389107771) (lf 8389107771)) (node (lf 13282160193960349040712) (lf 7231925398996240449556) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3342663)) (node (node (lf 10268893333) (lf 123157785346106) (lf 10268893333) (lf 10268893333)) (node (lf 99739700883462732043010058) (lf 122607895019576) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7718199347) (lf 13959397412) (lf 7718199347) (lf 7718199347)) (lf 3359103)) (node (node (lf 2214830105) (lf 8043699256020504772672) (lf 2214830105) (lf 2214830105)) (node (lf 2007251) (lf 14966980700) (lf 2007251) (lf 2007251)) (node (lf 16980599003) (lf 909834881834975292) (lf 16980599003) (lf 16980599003)) (lf 13826023502))) (node (node (node (lf 7305658333200028598407) (lf 9150404794865009737744) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 31339772796967) (lf 105015708942348) (lf 31339772796967) (lf 31339772796967)) (node (lf 876579) (lf 1098959680723648524) (lf 876579) (lf 876579)) (lf 3490065)) (node (node (lf 5570207763) (lf 783712101901647900) (lf 5570207763) (lf 5570207763)) (node (lf 11806492703664705601592) (lf 13959421988) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16846250187) (lf 81370034962452) (lf 16846250187) (lf 16846250187)) (lf 3227987)) (node (node (lf 10537361547) (lf 15033172040) (lf 10537361547) (lf 10537361547)) (node (lf 114912724082885) (lf 111057050353724) (lf 114912724082885) (lf 114912724082885)) (node (lf 16712114405) (lf 111055640952874) (lf 16712114405) (lf 16712114405)) (lf 927848735286345744)) (node (node (lf 15100813465) (lf 1008923970718318664) (lf 15100813465) (lf 15100813465)) (node (lf 1843415) (lf 828737101985054728) (lf 1843415) (lf 1843415)) (node (lf 140754468946164) (lf 127550328897596) (lf 140754468946164) (lf 140754468946164)) (lf 963877534318641198)))) (node (node (node (node (lf 1106053) (lf 1116999922857476160) (lf 1106053) (lf 1106053)) (node (lf 58827831894059) (lf 9150566958536455831630) (lf 58827831894059) (lf 58827831894059)) (node (lf 138003407790235) (lf 882780298319003656) (lf 138003407790235) (lf 138003407790235)) (node (lf 1958079) (lf 9003056051943247773766) (lf 1958079) (lf 1958079))) (node (node (lf 2885804043) (lf 112160387203096) (lf 2885804043) (lf 2885804043)) (node (lf 35737953558553) (lf 1004393986301149204) (lf 35737953558553) (lf 35737953558553)) (node (lf 7852564549) (lf 127550328635404) (lf 7852564549) (lf 7852564549)) (lf 3195173)) (node (node (lf 10537345173) (lf 7896134290838605381660) (lf 10537345173) (lf 10537345173)) (node (lf 11953940561512599404548) (lf 122609506500646) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16175194319) (lf 882803388063301668) (lf 16175194319) (lf 16175194319)) (lf 3309923)) (node (node (lf 87971467575444) (lf 136353804124246) (lf 87971467575444) (lf 87971467575444)) (node (lf 8781650092566125265038) (lf 1044957722250641476) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 66528306077753) (lf 1098992670234017842) (lf 66528306077753) (lf 66528306077753)) (lf 1008913529116033048))) (node (node (node (lf 2483101701) (lf 981902379597906006) (lf 2483101701) (lf 2483101701)) (node (lf 3959873587) (lf 105012487553032) (lf 3959873587) (lf 3959873587)) (node (lf 12839492374438441861196) (lf 828737104401334280) (lf 12839492374438441861196) (lf 12839492374438441861196)) (lf 17249050817)) (node (node (lf 5301723147) (lf 963853888912949272) (lf 5301723147) (lf 5301723147)) (node (lf 136352328261784) (lf 122609506353172) (lf 136352328261784) (lf 136352328261784)) (node (lf 16577798375) (lf 81367887282196) (lf 16577798375) (lf 16577798375)) (lf 3440961)) (node (node (lf 14429642887) (lf 136351119769646) (lf 14429642887) (lf 14429642887)) (node (lf 1035941177349128326) (lf 860288695843356722) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1974511) (lf 127550328635428) (lf 1974511) (lf 1974511)) (lf 3309941)) (node (node (lf 1319063) (lf 7527136373262611120182) (lf 1319063) (lf 1319063)) (node (lf 1080987069898653840) (lf 122609506795594) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 16712114361) (lf 891813887463702584) (lf 16712114361) (lf 16712114361)) (lf 1134996726765027356))) (node (node (node (lf 4764803079) (lf 100065222246416) (lf 4764803079) (lf 4764803079)) (node (lf 7852154901) (lf 74773166784520) (lf 7852154901) (lf 7852154901)) (node (lf 12987084341976450695200) (lf 8560199052099731406856) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3482023)) (node (node (lf 1224996691971784716) (lf 100066027552796) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 68723839311901) (lf 122607894986788) (lf 68723839311901) (lf 68723839311901)) (node (lf 131957033582820) (lf 828743699323617300) (lf 131957033582820) (lf 131957033582820)) (lf 3195211)) (node (node (lf 10268876937) (lf 112163071557696) (lf 10268876937) (lf 10268876937)) (node (lf 120410416455883) (lf 1004411580903374904) (lf 120410416455883) (lf 120410416455883)) (node (lf 16577880275) (lf 1099005860212703268) (lf 16577880275) (lf 16577880275)) (lf 3539327)) (node (node (lf 2214797329) (lf 8855401031261475225664) (lf 2214797329) (lf 2214797329)) (node (lf 1613973) (lf 134154378182751) (lf 1613973) (lf 1613973)) (node (lf 16846250203) (lf 1044942872669356092) (lf 16846250203) (lf 16846250203)) (lf 14631329882))) (node (node (node (lf 40133852274697) (lf 7896125277042280857616) (lf 40133852274697) (lf 40133852274697)) (node (lf 93696104730989123407757334) (lf 14965768204) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1990885) (lf 111055640756236) (lf 1990885) (lf 1990885)) (lf 3326229)) (node (node (lf 5570453523) (lf 9297996768450533867548) (lf 5570453523) (lf 5570453523)) (node (lf 12953526433) (lf 14966030372) (lf 12953526433) (lf 12953526433)) (node (lf 1925325) (lf 936856484565254164) (lf 1925325) (lf 1925325)) (lf 3490135)) (node (node (lf 14698111123) (lf 113263388508236) (lf 14698111123) (lf 14698111123)) (node (lf 114362968260804) (lf 6376095804) (lf 114362968260804) (lf 114362968260804)) (node (lf 8121147479) (lf 1044942872669356074) (lf 8121147479) (lf 8121147479)) (lf 1080971122617221136)) (node (node (lf 303139) (lf 1117015860944044104) (lf 303139) (lf 303139)) (node (lf 15101255833) (lf 114358336192520) (lf 15101255833) (lf 15101255833)) (node (lf 1007727) (lf 936857587298123844) (lf 1007727) (lf 1007727)) (lf 878307492667850806)))) (node (node (node (node (lf 1597573) (lf 117660831105096) (lf 1597573) (lf 1597573)) (node (lf 11142328850567594819598) (lf 8855446081551400173658) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1126021967331803290) (lf 1098953083654012936) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 8658067569) (lf 9003056054142271029322) (lf 8658067569) (lf 8658067569))) (node (node (lf 13624369291) (lf 123155503644696) (lf 13624369291) (lf 13624369291)) (node (lf 8120705081) (lf 1004403881905946644) (lf 8120705081) (lf 8120705081)) (node (lf 16443580645) (lf 1044942872669356044) (lf 16443580645) (lf 16443580645)) (lf 3162407)) (node (node (lf 1237015) (lf 8265123215508996046876) (lf 1237015) (lf 1237015)) (node (lf 47834058006599) (lf 1098969576328912934) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040911023) (lf 1098976173398310948) (lf 16040911023) (lf 16040911023)) (lf 3309929)) (node (node (lf 10537353364) (lf 136354072559706) (lf 10537353364) (lf 10537353364)) (node (lf 114912858316945) (lf 1004413780866187334) (lf 114912858316945) (lf 114912858316945)) (node (lf 13872528070710259417144) (lf 891813885987225656) (lf 13872528070710259417144) (lf 13872528070710259417144)) (lf 13087506460))) (node (node (node (lf 4630618117) (lf 1117012567442522202) (lf 4630618117) (lf 4630618117)) (node (lf 1089971177395601554) (lf 1004400582565707784) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 794719) (lf 891787497708158984) (lf 794719) (lf 794719)) (lf 17248952545)) (node (node (lf 9731956871) (lf 9298077831044803428376) (lf 9731956871) (lf 9731956871)) (node (lf 104466155454618) (lf 1044916484390510612) (lf 104466155454618) (lf 104466155454618)) (node (lf 16040911015) (lf 81370034765844) (lf 16040911015) (lf 16040911015)) (lf 3547567)) (node (node (lf 13745439023113) (lf 112162400469046) (lf 13745439023113) (lf 13745439023113)) (node (lf 40136939708425) (lf 891817741525762098) (lf 40136939708425) (lf 40136939708425)) (node (lf 17248952529) (lf 114362363183140) (lf 17248952529) (lf 17248952529)) (lf 3449251)) (node (node (lf 1269911) (lf 864793387868880954) (lf 1269911) (lf 1269911)) (node (lf 12470404365078690807826) (lf 122609103241290) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 9445854497302812360888) (lf 909828285973217336) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 13087719478))) (node (node (node (lf 10134560903) (lf 113259361976336) (lf 10134560903) (lf 10134560903)) (node (lf 3825508373) (lf 1098953083654496264) (lf 3825508373) (lf 3825508373)) (node (lf 1153045214564843680) (lf 8560235080896750436360) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3293449)) (node (node (lf 14026940559) (lf 113260167282716) (lf 14026940559) (lf 14026940559)) (node (lf 516151) (lf 107764957872164) (lf 516151) (lf 516151)) (node (lf 7449960523) (lf 936849887495389204) (lf 7449960523) (lf 7449960523)) (lf 3342667)) (node (node (lf 12416393353) (lf 123158187999296) (lf 12416393353) (lf 12416393353)) (node (lf 8634004080183119200394) (lf 1044940129259290680) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16309182643) (lf 882796790993616934) (lf 16309182643) (lf 16309182643)) (lf 10939924496)) (node (node (lf 6509830161) (lf 9298239982621621616704) (lf 6509830161) (lf 6509830161)) (node (lf 47834326425623) (lf 1099000918718709842) (lf 47834326425623) (lf 47834326425623)) (node (lf 70926889558109) (lf 114362765885500) (lf 70926889558109) (lf 70926889558109)) (lf 16107724912))) (node (node (node (lf 9740205143287027277828) (lf 7084252369413516525592) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 101717107859607) (lf 13960208396) (lf 101717107859607) (lf 101717107859607)) (node (lf 1990887) (lf 91263491948556) (lf 1990887) (lf 1990887)) (lf 3490073)) (node (node (lf 12013723795) (lf 927827290380369948) (lf 12013723795) (lf 12013723795)) (node (lf 581699) (lf 134153237332004) (lf 581699) (lf 581699)) (node (lf 1974477) (lf 9002920916466635718676) (lf 1974477) (lf 1974477)) (lf 3244381)) (node (node (lf 8043618171440365453450) (lf 131955086458956) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12322920488879339945998) (lf 134155384815676) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16712130791) (lf 111056849027114) (lf 16712130791) (lf 16712130791)) (lf 13087473688)) (node (node (lf 1368227) (lf 8043744298613848326220) (lf 1368227) (lf 1368227)) (node (lf 2039961) (lf 6567707497755597504520) (lf 2039961) (lf 2039961)) (node (lf 2105595) (lf 114362363379780) (lf 2105595) (lf 2105595)) (lf 963877534855512118)))) (node (node (node (node (lf 1597575) (lf 136352529055816) (lf 1597575) (lf 1597575)) (node (lf 1433745) (lf 122605479125012) (lf 1433745) (lf 1433745)) (node (lf 53332555816989) (lf 891787497708011528) (lf 53332555816989) (lf 53332555816989)) (node (lf 8658034785) (lf 1099005866386817128) (lf 8658034785) (lf 8658034785))) (node (node (lf 81000833945388945089052676) (lf 7084369463003828371480) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 136902151184567) (lf 1004410478975811604) (lf 136902151184567) (lf 136902151184567)) (node (lf 1892455) (lf 1044946171204288524) (lf 1892455) (lf 1892455)) (lf 3359031)) (node (node (lf 5838659603) (lf 105564793733166) (lf 5838659603) (lf 5838659603)) (node (lf 98531217785703672605851654) (lf 14965768234) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1657395039200723048) (lf 114361557778468) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3375473)) (node (node (lf 778273) (lf 138553498501216) (lf 778273) (lf 778273)) (node (lf 132506252353741) (lf 108858027245638) (lf 132506252353741) (lf 132506252353741)) (node (lf 136905775554745) (lf 1098979471933276216) (lf 136905775554745) (lf 136905775554745)) (lf 85766739091484))) (node (node (node (lf 10000343173) (lf 83572547584016) (lf 10000343173) (lf 10000343173)) (node (lf 3825623077) (lf 122604673794056) (lf 3825623077) (lf 3825623077)) (node (lf 1843423) (lf 1044909887320457224) (lf 1843423) (lf 1843423)) (lf 3187075)) (node (node (lf 13892706439) (lf 8265105198911463276568) (lf 13892706439) (lf 13892706439)) (node (lf 4362575931) (lf 105014500835364) (lf 4362575931) (lf 4362575931)) (node (lf 9076870068535266164902) (lf 81367887331348) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3293509)) (node (node (lf 10330428900450345598996) (lf 136351656640566) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1477237857281671176) (lf 1044957721042681906) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 16175145169) (lf 114362497417252) (lf 16175145169) (lf 16175145169)) (lf 3219847)) (node (node (lf 1237135) (lf 918839882200711232) (lf 1237135) (lf 1237135)) (node (lf 16309215443) (lf 115462680338514) (lf 16309215443) (lf 16309215443)) (node (lf 8255266907) (lf 1098992670636671032) (lf 8255266907) (lf 8255266907)) (lf 1335368))) (node (node (node (lf 13355835527) (lf 131951059927056) (lf 13355835527) (lf 13355835527)) (node (lf 7852236837) (lf 12818087948) (lf 7852236837) (lf 7852236837)) (node (lf 942183) (lf 828743699054886924) (lf 942183) (lf 942183)) (lf 3326221)) (node (node (lf 936836693155233928) (lf 131951865233436) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 1564855) (lf 122608834625572) (lf 1564855) (lf 1564855)) (node (lf 1958123) (lf 882786895388966932) (lf 1958123) (lf 1958123)) (lf 3490127)) (node (node (lf 6107144219) (lf 13690830920) (lf 6107144219) (lf 6107144219)) (node (lf 51132458688581) (lf 107758515421244) (lf 51132458688581) (lf 51132458688581)) (node (lf 139104933028083) (lf 882806686598234154) (lf 139104933028083) (lf 139104933028083)) (lf 837759150552727568)) (node (node (lf 12953329821) (lf 1080976068271767624) (lf 12953329821) (lf 12953329821)) (node (lf 14430134471) (lf 134155384815708) (lf 14430134471) (lf 14430134471)) (node (lf 14020102025499227422780) (lf 13959397436) (lf 14020102025499227422780) (lf 14020102025499227422780)) (lf 16913031292))) (node (node (node (lf 684626317392527492) (lf 8043483061248158040088) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 9076653869361651925158) (lf 6376095756) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1925315) (lf 882806686598234124) (lf 1925315) (lf 1925315)) (lf 3440925)) (node (node (lf 14161436819) (lf 1080949679992668188) (lf 14161436819) (lf 14161436819)) (node (lf 1630403) (lf 860285396503117862) (lf 1630403) (lf 1630403)) (node (lf 1135039063198040268) (lf 1098959680724238356) (lf 1135039063198040268) (lf 1135039063198040268)) (lf 3375457)) (node (node (lf 51129505521677) (lf 119860592590926) (lf 51129505521677) (lf 51129505521677)) (node (lf 131405666967755) (lf 114362363404356) (lf 131405666967755) (lf 131405666967755)) (node (lf 16577880247) (lf 936849889508655154) (lf 16577880247) (lf 16577880247)) (lf 878307490654584856)) (node (node (lf 10847144907794593103878) (lf 8855419052257054507084) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 51133398278219) (lf 7305577260705321746440) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105535) (lf 1098986069003305028) (lf 2105535) (lf 2105535)) (lf 1116999922186387510))))) (node (node (node (node (node (lf 155655) (lf 1116999922454822970) (lf 155655) (lf 155655)) (node (lf 1035923583015338118) (lf 8265105228598277226574) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 67626072629275) (lf 801715503818375176) (lf 67626072629275) (lf 67626072629275)) (node (lf 2023663) (lf 1098992671576195142) (lf 2023663) (lf 2023663))) (node (node (lf 1138699) (lf 102264782405656) (lf 1138699) (lf 1138699)) (node (lf 4362543159) (lf 105013292859412) (lf 4362543159) (lf 4362543159)) (node (lf 7852597349) (lf 1044936275599491084) (lf 7852597349) (lf 7852597349)) (lf 3490079)) (node (node (lf 10182728842672787832836) (lf 8043699236229295472668) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11953832472922519257092) (lf 1004410480183771174) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7449731119) (lf 111055640805412) (lf 7449731119) (lf 7449731119)) (lf 3514795)) (node (node (lf 85835946946058649289785356) (lf 119861129461846) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 8781650092566125297862) (lf 122608700588100) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2039929) (lf 1044932977064640562) (lf 2039929) (lf 2039929)) (lf 963859940656201752))) (node (node (node (lf 1089541) (lf 1008919579315667022) (lf 1089541) (lf 1089541)) (node (lf 1974417) (lf 122609640030271) (lf 1974417) (lf 1974417)) (node (lf 53332555702301) (lf 7231952413996934955016) (lf 53332555702301) (lf 53332555702301)) (lf 17249050873)) (node (node (lf 1171471) (lf 8265006119719660945432) (lf 1171471) (lf 1171471)) (node (lf 1116998273120780440) (lf 1004413777510744084) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 7986798631) (lf 127550328897548) (lf 7986798631) (lf 7986798631)) (lf 3350935)) (node (node (lf 12282159251) (lf 119858445107246) (lf 12282159251) (lf 12282159251)) (node (lf 127007486173319) (lf 127558314950698) (lf 127007486173319) (lf 127007486173319)) (node (lf 202318730371176) (lf 111055640952868) (lf 202318730371176) (lf 202318730371176)) (lf 3539313)) (node (node (lf 778255) (lf 8855301942174068244526) (lf 778255) (lf 778255)) (node (lf 1008921229322190992) (lf 1098987173548294214) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 141303956283577) (lf 8560172056890246201400) (lf 141303956283577) (lf 141303956283577)) (lf 1008895937198424092))) (node (node (node (lf 1006706695) (lf 7084252365015470014480) (lf 1006706695) (lf 1006706695)) (node (lf 7852236851) (lf 114362028195848) (lf 7852236851) (lf 7852236851)) (node (lf 70925010313249) (lf 7453376393276635529224) (lf 70925010313249) (lf 70925010313249)) (lf 3318163)) (node (node (lf 18143082815497) (lf 9298140881439586730008) (lf 18143082815497) (lf 18143082815497)) (node (lf 68723570860061) (lf 122607492284452) (lf 68723570860061) (lf 68723570860061)) (node (lf 13282196222757368004680) (lf 936846588960456724) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3375433)) (node (node (lf 10268893321) (lf 131953878499386) (lf 10268893321) (lf 10268893321)) (node (lf 99740291179273090748661770) (lf 882806688410271800) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16577896691) (lf 127557308317732) (lf 16577896691) (lf 16577896691)) (lf 3383707)) (node (node (lf 2214830097) (lf 9298077853035035983936) (lf 2214830097) (lf 2214830097)) (node (lf 1728661) (lf 127557309030504) (lf 1728661) (lf 1728661)) (node (lf 16980598971) (lf 114362363183164) (lf 16980598971) (lf 16980598971)) (lf 14362632278))) (node (node (node (lf 1122313) (lf 7527136352371890192400) (lf 1122313) (lf 1122313)) (node (lf 30239992635415) (lf 101161445556236) (lf 30239992635415) (lf 30239992635415)) (node (lf 106994141370981130044981282) (lf 101158828146700) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3522833)) (node (node (lf 5570224147) (lf 7600842270470639566876) (lf 5570224147) (lf 5570224147)) (node (lf 96718788228421268288241696) (lf 14966980644) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16980517099) (lf 1044916484390223892) (lf 16980517099) (lf 16980517099)) (lf 3277139)) (node (node (lf 12550643867) (lf 16107044936) (lf 12550643867) (lf 12550643867)) (node (lf 14027432139) (lf 13960208444) (lf 14027432139) (lf 14027432139)) (node (lf 16980549861) (lf 13959135274) (lf 16980549861) (lf 16980549861)) (lf 963877532305375248)) (node (node (lf 12953329809) (lf 1008926169741606984) (lf 12953329809) (lf 12953329809)) (node (lf 2040023) (lf 74770817318920) (lf 2040023) (lf 2040023)) (node (lf 1056887) (lf 134148203970620) (lf 1056887) (lf 1056887)) (lf 1008913530592428078)))) (node (node (node (node (lf 1138821) (lf 1135012670153392192) (lf 1138821) (lf 1138821)) (node (lf 1433647) (lf 8265123247394833252438) (lf 1433647) (lf 1433647)) (node (lf 1126021967331868874) (lf 891787497707962376) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 1827007) (lf 114362766032970) (lf 1827007) (lf 1827007))) (node (node (lf 5033385995) (lf 113259898847256) (lf 5033385995) (lf 5033385995)) (node (lf 66524816023607) (lf 122605478952980) (lf 66524816023607) (lf 66524816023607)) (node (lf 7852564517) (lf 134148203708428) (lf 7852564517) (lf 7852564517)) (lf 3260709)) (node (node (lf 10268876933) (lf 8043708243428550230044) (lf 10268876933) (lf 10268876933)) (node (lf 13758931077) (lf 1004418176765280294) (lf 13758931077) (lf 13758931077)) (node (lf 16175194287) (lf 114361155076132) (lf 16175194287) (lf 16175194287)) (lf 3342691)) (node (node (lf 87971467575444) (lf 138552827412566) (lf 87971467575444) (lf 87971467575444)) (node (lf 8781650092016033906830) (lf 1098986074036666436) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13872528070710259515496) (lf 1098976173398655026) (lf 13872528070710259515496) (lf 13872528070710259515496)) (lf 1080971123154092056))) (node (node (node (lf 4630585349) (lf 1008923977362178134) (lf 4630585349) (lf 4630585349)) (node (lf 133603213631667) (lf 74773166325768) (lf 133603213631667) (lf 133603213631667)) (node (lf 12839366271999406604316) (lf 8560117987306438590472) (lf 12839366271999406604316) (lf 12839366271999406604316)) (lf 17249018097)) (node (node (lf 5301723143) (lf 7896125281440327368728) (lf 5301723143) (lf 5301723143)) (node (lf 94905178124558541550665754) (lf 1004418175557320724) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15638257863) (lf 882786895388770324) (lf 15638257863) (lf 15638257863)) (lf 3473729)) (node (node (lf 14429905047) (lf 138550143057966) (lf 14429905047) (lf 14429905047)) (node (lf 1035945575395639430) (lf 122607492366386) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16175194345) (lf 134148203708452) (lf 16175194345) (lf 16175194345)) (lf 3252619)) (node (node (lf 1319055) (lf 9150449851752004452406) (lf 1319055) (lf 1319055)) (node (lf 1728595) (lf 945866978798223434) (lf 1728595) (lf 1728595)) (node (lf 17249018089) (lf 8560181064089500958776) (lf 17249018089) (lf 17249018089)) (lf 11678277678))) (node (node (node (lf 4764917767) (lf 105562780467216) (lf 4764917767) (lf 4764917767)) (node (lf 4094107685) (lf 122604674056200) (lf 4094107685) (lf 4094107685)) (node (lf 1585337444088922144) (lf 114358336847880) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 3178761)) (node (node (lf 1224996691971784712) (lf 105563585773596) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 8389107741) (lf 12818284580) (lf 8389107741) (lf 8389107741)) (node (lf 136355080093924) (lf 7231952420594004721684) (lf 136355080093924) (lf 136355080093924)) (lf 3244363)) (node (node (lf 12416393365) (lf 113262583201856) (lf 12416393365) (lf 12416393365)) (node (lf 113813212455051) (lf 909828286174543928) (lf 113813212455051) (lf 113813212455051)) (node (lf 16577880243) (lf 909818389160345638) (lf 16577880243) (lf 16577880243)) (lf 1335363)) (node (node (lf 4362346521) (lf 8265123235300205346880) (lf 4362346521) (lf 4362346521)) (node (lf 2007189) (lf 115455097012306) (lf 2007189) (lf 2007189)) (node (lf 16846119099) (lf 1098986069003108412) (lf 16846119099) (lf 16846119099)) (lf 15033720928))) (node (node (node (lf 9739988966106397196292) (lf 8265060158517142978576) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 101717107957927) (lf 107758515421196) (lf 101717107957927) (lf 101717107957927)) (node (lf 1876163) (lf 13958938636) (lf 1876163) (lf 1876163)) (lf 3375385)) (node (node (lf 10134659219) (lf 8265006121918684200988) (lf 10134659219) (lf 10134659219)) (node (lf 17248559289) (lf 127556167467044) (lf 17248559289) (lf 17248559289)) (node (lf 1974501) (lf 8560172037099036901396) (lf 1974501) (lf 1974501)) (lf 3539287)) (node (node (lf 12550627467) (lf 117661435084876) (lf 12550627467) (lf 12550627467)) (node (lf 1695823) (lf 14966030396) (lf 1695823) (lf 1695823)) (node (lf 8121147447) (lf 909835981346619434) (lf 8121147447) (lf 8121147447)) (lf 1116999919636250640)) (node (node (lf 319523) (lf 1135030259721961544) (lf 319523) (lf 319523)) (node (lf 16711868569) (lf 74772964802568) (lf 16711868569) (lf 16711868569)) (node (lf 974959) (lf 9002902928456405270596) (lf 974959) (lf 974959)) (lf 107214598111286)))) (node (node (node (node (lf 1138823) (lf 119859854393416) (lf 1138823) (lf 1138823)) (node (lf 16040452263) (lf 9298167939321234718810) (lf 16040452263) (lf 16040452263)) (node (lf 9224371956382669815962) (lf 747672308961034248) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8658067553) (lf 1044950576230367314) (lf 8658067553) (lf 8658067553))) (node (node (lf 111061010333835) (lf 131951596797976) (lf 111061010333835) (lf 111061010333835)) (node (lf 8120639513) (lf 122605479100436) (lf 8120639513) (lf 8120639513)) (node (lf 15638241477) (lf 1098986069003108364) (lf 15638241477) (lf 15638241477)) (lf 3326247)) (node (node (lf 3691192343) (lf 9298140883638609985564) (lf 3691192343) (lf 3691192343)) (node (lf 47834057990151) (lf 1099000915765919782) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040714415) (lf 101159096746020) (lf 16040714415) (lf 16040714415)) (lf 3342697)) (node (node (lf 10738704532) (lf 138553095848026) (lf 10738704532) (lf 10738704532)) (node (lf 132506252353743) (lf 114362498408518) (lf 132506252353743) (lf 132506252353743)) (node (lf 13872528070710125199416) (lf 114361557811256) (lf 13872528070710125199416) (lf 13872528070710125199416)) (lf 878297595318222876))) (node (node (node (lf 2483200005) (lf 1117015865977405536) (lf 2483200005) (lf 2483200005)) (node (lf 1089973376418857106) (lf 860288693024784392) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 778331) (lf 114358336585736) (lf 778331) (lf 778331)) (lf 17248821441)) (node (node (lf 11745239183) (lf 7896134288639582126104) (lf 11745239183) (lf 11745239183)) (node (lf 137451705688242) (lf 1044957719029415956) (lf 137451705688242) (lf 137451705688242)) (node (lf 16577781959) (lf 1044916484390027284) (lf 16577781959) (lf 16577781959)) (lf 3178821)) (node (node (lf 18143619751945) (lf 113261912113206) (lf 18143619751945) (lf 18143619751945)) (node (lf 57729259986953) (lf 1004411580500721714) (lf 57729259986953) (lf 57729259986953)) (node (lf 2105585) (lf 107758314094628) (lf 2105585) (lf 2105585)) (lf 3506553)) (node (node (lf 1269903) (lf 8855301948771138011194) (lf 1269903) (lf 1269903)) (node (lf 12470512451469747699730) (lf 1044957722653294666) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 2056315) (lf 8560199078488010473528) (lf 2056315) (lf 2056315)) (lf 12483584058))) (node (node (node (lf 11208302727) (lf 117657408552976) (lf 11208302727) (lf 11208302727)) (node (lf 7852204069) (lf 1099000913752653832) (lf 7852204069) (lf 7852204069)) (node (lf 843877) (lf 1044909887320719368) (lf 843877) (lf 843877)) (lf 3326217)) (node (node (lf 10805715081) (lf 117658213859356) (lf 10805715081) (lf 10805715081)) (node (lf 516143) (lf 107758515421220) (lf 516143) (lf 516143)) (node (lf 8255266891) (lf 828743701471100948) (lf 8255266891) (lf 8255266891)) (lf 3359055)) (node (node (lf 6789122479188201341064) (lf 131954281152576) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 8634058123378647646346) (lf 1044957721445335096) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 2007157) (lf 936857585284857894) (lf 2007157) (lf 2007157)) (lf 13087408144)) (node (node (lf 6510092321) (lf 963882476215304264) (lf 6510092321) (lf 6510092321)) (node (lf 12618104422856248672326) (lf 127550328922204) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 68727329235005) (lf 1044946171204288572) (lf 68727329235005) (lf 68727329235005)) (lf 16644333688))) (node (node (node (lf 84122371432583) (lf 702645109585575960) (lf 84122371432583) (lf 84122371432583)) (node (lf 100617327796375) (lf 13959421964) (lf 100617327796375) (lf 100617327796375)) (node (lf 1892547) (lf 111055640805388) (lf 1892547) (lf 1892547)) (lf 3522841)) (node (node (lf 14161207443) (lf 963856087936204828) (lf 14161207443) (lf 14161207443)) (node (lf 614467) (lf 134148203995172) (lf 614467) (lf 614467)) (node (lf 2072805) (lf 114359142154260) (lf 2072805) (lf 2072805)) (lf 3277149)) (node (node (lf 1286173) (lf 136353133035596) (lf 1286173) (lf 1286173)) (node (lf 12322920488879339913230) (lf 1004411581708681284) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16712130775) (lf 1044946171204288554) (lf 16712130775) (lf 16712130775)) (lf 878297595049787416)) (node (node (lf 1466531) (lf 8265105227498765598796) (lf 1466531) (lf 1466531)) (node (lf 16711950489) (lf 6789068426640514777096) (lf 16711950489) (lf 16711950489)) (node (lf 2105591) (lf 1044949475913433156) (lf 2105591) (lf 2105591)) (lf 981891933365026870)))) (node (node (node (node (lf 1204363) (lf 138551552344136) (lf 1204363) (lf 1204363)) (node (lf 1974447) (lf 122606687084582) (lf 1974447) (lf 1974447)) (node (lf 68725718605901) (lf 909801896485928968) (lf 68725718605901) (lf 68725718605901)) (node (lf 8658034753) (lf 9003056058540317540434) (lf 8658034753) (lf 8658034753))) (node (node (lf 9887797105876965343236) (lf 819738699897421848) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 136901614297241) (lf 891817739512496148) (lf 136901614297241) (lf 136901614297241)) (node (lf 7449944167) (lf 1098989367538040844) (lf 7449944167) (lf 7449944167)) (lf 3424567)) (node (node (lf 5838921751) (lf 11677532206) (lf 5838921751) (lf 5838921751)) (node (lf 98531217821732469624815622) (lf 107758515421226) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1657395039200723048) (lf 101161244229668) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3441009)) (node (node (lf 221207) (lf 136355548954736) (lf 221207) (lf 221207)) (node (lf 123709085556881) (lf 122608834805830) (lf 123709085556881) (lf 123709085556881)) (node (lf 16712130793) (lf 7305793459875714990136) (lf 16712130793) (lf 16712130793)) (lf 85766739353628))) (node (node (node (lf 13221568645) (lf 7084234350616960499728) (lf 13221568645) (lf 13221568645)) (node (lf 3825623061) (lf 1004410478170505224) (lf 3825623061) (lf 3825623061)) (node (lf 1827035) (lf 1098953083654209544) (lf 1827035) (lf 1827035)) (lf 3219847)) (node (node (lf 13892968591) (lf 8855401009271242670104) (lf 13892968591) (lf 13892968591)) (node (lf 35738222026781) (lf 122606686879780) (lf 35738222026781) (lf 35738222026781)) (node (lf 1908841) (lf 909808493555695636) (lf 1908841) (lf 1908841)) (lf 3342661)) (node (node (lf 10330428896601853558792) (lf 105565599039546) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1663051) (lf 1099000916571226162) (lf 1663051) (lf 1663051)) (node (lf 7852679251) (lf 1044943972181000228) (lf 7852679251) (lf 7852679251)) (lf 3391869)) (node (node (lf 1826967) (lf 1080969471201968192) (lf 1826967) (lf 1826967)) (node (lf 16309248211) (lf 122609641062482) (lf 16309248211) (lf 16309248211)) (node (lf 8255135803) (lf 1044936275599786040) (lf 8255135803) (lf 8255135803)) (lf 1597512))) (node (node (node (lf 11208417415) (lf 136349106503696) (lf 11208417415) (lf 11208417415)) (node (lf 7852236821) (lf 6375637004) (lf 7852236821) (lf 7852236821)) (node (lf 843843) (lf 81367887151116) (lf 843843) (lf 843843)) (lf 3375377)) (node (node (lf 1204243) (lf 136349911810076) (lf 1204243) (lf 1204243)) (node (lf 1564847) (lf 111057050353700) (lf 1564847) (lf 1564847)) (node (lf 2056427) (lf 891794094777925652) (lf 2056427) (lf 2056427)) (lf 3539279)) (node (node (lf 6107389979) (lf 13825065032) (lf 6107389979) (lf 6107389979)) (node (lf 42336231399437) (lf 122608700391484) (lf 42336231399437) (lf 42336231399437)) (node (lf 16712114419) (lf 909828284765110314) (lf 16712114419) (lf 16712114419)) (lf 864780748316999696)) (node (node (lf 15100813469) (lf 1117004865827602504) (lf 15100813469) (lf 15100813469)) (node (lf 16577650887) (lf 1099005860212703327) (lf 16577650887) (lf 16577650887)) (node (lf 14020102025498824769596) (lf 127557308317756) (lf 14020102025498824769596) (lf 14020102025498824769596)) (lf 878301994572759086))) (node (node (node (lf 79174032212100) (lf 8264843990133075312664) (lf 79174032212100) (lf 79174032212100)) (node (lf 9076653869361651925142) (lf 14966030348) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1925283) (lf 891813885987192844) (lf 1925283) (lf 1925283)) (lf 3490077)) (node (node (lf 1220629) (lf 1116978477548503068) (lf 1220629) (lf 1220629)) (node (lf 1663171) (lf 1004400584578973734) (lf 1663171) (lf 1663171)) (node (lf 1957999) (lf 9003056024455457079316) (lf 1957999) (lf 1957999)) (lf 3408225)) (node (node (lf 33537050976269) (lf 123159127523406) (lf 33537050976269) (lf 33537050976269)) (node (lf 114912858300559) (lf 122609506746436) (lf 114912858300559) (lf 114912858300559)) (node (lf 16577781975) (lf 9002839868166017318962) (lf 16577781975) (lf 16577781975)) (lf 107212584845336)) (node (node (lf 10847144912192639614982) (lf 9298140910026889052236) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 51133398278171) (lf 936830095480487944) (lf 51133398278171) (lf 51133398278171)) (node (lf 2056439) (lf 9003056050843736145988) (lf 2056439) (lf 2056439)) (lf 1135014320695902262))))) (node (node (node (node (node (lf 155659) (lf 1135009371618508858) (lf 155659) (lf 155659)) (node (lf 1035927981061849222) (lf 8855401038958056620110) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 104576584825608357357895706) (lf 828737101985251336) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2023647) (lf 1044943972181180486) (lf 2023647) (lf 2023647))) (node (node (lf 2885787659) (lf 105563317338136) (lf 2885787659) (lf 2885787659)) (node (lf 3825655833) (lf 122605478903828) (lf 3825655833) (lf 3825655833)) (node (lf 7047258181) (lf 107756703416332) (lf 7047258181) (lf 7047258181)) (lf 3522847)) (node (node (lf 10268876947) (lf 8265060165114212745244) (lf 10268876947) (lf 10268876947)) (node (lf 97926681079912863791333380) (lf 1004411579695415334) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16175194347) (lf 828760191729549348) (lf 16175194347) (lf 16175194347)) (lf 3539297)) (node (node (lf 85837127663781805736280084) (lf 123159664394326) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8191291231262545068174) (lf 1044942878508122180) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 66528440393833) (lf 1098976173398392882) (lf 66528440393833) (lf 66528440393833)) (lf 963877532842246168))) (node (node (node (lf 872488965) (lf 1117005970372755534) (lf 872488965) (lf 872488965)) (node (lf 16174817425) (lf 122604673400840) (lf 16174817425) (lf 16174817425)) (node (lf 68725987057693) (lf 7305739390291907379208) (lf 68725987057693) (lf 68725987057693)) (lf 17249050865)) (node (node (lf 3154255887) (lf 9150449835259330035736) (lf 3154255887) (lf 3154255887)) (node (lf 136351858475160) (lf 114362028294164) (lf 136351858475160) (lf 136351858475160)) (node (lf 6912794663) (lf 801722100888141844) (lf 6912794663) (lf 6912794663)) (lf 3375425)) (node (node (lf 14429642899) (lf 123156980039726) (lf 14429642899) (lf 14429642899)) (node (lf 1035945575865442498) (lf 134148203995178) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16175194345) (lf 13959135268) (lf 16175194345) (lf 16175194345)) (lf 3195253)) (node (node (lf 86441664369572614215221262) (lf 7527109351664846848054) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1080978823360118928) (lf 1098987168514957382) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 16712114409) (lf 9002893914660080746552) (lf 16712114409) (lf 16712114409)) (lf 1080971123422527516))) (node (node (node (lf 1543577607) (lf 702640711539064848) (lf 1543577607) (lf 1543577607)) (node (lf 3422855189) (lf 122609506254856) (lf 3422855189) (lf 3422855189)) (node (lf 1585337444088922204) (lf 936857583271591944) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 3326211)) (node (node (lf 10035172900632860393480) (lf 9298167903037351002136) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 4362575901) (lf 105015708942372) (lf 4362575901) (lf 4362575901)) (node (lf 1117024664621465828) (lf 8560090972305744085012) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3490121)) (node (node (lf 12416393367) (lf 136351925076026) (lf 12416393367) (lf 12416393367)) (node (lf 99740291233316286277107722) (lf 1004410481391730744) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16846332147) (lf 134154378182692) (lf 16846332147) (lf 16846332147)) (lf 3441023)) (node (node (lf 4362346525) (lf 7896134310629814681664) (lf 4362346525) (lf 4362346525)) (node (lf 16443400389) (lf 127558315802728) (lf 16443400389) (lf 16443400389)) (node (lf 16846315739) (lf 945863679390810172) (lf 16846315739) (lf 16846315739)) (lf 14362894422))) (node (node (node (lf 13745036271623) (lf 9150449830861283524624) (lf 13745036271623) (lf 13745036271623)) (node (lf 65424633258023) (lf 122607894986764) (lf 65424633258023) (lf 65424633258023)) (node (lf 1892581) (lf 4026826764) (lf 1892581) (lf 1892581)) (lf 3178773)) (node (node (lf 3422773267) (lf 837755297430192156) (lf 3422773267) (lf 3422773267)) (node (lf 11806492703664705601568) (lf 122609640030244) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1974507) (lf 1098959680723976212) (lf 1974507) (lf 1974507)) (lf 3359063)) (node (node (lf 14698127515) (lf 16643981384) (lf 14698127515) (lf 14698127515)) (node (lf 13758980293) (lf 13959422012) (lf 13758980293) (lf 13758980293)) (node (lf 1135043461982863588) (lf 891820483057057834) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 981891930814890000)) (node (node (lf 15100813457) (lf 1117012562409111624) (lf 15100813457) (lf 15100813457)) (node (lf 1761433) (lf 882780298318807048) (lf 1761433) (lf 1761433)) (node (lf 1056879) (lf 1099005860212703292) (lf 1056879) (lf 1056879)) (lf 1080971124630487086)))) (node (node (node (node (lf 1204357) (lf 112163272884296) (lf 1204357) (lf 1204357)) (node (lf 61026049810471) (lf 9150566962934502342742) (lf 61026049810471) (lf 61026049810471)) (node (lf 999919527894007962) (lf 114358336389128) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 9445859000902036996286) (lf 1044949476316086346) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 5033517067) (lf 117657945423896) (lf 5033517067) (lf 5033517067)) (node (lf 66524279136281) (lf 860285395295158292) (lf 66524279136281) (lf 66524279136281)) (node (lf 6778560549) (lf 891820483057057804) (lf 6778560549) (lf 6778560549)) (lf 3309861)) (node (node (lf 10537312389) (lf 8043744272225569259548) (lf 10537312389) (lf 10537312389)) (node (lf 1026932878448541828) (lf 122606687322150) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16040943823) (lf 97862709297188) (lf 16040943823) (lf 16040943823)) (lf 3178857)) (node (node (lf 87971467575444) (lf 123159932829786) (lf 87971467575444) (lf 87971467575444)) (node (lf 123709085573325) (lf 1098986069003329604) (lf 123709085573325) (lf 123709085573325)) (node (lf 13872528070710259515448) (lf 9003056040948131495986) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 1116999920173121560))) (node (node (node (lf 1409392645) (lf 1080981571400237142) (lf 1409392645) (lf 1409392645)) (node (lf 837769598262853778) (lf 122604673597448) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 12839492374438441861148) (lf 9002839845076273135624) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 17249018081)) (node (node (lf 5301985295) (lf 8043699234030272217112) (lf 5301985295) (lf 5301985295)) (node (lf 94905178124558541550600218) (lf 81370236551188) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15638257831) (lf 909808493555646484) (lf 15638257831) (lf 15638257831)) (lf 3506497)) (node (node (lf 7896026202252887867526) (lf 105565330604086) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 8486466157489704943750) (lf 882810542271004722) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175145169) (lf 891820483057057828) (lf 16175145169) (lf 16175145169)) (lf 3375481)) (node (node (lf 1564833) (lf 963870381587365942) (lf 1564833) (lf 1564833)) (node (lf 50033618214931) (lf 1004418179181199434) (lf 50033618214931) (lf 50033618214931)) (node (lf 17249018041) (lf 9002902921859335503928) (lf 17249018041) (lf 17249018041)) (lf 13087653934))) (node (node (node (lf 4765048839) (lf 9664266256) (lf 4765048839) (lf 4765048839)) (node (lf 4094107669) (lf 1044940126038065160) (lf 4094107669) (lf 4094107669)) (node (lf 17248821457) (lf 1044949471886901256) (lf 17248821457) (lf 17248821457)) (lf 3211529)) (node (node (lf 1224996691971768328) (lf 10469572636) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 532543) (lf 6375833636) (lf 532543) (lf 532543)) (node (lf 136355549880550) (lf 7305739396888977145876) (lf 136355549880550) (lf 136355549880550)) (lf 3260747)) (node (node (lf 10805780617) (lf 117660629778496) (lf 10805780617) (lf 10805780617)) (node (lf 129207314800843) (lf 105015709237304) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846315731) (lf 7231952430489609371686) (lf 16846315731) (lf 16846315731)) (lf 878285499884830736)) (node (node (lf 6509830169) (lf 8855446067257749012544) (lf 6509830169) (lf 6509830169)) (node (lf 134154513055892) (lf 1044957723190165586) (lf 134154513055892) (lf 134154513055892)) (node (lf 9298289549712696230074) (lf 114362497417276) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 15033983072))) (node (node (node (lf 9740205138888510980100) (lf 9150503874056812068880) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 101717107957911) (lf 122608700391436) (lf 101717107957911) (lf 101717107957911)) (node (lf 1876131) (lf 6174310412) (lf 1876131) (lf 1876131)) (lf 3424537)) (node (node (lf 10403094675) (lf 8855301932278463594524) (lf 10403094675) (lf 10403094675)) (node (lf 1153027620231119008) (lf 127550328922148) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16980517069) (lf 9002893894868871446548) (lf 16980517069) (lf 16980517069)) (lf 3490139)) (node (node (lf 14698111115) (lf 119860458373196) (lf 14698111115) (lf 14698111115)) (node (lf 61028197556295) (lf 127556167467068) (lf 61028197556295) (lf 61028197556295)) (node (lf 7986667575) (lf 1044943972181000234) (lf 7986667575) (lf 7986667575)) (lf 878287699444989976)) (node (node (lf 352291) (lf 1135043453861691464) (lf 352291) (lf 352291)) (node (lf 2040033) (lf 1044909887320064008) (lf 2040033) (lf 2040033)) (node (lf 909407) (lf 936859786321412164) (lf 909407) (lf 909407)) (lf 918841538581725238)))) (node (node (node (node (lf 1204359) (lf 123158389325896) (lf 1204359) (lf 1204359)) (node (lf 1071961176664227982) (lf 9150666047623862812768) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 53332555817037) (lf 74770817564680) (lf 53332555817037) (lf 53332555817037)) (node (lf 8658067521) (lf 127557308317788) (lf 8658067521) (lf 8658067521))) (node (node (lf 42333143965709) (lf 136349643374616) (lf 42333143965709) (lf 42333143965709)) (node (lf 66524816023577) (lf 882810540257738772) (lf 66524816023577) (lf 66524816023577)) (node (lf 2007269) (lf 1044943972181000204) (lf 2007269) (lf 2007269)) (lf 3359023)) (node (node (lf 5838675991) (lf 9298167905236374257692) (lf 5838675991) (lf 5838675991)) (node (lf 98531217821735768226848834) (lf 101161445556266) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 8855513644349823500462) (lf 882806686598234148) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3506539)) (node (node (lf 270359) (lf 131956428636256) (lf 270359) (lf 270359)) (node (lf 123709085573265) (lf 122609506762822) (lf 123709085573265) (lf 123709085573265)) (node (lf 136905775554793) (lf 101161244262456) (lf 136905775554793) (lf 136905775554793)) (lf 837759151358033948))) (node (node (node (lf 4630683653) (lf 1117024662070427760) (lf 4630683653) (lf 4630683653)) (node (lf 8929061901273685835922) (lf 1004403881100640264) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 778327) (lf 945830694041911304) (lf 778327) (lf 778327)) (lf 9482761497348356702400)) (node (node (lf 13892722831) (lf 8043708241229526974488) (lf 13892722831) (lf 13892722831)) (node (lf 1126004372998078618) (lf 1098983322371915796) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16577781927) (lf 1098959680723779604) (lf 16577781927) (lf 16577781927)) (lf 3195205)) (node (node (lf 31337759285257) (lf 123157516910646) (lf 31337759285257) (lf 31337759285257)) (node (lf 57729259970569) (lf 114362028539954) (lf 57729259970569) (lf 57729259970569)) (node (lf 1974481) (lf 1044942872669356068) (lf 1974481) (lf 1974481)) (lf 3539321)) (node (node (lf 1564827) (lf 918836583665827898) (lf 1564827) (lf 1564827)) (node (lf 12470512453668770955282) (lf 1098989367538212938) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 8389615707) (lf 114361558073400) (lf 8389615707) (lf 8389615707)) (lf 12886237248))) (node (node (node (lf 13355786375) (lf 119856431841296) (lf 13355786375) (lf 13355786375)) (node (lf 7852204053) (lf 81370235961356) (lf 7852204053) (lf 7852204053)) (node (lf 876645) (lf 9003056017858387312648) (lf 876645) (lf 876645)) (lf 3178765)) (node (node (lf 14026940553) (lf 119857237147676) (lf 14026940553) (lf 14026940553)) (node (lf 1581247) (lf 122608700391460) (lf 1581247) (lf 1581247)) (node (lf 7181262891) (lf 8560117993903508357140) (lf 7181262891) (lf 7181262891)) (lf 3440975)) (node (node (lf 1269787) (lf 136352327729216) (lf 1269787) (lf 1269787)) (node (lf 8634058124478159274122) (lf 1099000916973879352) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8389599349) (lf 114360350113830) (lf 8389599349) (lf 8389599349)) (lf 878297594512916496)) (node (node (lf 10805813401) (lf 981896874993221704) (lf 10805813401) (lf 10805813401)) (node (lf 12618104422856248672278) (lf 127558314950748) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 14020102025499227619388) (lf 1098989367538040892) (lf 14020102025499227619388) (lf 14020102025499227619388)) (lf 16644595832))) (node (node (node (lf 84122371432581) (lf 7526974227183351070744) (lf 84122371432581) (lf 84122371432581)) (node (lf 135801968418983) (lf 14966980620) (lf 135801968418983) (lf 135801968418983)) (node (lf 1892515) (lf 97860561813516) (lf 1892515) (lf 1892515)) (lf 3244315)) (node (node (lf 12013756563) (lf 981870486714122268) (lf 12013756563) (lf 12013756563)) (node (lf 680003) (lf 134155384815652) (lf 680003) (lf 680003)) (node (lf 1876173) (lf 1044949472692207636) (lf 1876173) (lf 1876173)) (lf 3342685)) (node (node (lf 51129237069845) (lf 138552156323916) (lf 51129237069845) (lf 51129237069845)) (node (lf 100949364644899552838074382) (lf 909834883244310596) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16712130743) (lf 1098989367538040874) (lf 16712130743) (lf 16712130743)) (lf 878301993096364056)) (node (node (lf 1315106069256880132) (lf 9298122895628379537484) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 136354475983000) (lf 666607515668217864) (lf 136354475983000) (lf 136354475983000)) (node (lf 2105583) (lf 1098992671441977412) (lf 2105583) (lf 2105583)) (lf 1008913531129298998)))) (node (node (node (node (lf 1597579) (lf 963882483530252364) (lf 1597579) (lf 1597579)) (node (lf 16174669969) (lf 122608700391487) (lf 16174669969) (lf 16174669969)) (node (lf 51133398229021) (lf 1044909887320309768) (lf 51133398229021) (lf 51133398229021)) (node (lf 8657969249) (lf 1099005860212703324) (lf 8657969249) (lf 8657969249))) (node (node (lf 9887797112474236461066) (lf 9150404799263056248856) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 136902151184537) (lf 891794096455729172) (lf 136902151184537) (lf 136902151184537)) (node (lf 7986815079) (lf 13959397388) (lf 7986815079) (lf 7986815079)) (lf 3506487)) (node (node (lf 10268893331) (lf 112161863598126) (lf 10268893331) (lf 10268893331)) (node (lf 98531217821735768159698950) (lf 122608834625578) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 202317723713640) (lf 1044936275599491108) (lf 202317723713640) (lf 202317723713640)) (lf 3457393)) (node (node (lf 221199) (lf 138554572243056) (lf 221199) (lf 221199)) (node (lf 132505178579089) (lf 1044943978019749958) (lf 132505178579089) (lf 132505178579089)) (node (lf 16712130745) (lf 7453367412465659838520) (lf 16712130745) (lf 16712130745)) (lf 107212853280796))) (node (node (node (lf 13221666949) (lf 7526956208386795044880) (lf 13221666949) (lf 13221666949)) (node (lf 7852204083) (lf 891817738707189768) (lf 7852204083) (lf 7852204083)) (node (lf 1827031) (lf 7305793433487435923464) (lf 1827031) (lf 1827031)) (lf 3227907)) (node (node (lf 7600842263877932630150) (lf 9150548914451132366872) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 68723839311931) (lf 12818137124) (lf 68723839311931) (lf 68723839311931)) (node (lf 66528037642313) (lf 1098959680723828756) (lf 66528037642313) (lf 66528037642313)) (lf 3162439)) (node (node (lf 10330428900450345598984) (lf 12482838586) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 50033081294923) (lf 105015708975160) (lf 50033081294923) (lf 50033081294923)) (node (lf 7852679219) (lf 111056849027108) (lf 7852679219) (lf 7852679219)) (lf 3416479)) (node (node (lf 1564815) (lf 1116998268757803072) (lf 1564815) (lf 1564815)) (node (lf 8929206034056095482002) (lf 13960208476) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980599027) (lf 1098979471933538360) (lf 16980599027) (lf 16980599027)) (lf 13691543628))) (node (node (node (lf 13355901063) (lf 138548129792016) (lf 13355901063) (lf 13355901063)) (node (lf 7852040213) (lf 14965571596) (lf 7852040213) (lf 7852040213)) (node (lf 843811) (lf 882786895388639244) (lf 843811) (lf 843811)) (lf 3440913)) (node (node (lf 1812111379) (lf 138548935098396) (lf 1812111379) (lf 1812111379)) (node (lf 1581121) (lf 122609103093796) (lf 1581121) (lf 1581121)) (node (lf 1925323) (lf 909808493555843092) (lf 1925323) (lf 1925323)) (lf 3162451)) (node (node (lf 85232590957988797898440714) (lf 14362001480) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 51132458688525) (lf 108864469516348) (lf 51132458688525) (lf 51132458688525)) (node (lf 16980549875) (lf 101161244229674) (lf 16980549875) (lf 16980549875)) (lf 107212047974416)) (node (node (lf 10805780625) (lf 981897974504865864) (lf 10805780625) (lf 10805780625)) (node (lf 14430036119) (lf 1099005867393450088) (lf 14430036119) (lf 14430036119)) (node (lf 16980599029) (lf 134154378182716) (lf 16980599029) (lf 16980599029)) (lf 107214061240366))) (node (node (node (lf 83572078723204) (lf 9297861658262689251352) (lf 83572078723204) (lf 83572078723204)) (node (lf 9076653869361651826838) (lf 127558314950668) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1990851) (lf 909828284765110284) (lf 1990851) (lf 1990851)) (lf 3359007)) (node (node (lf 1677893651) (lf 1134992876326420508) (lf 1677893651) (lf 1677893651)) (node (lf 1728707) (lf 1004403883113906214) (lf 1728707) (lf 1728707)) (node (lf 7584211023) (lf 828753594659684388) (lf 7584211023) (lf 7584211023)) (lf 3440993)) (node (node (lf 51129237020685) (lf 131955220676686) (lf 51129237020685) (lf 51129237020685)) (node (lf 131405666967751) (lf 945863680263340100) (lf 131405666967751) (lf 131405666967751)) (node (lf 16577781943) (lf 882803388063383602) (lf 16577781943) (lf 16577781943)) (lf 918823944382414872)) (node (node (lf 127005875298439) (lf 8855446073854818779212) (lf 127005875298439) (lf 127005875298439)) (node (lf 67626206978123) (lf 666607517815701512) (lf 67626206978123) (lf 67626206978123)) (node (lf 2056431) (lf 8560199086184591867974) (lf 2056431) (lf 2056431)) (lf 864793393975787578))))))
set_option maxRecDepth 524288 in
private def p22375 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c7a36cc7210db11ba639986e88e171cfc39e46a38e7e1a8a341c7450d05191e3a286468dcf1d1437346d58e8a1b52350c7450d411a6e3a2869a8e131c6439446f58e321bd20afc72d02bd1bce39686f28d9b1cb436644658e72119231cc7390c711b7e39c86de8be31d2c2f846878e9217c2342c7470be11a0e3a185f089b31c5c26c44658e121192340c70b08c9069e34281a68cff1a0c0d346798d0e069a33bc681034d191e33f81a682bf19dc0af40098c8e0022320c641001118fe31f80088c7318e4004444b839210cc22586fd0e7e19e40ac81870e7a16e42ec86fb0e8a1a8412582ad85a20ab2157c2d1055d0f5621b83d487af10dc1eb43d9886e0f621bbc43906ed0dd621c837486870bd41a1434785ea0d1a1dbc2f7076d11262198448888f10cc2234ead887a3ab2754c1d51d51142616c8508810710f404142ef85ae0bba75bc1d31cf9392e3118e4a9cdf154c7374e4385e6390a723c2f91c8d394621e8e50842f0b7410b438d88820e32187c2f9061d103621e840c86af0bf41ab435185fa0d42453c1f5114d0e1e2208386870b11041c2438b88820e2a13dc2db04f509fe16d827e85030b6c14042b585b20ad2159c2d90565081e0f98206840707cc101420983e60822117c1f5045d08ce0fa8232877f0bfc1df420183e60802196c2fb06590f8621f83e084f30b6c13c427d85b609f211bc1f5046d08c60fa8230846b07d411a432b85f60caa193c2fb064d0ca617d832886a70bf41a9435585fa0d5220ac43d0829104621e8410881f10f42074413887a104a717c2fd1c5d114e21d8452865f0bec197419583ea0652364c2db0d913ad637f866f8e6619ba102c4b904093ace01b83089d6311cc2b346eb8e0a1baa34ec7330d393abe0b2818a8e571aec3954ead82de020a197c06109720cba184c2f106113aae23a801b1cb53aa6219862308913a9e4a48889051624c2752c5c30bc53a8e24884cc9d43075474c4e9f83be0552284c5c505691136219844c8a0f142428384829d3b0b6c09182789d3716345ffc6ff0e631ccc3984bed97da221c146888297db0a5c147892e97c33a6c5f6818103062f825f6cbff02fa2fb274dcbf717ca05fc61c4e998866188c2248e4d05cd0ade16c82b69d2f06a40d981549d2b004c00d80788e27005c03c44b7896e12cc30742ef8c560bba329c7130df2194a749c03b029601fa388c27f024604a403f470d83e612bc101469785ae078417745418e221a5a252c0a70425099e252854104ce11940fe86490e190ae616c82b89d230b642e282b89d1f05940c84e8d8c22155c2ec4e81890e1312501ce81112527fe19b8487061127ee4fd8a03083227fa745c2d90a8e152415a46bb8df21aea744c6bd0cd71a943354e8788e211cc2e74e31897238c2742c491095e1702741c2d70c6a07a41774e8184322204110883b04462254219861f03a6192c2258e8102ca05c4438841b11213a0621982211076074c11188950c3e0b5c10c88810c96112c15c85c50b9a226420c88908c97187c280864a9cff185c1724e7d8866187c2254e7b8b8218943074e7985f6110421f832e9cef085c04880bd06a539d60ef8e73816e036a2adc4830ab613ea738cdf309163862737c0fb077d09a616982689cdb193c35b4e6b805a009c6484e4b859e392a734c02d060d08160f98061042a0812733c7450d2d39960d781bf01b5398e37e8e618e7e19e272fc7110da917062e085bf0905397627085169cb707cc1024e3183e638c272cc2d705dd395e24985610991395624985a90991394e28085228713110405e83889ca3171c1de84109c9f10cc0ea8e4b0896393635787038e0a1c0a725c1d505d1392621e82d90b9a183a723c03f061d39162b085e2832b154c07d82328327064c0d481949c87129c027831c9c8338a439dc06f0d16193e39d864e9c7f1b9c3a2866c9c7b18ec35a430385e20c0a185c2f106151b262c0812d04f907de36487390d6907be01981ef091e07da71dc1c9034e112433f87450df519a638c86689c731b2439c86568b2f165c2d0860e8dcb045c2b5813f0b26167633987050e69020e2e184108103020c005808081df16742d6860e81db03bc07681c08d271b9434943898a2a0e2271bc4410a2a0e3234ac4410711192632486948e231d1438d46bf8e721b2231dc63b0d7d1c3e35f86e58e721c3a321c6430dc91b46262863d8c7a1c42360c63d0d81191632286d08cc31ce4349412b8e02049e3908660824b049c0958022824304a40928022823f048408f80229c6b170c0b384109c67029c0664e3180c2081a173c2cf05cd26b6280861f086a074c225864b8e02192c38f8520914f03c4119489f913e0a4c142893a913f255c144892e9137227c45382950512226a453c89f135a0a1c453489f85260a14148889e9b6706ac0d98190845b059411682b29b3f367c6d1835d1b65367e1af83611b3d38be0b1816706a938b6242858b0ab138ae0d681b5032136fe6df825b1a3938a60f581f69c4f07cc239822d041135f66be8e291c4d388e7118e2b047209346864e2b9b0208ec6934e299c5234b411d8d869afb35f41288239049a344a714c23f04aa3422713ce271afb35f4122825b1a0d35f669082411af9389e68a8d790492366a712c29105261e3a711cd7b1a3609046ca430585e20c12710c1d505c9) (ReplayFast.packedGroup 6 0x119c1014fd58e1a2a2276cc4d706891a7e238835284d709ac76c869e9fa72efc0bf8aa69fa30fec4824fcb95123f2c1874fcf887202bc0d34fcd80e2193e327868b1c513f2e16d82dd001608027e4c603036e0f042084fc785b60b7425c806104111c3616d82dd0e193f16044868f0cb2028218bc4a1062d3f0e02b832c9f8302240504fbf829a0aa27dec4df09f53eee01e830e9f7315241184fb7810e0282152c2db05ae05342d582a49f270cd4250804b06392c462fd8609079216ca580c0391f252aee55d82a2825704ac7cb4afb87e60a8255dc5fb05b6182416b8b110b652a265448afb157609045804b11829a0a82544c2d905b608c47b8854915122c4412f8aba9f6b0b6c16e805504013ece28085208e8f0e643a34fb185921c62168c2d10b721a0a4d9c2c3059226ca77fc62103a23bfa7d7c03906063c467888e288a9b15442a64fad8b72176a7d5ccd31b76097c68d4fa98c66079c1d084529e5f02bc7974fa783b20642182c049005a01c473683049f4b045c30d8fa3839e3e8609d866f0dfe11327cfc1710b9a10422ecc6150bb13cde0e7806b1e6d3b3e76782e89f3b05642dc82ac9f3715fc1404f99882e0cfc7064f9783a611327cac1170ad60f5a7c9c48f061138ce71985dc9f231cc438b85931f1f17b428d40f9851e03e2135c28f022a15b41354f8d897e26827c5c12d07c121fe20c887e9f13073c09f4f878ad6163a07cc1151f0d03d607c80f5038124562118425082e24527c3c61b1e33073c78c4f85839a0b2430b829105c93d1616c816503813d060b282b89e7301ac7a24e279c4e3d0278bcf171e72008a7c1c515017a0e2a7c0c163069b02e41a646a39ee235f2157c2af0d461aa27b1cf63060d3b360ea8ecc90c70a144314f3f83ba3a3a3a4c0970e9113463418f3e899f133c23384d08e87025c0e287431eff04ac0654f7d823a15bc0d3869f04d10436083810d004519fe33f80ca9d7f074c75f4f3d838a04040358f3d02813dee24b85669ef301240fe4f7780d604fa7bac1c90e853dce2db85da8db31b643804f7181e208ba2ecc4491c661762720c6151c813dbe1158d829edb0bfc17e840e9ed7005c0884f6786963d9a78ecf1d0dad3da633c86dc9ecf17cc2fb8413036a1a52225c42708953d9604e865b0d793d8e2628f618c7a1ada7afc4191d513d7602b8e929eb700ec4ff80229eb319bc7abc6ab05d13d560f4863508a53d4e0f38f518c52114a793c1dd1e4d3d3e14c8e8283130b9c0c4867d0d5d3d3678883089dd718a47754f4b867a0e227a4c09719113d1e0b0816300453d1608a813e9e87059c0c84f4184ea08ca33fc1270cfd3cfe38d85209e7b3c4c0664f3b82ca3a4279cc1610212063a79bc44d1d6a050279acedb05d13cce1f880808af315e43074f31867e3cbe28283728a9b153430742118a0a0842796c1db1d1d3cae01980a08e93029c28087489ddb0b2c7764f2985963a62793c63308a53c9630b8f2385ce176c790c70b0d513c7e3428f1d8dd20f6278dc06b01993af675e85209e33113475a813e9e2f043c0c64e3b8c3e38ec75b4efb8c423bea78ac6291dbd3c4e337865e833f067c77f4f118d221af2760c06b1d813c3e1728ebb027d3c36090827e9e1702bc1ba4e99838e3a62784c5cd08293c1e27684829e0b048c13e4ecb89fe3b2a781c0a906ea0cd42914f01814e3bfe1738ecf01953bf62808efb9da63b867618520880f184c214815b0b6e0cfc2ed8ee1080d3a662138e989df305742034ef7824609fa77ac0551cb53bce2578e5a9de3054c0404eef822e04fa776c61705cd3bae0ee84529dd3059c2094ee789720cb2772c1b501b53b8e0ad84210b6e101a770c6c70e813b7e0f3839d08a53b761738edb8d5e3b66381844c9daf075c76ac10b03190d361a680948a4b05c42e684128a3f14942f3851e9da7071c768c62105cd3b3e33186ae9d9b188c1734ecb81520dca75fcebf01993b2609380cc9d8f124c2664ec58e2e148a731c1891cc61122761c6b10e493b060678ebf824e1c042264ebd9cfe113275dc6730d5d0ce618983389d7327fc03e4e85889239fe38187229ca7394c332c665019939de11080809cd3035c0404e4f8a0a084a722c6430d7139062248e3b8bb638ce38586fc9c430b943578703089127fe0288053038126b624884c88e97069c343474981961484332c6650e491d1e285838a80f3005403c4745815203323a1c615084e112239fc0fb0aa608d22adc4970ab51cf62198e3a8e73105c4d6471185b61c42133c1ed04cd1cce17e8e768e5b00ac7204729859e393a390c02d13fd129616a84a48e3f07cc7424719859e39fa382c2f11cd11be63128e4485d30b3c174421185aa08421a4c2f506911bbe0e88e32845b0b6c116431785e60c5a18ec2f3063909ae169826a83fb07b40fe41fb83da07ea109c2d504250d1617a83448d670b3c71042e5859e0b92171c2cf05c50b8616782e0860f0bc418343b585ee0ed218cc2f306310c6e179831a863f0bcc18f43b185ee0ec21d9c2f70765101e21a840686e710e41b946798d6619e2358c6b30d6119d635986748ccb1acc33241a78e0a069a33ec7050cf91b6e38286da8d8f1c1437746638e0a198a352c7050d8d19ce382867280131a9400446918d4a1a4232dc6a50cb5195635286548cb31be432c47178e42)) (q (ReplayFast.packedGroup 6 0x1a2333c04f094e0c6a034c06914fe10ac5da835f17ad10ae1ac8ff080d310ac5c580690e522e8c53f843f036206e421e844107820f2c5eb8bcf156a06340bf8667176a0fec486890f062623da333c43d08820d9c1a884691f7501a62158b8b00d22ed45eb8a7f036206e41e58ab5031a05fc5e3843f08820d8c4808903118223c41898ba280d329fc528802708562e2c5ef8667036206e421e82f501122f5c1e083cb179e2ad40c6853d07f6038c0bf87a311ee0edc03486418c861902215c42b006629fa508cbff0b2510ae215843b087e199c09888c688572f7c508853d0856122c18586b90e121af432d855917ae10f422083fb08422ed426f835714fe02140504a1197be10fc21e8a1088572f7c21f843d085628465e782ff1cde2cec1e2824b1569228e374867688572f5c5ef848b06161ad436f853d076e038c33383b10d722d5445186f50e12122c2158fa50ab1231e2c283f690ef015c73c4729887e11042ee466794fe284433383c3179d199e1e483cd17ae231c5da83fb10ee06e476b8b8b0066022417a8729087e10f42208ab502fe038c3d1890d020a23dc33383130c722e8c0218328942328445eb4b7186ba0c2a5aac25116e128465ef8a1116aa2ad2508ca11118e2ed41af8bdf01120f2c5c5848b11721af432d80a103062dc2508c02f0066284455a4f11837a10fc3038441065e0c9c13f847304653a26071810496ab09745b84a1187962e2a463cff106ca2f1a056c0ab015a18e243bcbd710ee10ec21e887f118b06c40dc8190918710fc21e8ff6918310fc21e8441064e0ca4238801506ad22fe01c88bb9e220c2a45cc361061521de43b86010bf23a2243dc281054d21de5b88bd7087606c40dc843d156a063c0c0887d10f6105c27c8876914717545b8487f90fe228c46184271189228e20d8421118d1ca62fc843b087e06c421e872916aa284445c88bb17ae106446090010ac222fc1498e591145400630085f90bc53ff67f88bb4842302bc10849f7887e10f44f9841913ed28463948a111ffa2ad27ffc3a509de0ea27fecb5504a62bc2508cbd7087e10f40858a1111aa106c4c24a1182162f5c30085f9087610fc21e8a0d122210845088e89879a178a456ce8902091ca639484f30e520894220843b074a2f1a394c729087611041d18bc68e5322b43944ffb8c463fe60ea8f349dab1ab438b851e917b3b1417448ad89f222b245ace7f0a4522b65b881b103723b5421f88d5059a263243cc1970899210631082e28e5310fc21d88bb087a22e41418841117a088c45186230e52105c20c88ad09f22302420c43f087622ec30f8441116a13fc21e88b9050606c40dc85230e461c9438186b11c96228c11088411d6e106c0c888789d8b3b143564a6b94d63fe452c825914bd3fe653583cd1506096c52f4ff785fe39ba7fac22105553fce538832f14c13fc621e84411fdf137c1a845dd80ae0ca20cfc6150bb906262148097038a184c165819f03113fb62b581170c3a0a5c17486ab0cde1ba4398813f07b20cd42c94f238b9a05c415c4ee78c2e16dc7914ee587363c9a602c0611dcd21fe43d887f10f92fce0d48ee4949f02241af8a4e97e32fcc124824b17e12fce5f9825f18093fae23083b69fd312b41954fe7876a001418e43538b8610320a8c4df06a5051e0a8814703813f96250833500960c6a7f1c26d040d3f862518f789fb3128419a84c49fab16047c54fb588d2119c1bc832b1c8b00541a94ba5806200ac5f34b9f9c8a0c2a5cacb870b1d150e0758543076d2e1e358873696bf0b6c16b82a08c93192435e4b398cc207ea576c49117492a2611284ca94b70b6c16c8f70949f0fec1a34a3f82fe3eda386c2dd05ae08a2104c2090e1a0da45448fb51cca0b7416b8a2b89e608a2104ca2b147e12247ea8208947f2a247da8a3f1faa1c3452d8b58947f3f545158a4f005638a47ea870d0d1e1aec51f8b8714b70da45e24a3f945600ac386835916720c1a515ca891f6a28fc515802714b52afe25084c2947f28fc3868ad306d22b8251fcfd515da0b7454482db0406080424d8043090e1c341ac8fc71f6a28fc18386b70c7a1af432d82d714562afc5af8ac7172a1464260858505452e561ac82dd05ae08a40608fdf14b52d7e35b863d0d7a195416d82d716be01c47408297125d2ce67ea8a891f8e0cdc1998b9e937f0ccc5ca470d95121c3459c49a993520a3c4df4fcb8b4e131a7a6c02d061239b40374ba58a5e131a5afc02d0d7a1adc32a863d00e20a3c7404a3f86620cdc51f4b399f962ce45accb590912121c5694b59970e123c5764b399f9608261048a88965711c427d4af3866e3a02566c2d905b603c411b4ac3822e3e1c55dc59d027512967d9854109492a3e0258070854b11e42b3420984120a945698b2f150b09045ac42a584122a3c5618b2b158e0a94579824b15762a12152ca8f04122b0c5958ac7054a2a141218acc965708e45664a8f951e2cac12080391f8e2dbc5af833106123f647da8a38965708247e38ba5167200e47a64a8f84121554124825f04aa2cac5478abb85b60b5c55d420985b20b6c16e8231045e11cc00b8208971b0b6416d8b8d1f722cba5d2c2d905b62ccc7dc8ba49fbf021c04e4f4d86623d327eec6911c513f6e01c8f4d9e9a38a27ecc02b1e213f5e37586869f972a247e582dd05b6) (q (ReplayFast.packedGroup 6 0x137c1ab80851fe20d9c018806909122e140fd823f8cb21a3c71441fb86b200c4050818316b907b6481830a82f70cdc382411b894601240fd4119891238a2075c48701cd03a60198ad681cf0c1c19b8331172e1ca452340dd89461284062cabd065e2b6a04dc1d50c460ba47268ea88013054c1fb400580d210fc0d881b908621104366800515622a9450d818d15720bd4044835f090a002454d803311721ad435e86b70cc21afc32a865b0c7a039406e834708c6134c26a80c515420cbc3948a8b1452012419b809b0c723a0403881fd0232161c2c58589093a04ea062cab915622a6c242803311721ad435f835f011206c40dc818d01ba0d1c26a84d308c611841a182f5087e10f4198837101ce2784242803311721ad418a80c50c71039e1d683ce818b046c242803311721ae437a8709143610fc218843d155a0bfc7378a9101ce03a42b580c481d30f5c37686e90cf21a140bd8445085903760728485006622e435c87090d6a18ec17a8a1b087e10c421e83fb07fe2ab417f8e6f152207c429f80dd0b0e162423284d306821a1c37580e907aa0f5c198804d063503a621d843f0882281420d890a81cb10fc22084a309422a2c1978aa081bb14fc062c5590baa2a52061c8fd083627aa004c35f087e10f422083c1155a0fec555800915420da44f989f10626275a004c43f08820c9c19484670016001e1b4830e800b0f2c26086cd00d20f1407582f1090e00cc1b08005000e2ebc5dc853d06161ad4004846503d62b7a004c43f0882128c2508b09065e2e4a003c361006601a424382f1078a10fc2188441011203145128bd301860cdc39080070d6a1af435b863b0cc21afc32a865b0c7a0d1c1a2809b07fe00245cc832f161a128c0248fe103f60c1426284c30ada140408a858908010026250804b06de002418e40c586c200cc52781f70615030e1e28a49029639a45de4005878a00145d784d71645002626280710b0e16247eb8f94800f00cc243830b0d7a196c061400588c2130436680eb06c200cc034848708620c2c35a86bd0dbe196c0028a2317720374521833700120edc00380e501d207b4281809b018a030e061809c818b3da41b9409b86c200cc0bd80c5013507b621e844113bd002619b8a2306c200cc243830b0d6e18f435a86610c76116421f8431088216ec1fe80091fca2e4c1978b0900923f840fd8305098a3d34261856d0a0204542c480c3018a1d2a004c5bb066e288c1b08033090e0c2c35a86bd08c60bc421881ed047e0ebc26c8008847f10ec21f89e2801310fc22083af047e00245c98049065e2c220f6c5030b760d84019848706161ae43848461083215642c385890d061a1c37d85d30332113206ec6cd000a2ee426080eb06c200cc034848706161ad436f863b08c6118417880dd0b761ca45c9833103da0ec41d7823f09b302b4043850309b1174e36d8372893b19d42f843b188c211647f3423f875e0c5431c41ed8e522e4c3338b09029617e421d843f0c0e0fdc0a485b281bb052c03283610066121c18586b90dea1c2435e865b0d6a1b7c21d843d08820ec41db800701ba046c11f8a09116e073c09c866d0cde277c37386ff066211342f283d8800b1b3426b8b2908c21b3426080eb06c200cc034848706161ad436f83fb076e037400286bf01120d0c35b863d0d721bd438486bd0cb6116424e81ed0ab217545798a3a83db121c18586bd0caa162c0f68131029a28dc19b80708ba310ec21f83f6893b022411fc43b087e019401d814b118e15642e9811102ea026c21680a91d7d07b621d843f118d03ae034843b087e2de45c880eb0b0a162c51f8b46820f10fc22084a309422c141978b7481d72e441e28b810a7a01a42428a1f086203ac56b81eb03da116408386d10e4d07b61fd853d090a0bd452786cf0c8a1c2432186810ab20ec41db849d093e12842e885d302363c7a083c5590baa2d72075cb91078a2e041fd8069011217e430381070b66282c5ba8335147a052458281ed009e08fc59880eb00622b5a11fc03b029a06c40dc80f1047d282e0a6843f036206e422083290016005c11fc191022103ae17a854301d61902083c43b087e10f42208a0b141e0fdc1898107029a2dd45a38f11047e2cc2200c40107fe1d2a0a4c03b0292293602a807e921f10fc2208b15065e2ea2486c0f1046913065d986cd00d22f6c48683cb170a0d74242830b0d6e18f435e865b1202243c2c284c1149a0cdc26244c197662e141ae808908761104528836b0982146406b83a88983240426083311eba2e72528c43b08822f0c1d280c10139243e3668bb300d22f6c48683cb170a0d74242830b0d6e18f421d843f121e162c5a88a3f829a0fda487c069170a243c48084850989243e21d843f066e0fdc0a58a4c921b00cc1e58b84920310fc22084a309422c3c1978b9c89b30dcc36d84d88d9b01a41e68ab1154a0d7c04486cd078e2a6c243803311721af432d89008d9b2ac40d881b9031a125c1af843d155a0fec3668a910a922a1c54a8183120a13e412685670b562a4a366c5430dc61b3452784d71519240605081831529150e1fd85428f47060c05040698f462e2c578848f14fe00cc5eb88b900d22f5c55a86bd0cb624045924069879a01a2481c6bd0cb60282480c90114fe1e8c5c58033147d24063d18b8b06b20d6c7fe47a38792) (ReplayFast.packedGroup 6 0x22c19a804b0e75290e096827e8d4b2ce4344433b86761a943914a3f806208fc7ef4a37806208fc0004a318b62133a512cbf11806091c6104141806a38a209ec141032e04f20c3c19d030d112e30a844a90c30a24430463f8c3a18fa349c89512aa0a2c49c463f839a3c3a0d3c61b0145057e0308e5a8237128c08d86930985040e5f88c1281bf0b945c38592811b312462b83311885019e2ab8611015210e40e5858f0e6a1cbc33986db034e0b44341813b027e0dcc06f808d0b6e0404081806702be18fa511c05f07be0cb234ec1cf0ada045430d844d0dfe19bc34e873114450dc60148370944709a409d824b0b1d288630885570b1d287e006801500fd287602a80530501286e30d8a11839e1132362cd171422301a03cc00d00f10ce6189833907b21b9c3624a1186663462507c3c11fa9146e30c851a93bf07344ef4a0b8d620b92504c1d5014527ce18983d893e307544ef49e381da04424f0cea91c9a1aca4efc6231db61aca329c65300dd275e1f783a8877f03d41df40a39422113204fc56d0b2500060518001013d240601689009207015c7f4490180de39b4382451b8ada146c2c988c78e621c721b8c04902360dc403748b983b2062a45bc057065501b6015806c916710dc7be48a383963b023d1c0870f45129628084a480bb0174713487783963ce2406c6211df9201e0e88f0088970b0c225473385ba1cca2c4c4a90b11127e07b849e87fb074c1fe47ab806238a23ccc03316e10dbe243836e8f2f00cc45c478785aa3f3a3c2c0af1e61117e2c0845e8e8f00e45d24727858a3e72390c1c71dd91b460ee8f428d9b0bc439046b38c461aca1ffc38f07fd1a1e05b87468d0b10f471a44a18942128c6aa46818d021a1440382bd0f551a1615f82cb0f2d1a063ff880d058a1e620bdc48702f519b625484ab0c1d193e24a8fba8c8b109c71d42698ada09a22f8c47508da131a2e9c05f065116ee0d981ab0319162626d84910905161e02d81c089ab076405981c089a7161c26984d5066a37d2269c4d31881161e2c384d3187d161e26a8dea8ab30cc469d45039c0a0cc470d44d989b2363c12f8cc689b309241238cfc89ab0cdc1998e0289a7313c1988c4680db193c036449f837206dc232c54d0469118e0e6813a88c307cc17d84b90b81117e1e18f8a88bb1e143c3848288b7071c0e881cd1071116637986e2888b13fc05486af0d5a198c36d87171e060332200c50f09050ffe1a58f6708a606a40d684130bfe1a521fec0a71efe3ada1ebc1db1cb10ede0e48186876b10ec21e89e511ee109c4f443b184be092c562436f86623aca197c41911650c562a4856681ff09645ae40c5818a100412980dd849e2b42062c4bd062a0f3407580c501ba03fa18acacb097a299c00282f584b22d0a083cf870dce1cba07fc0ff158a096459640ff848e090c56840dd8c0206e42a4826d057208c2062c4bd018a001453040c5961e01cc07f8b050662037458680c5020e3fc45844107887a0fec1ad89d6818b01cc07f8b050662031424383090d7a196c1ac8a6102fe041a099c3fb1fd6293a083cfb715f103fe585836908761104072c5370745037621f843d05fe39bc57e83c304962c52062c039157901ce039843f08820312039c4bd07620964039408b80560462039c43f08821182023c4bd0936128c250804707ae21dc03980eb01ba022c072824905e9022e25e849b0946128402383d710ee01cc075808b07aa134c17a408b90ee1192039c4a30942011c1eb849b160e0374123825301ca118c1ea4047897a0dbc25084a300e6243c1ff8107066e00b4197849f08aa116c218824b06121ad435e86df0cd6195407288c3088a022c07183b5020a0edc0ad80468117128c2508073121e092c07288c3088a0ffc0838337005a115418486b50dbe116c07f83b7026a128425183ff020e01cc487825d01fe022c19781330862127c22d8337005a115418486b50dbe092c07288c3088a0ed41ec86ed0cf20ff448040e5887e110422c408b866e00b422a83090d6a117422f80450c72022c58d40738942128c1ff8107066e00b4197849f08aa116c22e845f087e10c422083cd01ca0f0c1848901088a1ad407186df076a0edc1fe8073026a04cc1ec86ed0cf2011431c808b062901ce25184a107861114480845b079a039407183ff020e0cdc016845506121ad436f83b707fa0ed435e86550cd60cbc24f8431020a011e0398071038a011c02288a307b1134e12a80dc87ff12f4260849b07fe128425184d30792243a269c4a104ba2d82260c3cb01d512760a9803d14990cbe21f844114420cbc50e4465960e118e02a8fe288c32d841978b0288b32cd41978afc888b10fc2208b0d065e2e62200c4bd068d0ec600283b087ff10fc220832687af10fc2208a41065e28c21eac43f08822d2c1978afe876310fc2208ff2875f01247e643718cc219321b7c00514d5037621f844101b90d1e1e680ea86831954361431d84da08c2075c00514b103a614880e782763aec1724005800a039c7f8836701d23fc41b3835906ca01a418e865b0d7a03ac5be431d887a110426f8357010a3fc41ac836517861e8c5b4431b9ec23a0218acb1f065e2be217ac3cd121d07ee024872c81cf00147f8835906ca00c4034848905ea1af407381fa85eb00c403484891fb907ee21e80050882)))) (q (q (ReplayFast.packedGroup 6 0x12fc40585ed0b2515c62b9857109053e9617481a10d5619bc7bb487783a20a2c7ac8876961713a45854ecf83a23b3c0664b03822e2c0a7bbc1cb1eed3aee75d8db09f3b187c7cb4f8f8c323e5c37f87010e621c5c7c7858c9f17137c1ab4f7f864e2f7c6d7c4b50c1d270633684c6936726cc4e0486390c636ba7bec38f1f053da60f98216957712fc55d880a9e633cc44b44f67873a08a270fc05b065138760e882e69383270415d89b89c270744310844505cd15067098e1f07f63872109c5010a421504109480b8c32202a568c4ff0c3212fc291871d0e461ba45684f61824605526e3c38f071130de6e38de1066e30da568c6db15a13ce625f85929e6b13fc736405180fa014402b838a9e63257c4b3884f170e2522797c05700f93c7e2b085b29e3b16141534f1183c20bba787c6231e691a6609182aa8423084479786db0d313c2e06280689dc3188477082e29e0712641b484fa9e0324fc46782bd129124f64668959058a24f24e9c61f0c2a274a77ec99b0842236202ec0f300b921160e58844939f18644e74ba38b022e8a776c5051e153ba62e18ee894871604521415f8972057a719c5271c653b760f38452974b073c5d24edb86c2320276cc00f002e01fa768c4a9092a132a762c8d112820af44a54ec38022006403f4ec1827e3aec1704ebf89620e0c45b4e3580aa38d264cc35b19313af646c809b11993ade30c8ac29d6b071c7304e7383ce0e5c73944b38966080a742c61f1d0a1482759c94912ce0a344984ea99292259c14b88889cc339846d84e818bfe17dc2f14e7f9292026c4b14e7992ea252c14689329cdf12c41bf85169cdb39847684bef83aa07244664be997d20cc45f74e0b866e0ccc7054e63839a3fb2730cec31b1d39760478ed89c9b362c46c4e3f83ca0bba6a5c48b1a9538ee4458975052e252a71ac4b31cb538ce2548e278922132a036c04900d938864a988d9057a250a703cda118520cdc6dc4e05986a377419b8dc49bff0e0c72e4d55872639d2452c04b0092355243ec87d114937ae3108ec51da52fae30f81cf1d7922965f588a4901712fc291477b8ef6202a6f4c489147d36c631082e8988f123c7d7477b988e0a5c3bd4d8f8c42148257ccaf91cfe147a19dc33b0a3d325e1998c969b17187c75e4d3d83aa34ee3118edc8a3b188428e8d2f9d863b4268cc1ab0376036a43ecbeb039a071c43e480b90161e3a156c497062909a61ae8db0833b09a40ce82ac9a23074c04b84251cc5019e14a856b022e019a663c04f03f9326e035813c8b3b045c2ce8f86867301ac25f856b022e0ce25c3c5570c2207441498fb1170e3e1a62bc25919f121160e681c3108931561c78f54989f136c27d4c2f999635e41238d14889b07542264b0b89ea120a433c6231615028e30d856b0145218e61783331b4d2186431886110cd218e149886294a3013c5284a098c3a2822624c1c7058e037a473c2c311cd311e3bd828d0eed202e405828b0ff531161ad8c4386c2326a620c61d05c930fe6c582411a8d30866938d810492377a609c6611fc126d62a4823291df02dc1c348e991d226d416088ee939f186c30e89ce81bf187406f4bff8166018a5f8c04b0e592fae0ea81c9039e21ca5efc4b1064d09ae30283e104d60bfc20049af822e04544d748eb85760b1c16488ea914b22940e188ec81cf045c07349f9885210844fc48e9858e0aec4744879897e315470383331bf11b5e18983750dae1b5437486fb10f227ca568c56b06262b441ec4a0b94161bb239ec41b02b61cf255dc8c70b211fae2b581171576164a135c3bb07c1027e0e78b510dfe1cc430d811504d6027c07c477b8ef60a3c3f54bdb970e1aca36cc3130db211325ebc4a909951b6636c8f0a979f11cc23c8516978f04542b68b54825309f413d81291cb5061e30a8101084e061a5cac2971f0a155c5ca45e98c2207242f44bc3877a0d2c2064bb583e607d413d45e9859a17a20c3c1c308921bfc37e866f1cc2061c09d45e9884e155c2f484488e7700ac39d808a880314442004405880a0dca5b8c1cb16e12e9675a8138974704b45d18fd48b2b165458740e7839a039a5d1c55305010dc625f8ba281cf040416380e6813f0dc404f4ba3851a027a2f2cd3d066634da2cac56b0dce1cbc2c945918b2a17942c84b9d988a37fc19b8de8961707541638b0a8bd31bfc37e87310e16163c2f48e8c964702bc08e8b22966b1cc43858b3493bf0a5c4ef4b358aae2cd2591c3130ade2c8a5bccb7907ed2e5e08b86151e312e4e6dc8da9066236825c5c2c913e12de61dc8fd496e301ac58d4b559576163a5a8c61b08992cee09682809673186c2ab84271eea0b347194b25958621521b8c3711f412bc60e781cb10b1289630d899c89b313645788b251a950d060258f93068201ba081ca2502052cd62eb85e90b1d146e25f851a96632fac650833719212cb6080813a964b092c12f8d1096473c741ba45598ab2351258dc117161e38fc09f4b15884e0b2c4f045038a0637da2acc5591a652c3e08b8b08961710947104b0986262c0e2b583d895ff073c1354afd8c3e113257cc61f088d2bc626c8cb495bf12fc5354ad183420dd255ac337066a34ba552cc0f1a660cdc6a24a8d80720c2a53fc56d051e164a535c61f116a113252cc6231e3116762ce813e94a3129c18f4a4f8056) (q (ReplayFast.packedGroup 6 0x3e1c5ca874f0e6a1cdc3c186eb0d623ec435981970f1627cc83a8fa9165e22a23efc47f08da11ec23a871908ba0f8c5c5878a8e330b240e687188eaf18443ba8b950ad615b43ee43d1a06e1dd42ab861105f60bf43ef83d10fca0f8c3f181171f0e1cd43758673161e3ddc3f090450ead0f4681b877508860fdc1e8869d0fb91e5623f846d0ace0be417f83e707e241ec83e8825206e1f942f48e030f2920962ab86110592209481887e30fca2f6c7c348259716331c4168817104a288439a87370dd61ac458481971f6141f63f48835171640da83dc7d7052640dc3d74f5f9f0a1aac357866f0e0641ec3d48463205220d47af8832a0f7008417c801305fe41e60ba907782220f3a231c2f905fe0f3c1f180fd1062045c231505988fe11b423d847505f60bfc2b5856d08ba3f543bb4e0382160f3a36cc5050db1089e11387b8998f0bec17f856b0ada380a629c76d104e029c66340c78cba031a167c2cf05aa416243cc47f08da11ec17c847505f60bfc22e88310eca20bc415806b097e314c43c4b9d85f20bec17e8b9ca0eb0e74825504985f60bf4824504b85f20bf41b543918722412a3bcc2fd05fe1de23eec2fb05fe1f747ea87e2978f0bec17f8ac3178e20ac7ea87f4a0e708843dc507185f60bf4837c3a3075641b605b838ca0d7185c7674eaf82163aba834c3131dd9148e310852287fb025c1fe50618d6a418282fc28320bd2e7e0dc860e8a8700e4247835b173e150a833c57704f5419635f86b50f31418e0b282b2a0c3123c3cc505f9cb21dea82ec48f117d07f6119826103f9416e11187b88e7b185439e5059a06e1f7a82bc7c706261f0a82ac225103132b665686b4998f40c43f444a7894e331a81ec427083240f2829c77501f21f72828c2d305aa1f72827d035003e0be47634fdd9fba0e32826c1d30195412e17d82fd205541261c988eea08f0bec17e850b072a0e12822c39711dd410e6608cc8a083074c74247798f123c243bc480185fa0bfc4008f09102940fe17d82ff022a045c701c7f71faa20b23b1c76b0ebe12fc3b1801b05f2004c17d83a91c06134c189807b07ce1d9281ec75120521d9a7ccc81510223e64407503b83a6362a81cc1db05dd40de10c87b8a06b0bf417f8352a06713fc6c54c5387f6314a818c51505f60bf405e838ca05f36f419b8c2aa05b0bec17e850b071940ae2858384a053059c7b64e37817a38da811d02312e1409e0c98172a04b36ec6a3824d1bbd344e689825b1991344e6898cb7048a329a689c24304ba344a22bc37902a10d1622b8344962b2c54467502391a22c544bb502185323a7280fc16d01294076467844b127d3ed649f819d12d13eb615f8fac9e3f189478f4cef86c63ed2204c409079d302e6058ceea0370a44143892ea033136c26e860e9f1304541478f889fb7123c7ed501789ee13ac241501592ae251c15f89a0a027376c6e2836119110a9623482a4a0230a544ce500f811202721ccc0b70a160e6434a4b5183a62d4259dc58116750c6e19b831b02f533be6778d38a01b0054006807ca01711cc23584c6a01314ec2674fb59f6a0de4187800b001a1a7c195500186f20caa6c3c36d1fc93306124825b04be3302664ccc9048e09646c34cc999ce09046644f398ad63ce23a4c1c50e91146e147851a9fdb0a2c7304feb8c623faa050c08903060d7c0504f91818208a27b2c4910a5e13ea6bcc22b1af115e621f857890f711ac27d41999b6621ea067c48f0f2d03260648199019d3d6630c86ab1f221ab233cc2d3022a19e2157c2bd1da605641574f4d8092121c19b8f4c833b0b0c0ce48b58c623fb23c0c61f116a3e723bfc7810efe008a640c13d039a3d62597c359165d26ae26f83549143228414389aa84d332041348da09d8f3e2c1b54cef981636241238cee9a97123c2448da49767121c6a54b8d88fa11bc27d4b2f88f611b427d4ad39e8e062a54bc3951e4d2a165698a8515a60b6416d8b2f171a3dc412f8a96970b0b6416d822e96db169c7634aeb82460b6c30782810562127a558c505164510ae2158aea94fb10fc2209000885710ac5c28a7d07962ac253ec25916d910ae53e8031091e38a434786bb0f322ecc215830a8e0b3d943824b358a760ea238cc61705261c643558b350d51401e24c8fbc8d4b1a94714469b912a040446d419d851208ac2b685b9033a1cbc510419d8d361a840ce5005884e07242ec500382ce07740c745638ac61574241451385ba144c3075001895a0c9a0b5c16f02d52dfe1d98b7e9ffb3f741c54ff3892e13ea7f6c29b07ad17362e682b69fd70a7c34b416b82d6008a7f3c50b17ad0e1e1c283870c0a3f760dd83e09e1305c478445cb8b8e172c2414fd789161e5a7e7c0b707153cbe10d815e83ef00cc6b381f7060d135e295860e869310e421a808f09ae0d22783c05700fd35ae01e8f2e9acf10e421a8d66862f10e421b83169acf02241a1445982fe0ecc22c842c9a1705fc21643b3886a10dc07183b299870d0c35f86f0995b18ec7c940078932001a60cc4e71e0d30360308c0c8aeb15d42d94c118c66142c22981ad0715302e656825f0492330a55acd671ad60cd460c45e598162ad42f24c0d89720caa605cc1118160cc46064cad995a092c685454f8a9a08c22a5c54f0a96183a7e6c5470a8a183a5e1c5c71785393e0578e4e9f5f) (ReplayFast.packedGroup 6 0x7c23f802108ea08d41a08577052240dc0944341850e1eca167c3371add0a3e1f7881683cb18c41eb419785963a8208dc2910506007c81b87b90c6239640f2819702361d54135c0a70f5d065e00f86311cb206ac755819882370a0c81b87b90236007c31883d705fe0bf47848e830f2641440cb81150f9e0bfc17e8f090fb61cf43e54197832e1fda0ccc57704fd065e00f87fd0fea1cf41f281170fe5046e00f87b90c62171472c81a9057104466cf8c8281f317f42f1409f9bf2324c1af8df080f707346d840298e1e3f6200fc7d70222007c1f387c6803f06643e78111032e40d417d82fd05fe0f447ea801f00521dcc50d86fb0daa01ec07c8399073e027c147869c81f3286c37f873105f60bfc7ea861b05f203e408a828f1f4603f42b6839081f31fb4035875880f7065c08881990f9e0bec17f83d11faa007c014877314361c0409380f900f61d6408d903120a61bbc82d411b89de0e9203dd03501f21fd450d86fb0daa0bf41cc839f00f5027e3fa807b8fe21fbc3c2821b0fb900a62368475099a066417d83d105fa0bfc1c38197003e13bc28c8fd50f9e186c088903500360be4009802900f611ec26986ff0df61df440a87ed1022203c39886d5051e15b457f8a7f01f21e142c78485023500a600d82f900260bec06087370efa00a450d401f85f60bfc1e88fd503321f3c0888197206a0bf42f8826b070e0b3c060861b206a008400d801f0026027c50d84470f12105c827877e813f186c219903505f20bec17e82ff0dfe1bec337802909a6019404f87890eee41643c6878305a612fc27f8e151c1e100c341409fa06a0bf417f8f890fea112470a8e0f07f6385a014c6fb0daa1bfc398861b0efa1fb44088115051e29fc07c8fa30052027c1a08eec859f186c219801b05f2004c17d807b08f61d8c26986fb03a61df440c8815059e1fb440886d5022a15b427f80a90c8e1014341426b85f60bfc1e88fd503321f3c30d819706e21ee43158415075209ac231847b0dfe1cc422e85550bc60bec17e82ff0bfa17fc7ee447b94362d443a744638c56417a135c48108da0bec17e81ab035a09ac1c6437185f60bfc1e88fd503321f3c16f877b05f60bfc7ea861b05f2113437f873108ba15541e780fd08c61ddc3c683710ef9118e0ea82fb05fe3f5430d8fa1022604541f084490ad2282222ec58f0b2215b4224441585f60bfc1e88fd503321f3c30d82210f721dec7fc43d187ee06660cb84f108f611d4088819707e211b423f83e308ba204c81a882b105e17c425f81991ea20f4400d82f900260bf403d8f15072e207c411833f1c22310c6f843d1832e0fc41f188130be206647a8903510560be417e83d11e2a0e5c40f8823067e2e7462583331be10f4617e876510f201ac625419980360be400982fb03ce11440cc4111882a065c08887bd07a20fc417c82fb09e217c41d584d302a63c445c982930f71105627c819687a30f4408883f10f9d0f46839861b089a1c1c35881d505260ba2088c773022e0a542b581110f7218740e683d11eae0a543378731027609742c743d1839a187414a82f905fe0b9407486ab01fa1cc41c8c3d10b1d066603d84d2822304440c9819702220f3423f80210c56178c2e282350bfa40e416f90371d560662088c11102021e4a088c013004204441c843d18aaa0f3a1c8c22107a20b7c81b829505f20bfc11183cf0aaa3adc1c843d18386072c3a843918fce1dac40c87a7014e3cf20cbc7db032e08341e883e707e21f3c1c88569082a20c42b787fb0bd220cc20c85410f720b2475044158ad20f9c2b5856d0fe6105438386b108c61ee42a0c2991d563bda231c2c905261aca1c8c3d107e21f3c30a839108c61cd438184158c2a11342238b510f72088481e4391832e0f441f383f10f9e1854418881b0722141405786d68723065c1e883f10f9e11fc23685670a821c0438b8615104e16343b68c531f6620dc1c8902d104206d40d684150dd620143a18eaf0f511bae21181d3058639022f4c2fd05fe3c24814880508961ea220ac2fd05fe16d42db84151065163617d82fd11de41243439071106e13f4290454185f20bfc7ba8e030f51118e2ab8a210b1a0a4c3dc82230fa612fc3de44498fda12fc3fc43d1832e0b5423f846d08f611d437583d10f1e41643088a210e5e11243c583e308ba10dc2a0868305a2118a2a0c5010a0a1e3482387828893416451087350e0618442f4876f20521e2420c844687a31bac23f846d0ace0be417d82ff0fae18442ab83d1039e150481483cf01fa2f1c5618419089238246fd86ff0cde1cc409e8591195a1b322a0c02105f2004c17f907687a311fc236856700420be400982ff20ee0f443dc87d70aae11fc23685670eae1c640e5822320520bf417f82210be21d7c3b384bf0a811d5e111801b05f2004c17d82210be2206403d876b00d6023238cc1970fae155c30886eb08fe11b42b3850105f20bfc1e780fd15861c64663903f16a91c661f18abb10250f463ab86eb08fe11b42b382c91f0a1aac337871907a21ea23abc2f908fe11b42b382ff0026008483c473780fe134a375c7d7052a1dca231c5b70ef1065e3ca81971c4a40dc3ba82950fd1065e3ca847f08da159c0cb878f0fd23d7c81b43d1a052118c4198835083227820cbc7950c22155c1e882c90eae40c43ef856b170e))) (q (ReplayFast.packedGroup 6 0x114a106c0a5041a08a21a0c74901490ce6160820a85a302941068f9084cb029405382d503ea07cc6398c7704ca19fa157c4f10031082e0fa80190a121ed20cfc56b022e1d2a026c2bb009904f621b8435105101361428d78803304f419c80a5009a1edc3ec87b5055e08942dc87d1101a1f6419c87b700321f3410581d51e49046e0858192809b013419c80a5041a28aa026c3390f6e11bc23e84fb0236013409e82250fb21ed415787bf0ea6185c1d086a90e163eb41af8c88823714dc5c6404d827a0ce4026811b0f6e0abc3ec87b5033e00660f38339014a083400c846f08fa0044112879109f638ac1f8839f00fe036a0cfc339014a083411487910b72185c27986d10f921d4c3df8e1d083a1abc3638ef8823704f408d819f055f1f6415f87b484cf059c7d3411b8236067e19c87b682371f6419c804d033e1aa4385811b0417029410687910f9a108c1e887bf03b228aa0cfcecd0f99046e30b813d0bb616e47508802809b04f419c81750d021f64026811b02b21ffc74c880282370ce409e81750d021f64026819f0d5e1d0439087ff101216e430a811a833f1c0c19c813d02ea1a043ec804d033e3dd4404419f8cfa07d439086a90e16082c4018427076e03f40cf855519820d04684420b87b6109c3e6404d8fb20ce409e81750d02100c052874d0f6e1ed43e88617038e1c842dc81590a020abc1ed86af0d4e1aa4105842908421b6c73386a10e161efc3e4872707fe1f0421c80af0f0e0ddc727851d0bae0b44026848504cd100e3da83390f6e0f6c21484f30f7d0f6e39086a90e16185c7d6439f87363d9a09ec7d903ea0acc0b28339027a1edc1658790827b0ce40fa82b302ca0ad42da813d0f6e1f243c881c708423c9219cc22106710dce0fa81f306e50e1e0ed8f428673088c19c87cd014a1d4c3e887d903a614041c387b5073e1e440ed8e8507a310647a187c8873f16e41628644870f02940fa90630c963dd43c843738536419a19fc1f503e6408219cc7d90032004419f807d06710cfe11183d08673088c3e8861306722e347aa80a50fa2140423e8f03071e14843dd87c10e46007c36d8eec867307d416182cd0f6a418c3c840a58f5a029410d8752814b02943d682190f6d029605281d31a761eb41cf80a906721eb41ed82bd057e13fc3ec8791067e0dcc36a871b070d0cfe19e8ee90f920cfc27c87be87b708743e8433986721eb21cfc39f0f810ce620187b4814b02943e640b59a1a346c11e8cb0814b1eb40528339016a3da42fb8ede86731eb410c80a50f5a0f6c0fa81f3080a2cec1f883ef0f5a02941ed839f0fa21f043a987bb0ee21f5419c87c4880b0fc43e887530f6e1eec3b887b10c4221da201c1f505660ad40da85ff1ed10f6e0f9850d0c660e6c10b81ad08a502963d687bf043a086410d839f03ea11bc23e84fb0a120f6c05284030f22025c3b4875d0eb613fc15e8efa88071d8404b87a0814b07d4237847d09f6142405243ed89fe3ad2052c7d10ea61edc3c887b5057a02921edc39f074e3baa1e8c46f08ee0fbc26443a583a23cd2052c1d11dfe029473684fd1ed10e8615f8e1c873f02f428a8f68870f13fc6c743759bca34a41248d82868303f412581f5199234b209ec17102790bfe18986d50dce0dd42f689f285fb0f6c60242fb8b32168c30742f98a5214cc7e642e193da23e421089e4853f128c24484c4851f15cc25d426b806e038c4568308844f00f403e413f9912376c0bf8ce0827b07d42e6411b884e176a08ac6211179008624884fa803f007c61883351b95007e19983311875006e14f9038802704fc08a80210236007c00d801307e601fa010c021003e0be417d806509a616c41e883331b410456113813d0229089e1f2801e827b04fc010801f05fa0bfc1fc840d1eda40a481a85f30352114c1f988010f3e207440b877d0582061a08ac227022a008400f83ef07e6205c409877d0c3e045c09e8f18844f04fc82582fb027e0bf4477801f05fa0fbc7cc8816827f007c1f787cf022a146409f83a92062089c3aa81151f3a074c380812704d60332113c01f07e604f210fc3351b3904fe14790728237008400f82f905f6134c2d88c28822b04fc00d811b00261f4c3d9821f0eaa01f43de801f022a1dcc1c387cf051e1ee414f8402822b008408a8f77039619c409380cd0e8a029481687c2843f087c3d782fb003e006c17c80130f7a0b8403f82270742134c2d883a4844f1ef41708773022a00843e78a59044d0b8617d86870f86141400f83ed16461f1a09fc01f07e604fa147c0211ff504fe09e9055003e046c17d87d30d0e087c3e187b30f5e2ac41f287c6827b0b843b9411b803e0e7c14d811b05f60bfc7ea85ab0b620d043e98013003601fc11287b9039a008417c82fb051e1aac33782e1027e04f408b88130bca097c04642e1882a1ef2147c7b9039a008472582e1051e101420ac06b0ea90a3e147801e880b0be417d85e504b602321cfc7d30236089400f840503323aac81882fb05fe3f541cf440380420be417d8c250806309a202c2fb05fe3f540dd902d073d100e1988c290a7630b21cfce9500420bec3b987550f7a415c1cf43d180420bec6d443a5804230a21cfc06b184d0e66613833118590e4619983371b590e1e1fa801e86e30e341d4402180420d063b9811b87e6007a010c11b0506) (q (ReplayFast.packedGroup 6 0x1a424383030d6e18f4023804300e210ec21f808501d605341fb858515e5021607e83cf1186021459e825f1589023e2f183b4810b01a402181f900e604ec1ac848706061ad4016804b05e610f422081f101c218e4042824b011e3e2c5dc408f811e2ca2056c04300e22e4456b825b16b902ae19a83311479029602185b1095e3a8a038c1f90c1a18042fc850716da3c2a021c43b087e130402185ab0011010e0218a2f157a130409d8359087610fc1e485ab07ee2b5c098804f065e01a2027c531099d010e260828303d6010c0348a7d00e202b406283cd07920f0c2a08a9b160a2dd451e8b81026200d4071804f05e62a3c32686510c76198431c86691c86199c25380ab020a05dc0bc824701490316021856300d1030e1128226815b010c0348563008601a405681310a8102b606280710982010c03485a90506123c2aa83cd078602b45868a8b04d605fc53040ad82760d6424783030d7a19ac35a863b00720bc40f5843b086210f47218667060a28645148a4905ee038c1e9817502ee05e405686770e62164406140c580e2010c0348a7d02760d6458385630a822904098830480e30314260804300d203fc1e18a7d03fa2e045ba83fb00e10bde5148e89149107f609d835920b903fe26081fd05ee230426083c301fe2e6217bc3c3175d07f602180690ac629f426083cd05ee03140f5813b06b203fc5838aa116ea290458f8049006a038c2478a8d0d6a18e40438a7081ff010c0348563098203142d4900916fa0ccc52340c587921302038c43f087a11044bd83131309010e26083c90086163424484c1018a04ec1ac843b087e0f0c2d583f70262054c0388305149209ac0bf8a2680e310ec21f84c10b560fdc0a981310786010c2c68035018a2e0451e80e3009201c43288669020a05fc53740438b1a130421d843f0b560fdc0a9824701fe1224062804702760d6421f844106622a3419b86b5148228cc33083290a92010c00b81fc8b1b12f41a384c08187030c4f345898832235a1dac43b087a0b841da841b083223fa2b9c5b11f7d158e0a98540876310f421f83b11fee158c5564541887610fc2d883f68983130429fc531146114f629e853f0ae62b9a260c5410982161e09d836915c913062608a83000a09645b944c184be13022a0c5870a822e44537825f000915062c380690a8204ec1ac88be8b0f2bdc52f800501fa092c1e7857391862b122b8c4bf11b9156e57d82a288fb121c01b830a865f0cdc182413b827618042fc84f1087a11047f785e308fa10ec46283cd07860e8c5558b691756156c5de413b8ae611f421d81b1037210f42b689f7031e03f4085832f039e045c2c3813b0cde1bfc57e89fb044608ac2b84587887a11f42b9856d036206e40c7810b065e17e4141829107ae15c22b9c43b08fa25c22b8c9c3083227122b7c977083225ba197c32f115d15b62b38909083224122b3c41b084e27f22b1cbd304be2b9a1d8c3b115722a1c1248a9087630ec459e824715ed156e0c08fd088fb11f47f8855a88fb11f421d844106be0e8c53b455b88fa10ec22083a3175511f62ad8441087a11f41a885371755156e1af853714ed11f6238847908fa10522a0c48509122bda294c2d9087618a42e28474818f072c06344d78a6a135a291c0b901760432014c0291f25147634c828087fb10941fe405f80be161a286c6130aae0a4c2eb8f21108114260eb8e970315141e0fc84b7095e3c2a282cd2d04963422277c0bb004513460b38ed680c711dc25784ad00c6008a241c6131ee5120630285f70b65031e054811700d60bfc063447f839601ac332880a88f712bc2654475896236ba009c013202d11be0098b0a88db004c2b144638026172a0b5c01302d511760098ad2889b004c7a34449802615c2223c0131e1910560098c188803004c200440580261622086c0130219100e0098f1687b7004c7ad43d18026141a1dbc0130e3d0e860098e7a86ef004c2ad437380261702090c0130241047e009811e824b004c09240238026008a1a0c01309050cfe1f782aa8673073476042d388223b1a168c1b7173d0abe280852284cb186479c41f786ba07da073c61d01cd08ae311844c841b123c5d9420b86ce401a0cfc3951821061e31189d281cf0a5c073415d852631220acc2cd030d04f614b863e814b0b4c4594019855e08ac09e820b02b2006405282d503ea07cc0ae819f1dd21edc3e887b10f9214043108b3b04ca10d42de87c5041a1f52132c15903ea07cc2bb8db305010576115815d014a1edc3e88501050a3b82115c221027908362b584d0816f02dc34a419f8032056427c847d1c5e3e9a0aec15d003208840fa85090f6a0aec3db415d803213c409ec20b0fa21d4c0ac8019041a076c7a184f9045609943d88619014a029c28082d503ea07cc59d813d05a2072c3e487c502ba16f40cf42d1867e1dc2132c15903b63d0c1b9822b814a029c00c815920720a0c16a822b04ca0b443ea87c90f7e057439c88b30f9a0fa43e242d183961f547f5877084cb0b4413284350f910b462de87c884cb15b430c80a50a020b54341871b1f6505663c881590ea6089411080a504ca1edc40687d084cb088400c81f50a121ed415e87b682b3006419c82d109f2088c1058159038a1f443df8097068229a430c826506e71f541b987b085a30abc16841e383c6) (ReplayFast.packedGroup 6 0x226414a89a08be3222c4b889750156252a2f4c9a905160a5c4d844cd93763fec4ec442b899a10ac12a8cf88bb7155413e45d18aaa3c122e6c45307ed172e421806b119d172642e806b12cd02fe00b8381017d171e30d8e9b1f2d0bc613582f08b8307c472a431b801a0c6a2c9c6190b25100e058840280f3110403c45bd8612173a2dac26b1ef5166e49688c902b2249a2cbc555026515fe2bf8be9066e325a2c8c94912d22c544b1458f929227c44b1458d90760a2c42545878392071442c457f991e324c19a8be68adb13742e483408ac715e42be834085e30bc41e740298b1600a22aec55d19da30041998cf08abb157419b833117f515765fc833519d115562bf857b0681138e27181328a9f2e9450844d98b36169409941039816040c19b84d881eb03d41e7454d8b3e16bc09944ab991612ac643454b984636441998d928a832f8c63d833318f914f652183f68a732a1451c833716dd14b66e28ddd0662373a167cab50a5a0b3c60d452d86620ccc60f4525986a14946ee44c1889216ca00fc01f09823702292c3351b9d144e34a8c0d09a5141e25d83728a0b15dc2d9427783f208240e0827706120d0226bc3e5180913562fe85f30b6513362158cb08983374419b8c32896f366c12f8cca89570cdc5f244a789320da47dd405380a6377a24ecdcf186a0ccc6e24177889205da23ac5e104d50f7e1ef832888cb34ac19b8c08888305140a780fe887f095c696443b88c61032215c25304ae351a1cdc19904fe12ac263423f9c723972061c031047e00c4807405384be3382027c04f0856089421580d50186014c0d882d905b6005c24a84cb08e608dc16b839b00ea0a846be439b81860e6c21580d500a606c416d80170b5215741198e2280a70f241e58052877f26944e489cb0db226f21abc40b06ad014e0db84950676014c2fe84ab01de0efa19dc52d17ad014e0db80530be614e407784ce80a710ac06180750736015402980171206125401e830100ca3b741e083e107ee16c4388843f044206dc09985310996110474382b1097a10ec753833b0d250d5e27183568883005c00a85c5204d10fe0db81330b8e392411b8d7c885714c4215443d87e60202215c42b010110ee68d8dbb049235ea1cdc64f1cd2035c29d839b0751104e231841287370e6c1fa84ce88631cfc2928ff6847710c4129823b198910c666982471af5030e01e807f018610ae1f984ce86c7109c20c88f682d305b40b4802280a312547f3864f007a01441b18393071a02ec03e43db81260d521eac2db024603fa1e9d0430a0a32aa028cfcf00a10efe24a84cc876b035407f43b180760c6a1d7c5c50bc50b162dc82c52009017e07f844d06350016002805e8743001423a4347800a135a17cc00505f10bee00282fa865f00142a7431b800a278a184c005203103be00280ee828f00140a34305800a144a181c00515d50bde002846485eb00144e042f1800a152a135c0051f99092e0028f7e844f001475c41fd800a13520f8c0050cd90706002854c837b00147a240f5800a03d20dcc00507b506c600289fe82f3001425b4177800a0e8209dc0050b2d03b600280ec8267001430740ff800a0702075c0050a960efa070c00500be0caa06ec9150ad902b6018802f195102ae14b8ffa814b11cc23584ca811f1a2c31e8abe80d300ac1d7404780660c22021c00b1ed5001621580ab01c2029405683c900860374023808f00d20014244803502760d6445d8b46800b0374021808f000a299a06ec08f015a03741a340ad815a011c12a824d16e502b60238043015a2d5a06ec253008f011c047804315962b5c1e48af714be095c002404781ba023c034813b06b2121c0238037145e03fc3948adb06620c0c39580ea81ff023c1a34047811e01a424380dd02760d6418586b90e1228bc3948adb066203ac0238f0a81d7010c565808f00d217e421d8607087a16cc57b858b0a7a279c4f584191c59011e0218acb01ba28bc0478069090e04ec1ac830b0d6e18f435a8661008e13143948adb0512129a06ec08f01ba03ac034804302760d641e58133168e0cdc366802d060a1af407f83d48267023c06e80eb079601a4023813b06b204cc2c5825506362b5a099c08f01ba03ac1e583cd00d204ec1ac8b91066e1b3401683050d7a243c07fc655151d038604780430bf2181c1e685b281bb06c40de8065008603f40aa808f087606e4303843d01c23c7c06e40e1836206f4032804302aa174206ec18d10fd023e06e8587011d037604783cb0792010c06e8b5704a62ae206ec25f011e0f2c09d83691555031635f86df0265023e05583cd011e2e440218b4704aa2b5a047c0ab011e052c09d843d0882020450f80c4811f07f406e8a2f091607f4047813b06b210ec220804b066624040608b3515c903760fe80ab079a2bda062c0d71d8d02b612d8b428157010c05580ad1526093454a40ad84a60bd2055cacb01ba2a1a047c08f0b4e04ec27984ce814b10ec21f813107ed023e53e8ba914fa010c5a5825116c10216112808080e72224148894880e311c477a4043808601c4039849d02920f3c1d683b080e7010c0fc80a500d201cc0388085079602ac19a81b10372063404740ab82760da4523408f8c0217e40474085808601c4052806903f201cc05580ad010a2954517825b1475021609d8359014a))))) (q (q (q (ReplayFast.packedGroup 6 0x351c12e8cb0811b02347058ded066a37f213fc28d07e609fa146c27f051a042c13f850905190ace0858508851b14c413f8225003214dc27982b31c0e088c27384ed08a639e41468861012e2cc2159c5370a6209fc00c822309ce13b42298eb3098505ce0da82b28243048400a801702e514f642e82891095114e2aa8ef6873303c417b427f8a7a0fbc29b84ed09ce1dfc29e86330032088c44d855504fe06ac2294391864e0ca42388e44843f087c1c883988a7b1dfc298853d0c5a1e140cc81ab1cb214dc0398e05049a2a923c2c77f044610223c1c9530592266a0acc85f10b20564421458d8b1a213210fcda5043e309229ec2230efe14f444d477f8a6214dc70384c28d431a844a544c38a3236e468d848909861d1c714409583760252261c68b0c7a130c2518d508efb024407f477b83a6072441c4589884e16223bcc21d02bd15962af856506811dd619b8fda8ed325c44a588d112de106c04d4761a0ce1022333c061088d19464a4829312cd193e04b857e8b4b213c4a4895d074a2592203c969080e258226ccc0d09b1160e7ed8d908ab324dc14489988a9b259c14489308a0707c41a044fd8aaa09fa26cca43064e174c25a827e8997145405e8216896f20ec42e82971099127e09983a10b0505ce0b98004882b096c6ca4287850e225c1448882850f0a541434409a0361da21dfc5011b150ce625684ca85d312dc68a42a181e608d20dcc6311cb106c63278da0830f36c417489cf142d00f60c380810c96035c112803d150a06c43338a7283630b6c16e8414830f020427c803d01ae2d9416c81af036e064434c403d9cd200f20a4c5a504d6136201ec03d055504863ba832c80ff25a416588ce807b16ac01e805700fe00ec328808101aa03442d783e50ec20cb475f83a1081203ac1e7403d824200f450f8ec31db2008c1f280810c960d9c477849909d6112406a81b107de13e410d822505060f2c2d7819310fa0a8450e86d70562153427e80530dce061c7fd8d8b077d04861f7808101a2035415085af07ca16c42bb8ed9143e3b0c141855900760ec40dc814902420594140849f0bfe1be4281806513660ce22acc6150a5a1d8c2ac45038a5a140c12d85588ee336041238ce08ec7096c62b405380a6349a388c7110ee21d8a3bbc44d0321173e28084ff11c913662e784d887a7344c1e947759d0e0e823b9c5e10bbe165a3b8c36119311dbe2338eb08daf08d45e782f681e703cc36b476d8586250a3b5c9311f6a259a225c44b11251da64418285110d1d7630485fb0b65112e22588708223367c088875d06b631fa225c88508962262270c3090ec90d4627083508c7f10041d140f781ee03cc31f82308ecf256c4b984bf12e90a1e143893a8ecb15847f944e3979e09aa270c4e109c50a961528ff28ec732441af8dee88db11b42404245848a096c68647618bba3f0c28880b68c031804148829512ad1d7e2338b2a8ebb367c63d4035807200d23adc46900411cde39b895489831894260469f86f21a7c45b47598c4a178a2cbc2db0b2d1d5e6ed8c9f02fa33d23a4c6190e911d0644a874112a911a6238846909951d564a78b0f12991d4e50f8a4d088d19960198664806b00c401a8c5e877b0ef421d4751911a24d4145894c882b247c4a5897311161054499474f8a022faa2b8c57111b51d3646d899f132e112c4a2474b9312267c4cb8b9711291d0e200838a8e830a5c4ce473d89320d9c7dd4737897e255a397ce8702f11c4e23c887a85ab003c389406785aa019a395c5fd07a1159e2b3872b1a6a0d7c634472b86b60d74637456798d634c41b08d3e882b073420a445d80321172241c4250acd014620e8482809f014402743af8c560eba0bcc1f902f11c160168704882b14047f640e9839a03a21e8c4ed003210541e884ba8e53096412d8cd88e4f3c8c7fb442b88563eaa375c88b129625d44b680e711a11b9e37382c90dd51c7e12d82451a1d1c6e4a987198522224a2edc94f0626253213ec27d176a048213cc5db03e609e2388ce0d193e0d746f9470f92960a4c4ba4709852e2332383c95313320a5c44946eb859a23b2373c917058e274236fc27904fe07d42aa4447976a111a36ccda31b560ccc61546778cee03fa36bc0f701fd1ade467896905962522359c62d0b651a9e467896310ce2522350c2c912ed067649b899b133206744a1469d93360b3446c40f581ea008a34cc8eb12791a1e6268df3066e385a341d02f1b45158e2b181328d030fdc1e28fd48b7b059c2de467f838e0ba22dec1b705a205942de45d797e63e9a171c61d05c5103e16c840e82f308240bc44418ba6057c7cd832686c7185c2eb8f211f090b86170836311fe106c4f4440f80fe05a4220416b82d6103a04ac1b3012a048233ec417084a235a334c4230cd105be0b7816d0b9d19de0b583da8807233c444896902b2258a0fec1d91cca34645f980db03fa100a338cbf3117119b64c7841f11b119a621488d88ccf0d845df4665806e3162328c03d1e0d15f62be84ba8c9f3b6c6db464b89323eea19cc8890672045c4af413d822e04f2323d023129518fe16c80fe851b2374465828d119918e64a48d3d12c518564a48ffb12c50ce64a483391111183e4cd8d3d12b118364b88d3d12950f7e00283df01fd15d626a85750495181e155853c8c03221c14988968bf3) (q (ReplayFast.packedGroup 6 0xb8602f831a81eb00743898f7b0ebe26b402f871f01ea0bac110821905c23a3c2b342e18e263dec2cb81ff9c0a0656552817384b61f5207ac05f003a03d20b6c4d30b2103d63898f7b0635017e00e801902da13dc275836501ea0b5c175822105da08641d484cf032a0a9c2aa805f0a220fdc19084bb16f20e3413681ff02e61cba02fc01909d613dc2aa801305c2064c6d98e2b021e017c1fb83c506460f82170c2e10a8e0dd422f42e185c20eec1fb42e1879e0fdc0218e5b05f9065607a801d05320b843b7819485c305b408d80f50532133c11083a904320bb416b801d0e3e00640098bc302f206542a3854502de0dd42f2814d0ab906560a68195079d05e6170879312d20b3446740f582da13ac27b801d0e3e0064141863702f2086c1c980d901a63fd408d84cf05460f542c882db0aaa0bc43b780f5060617fc73780bf02dd05e60bc82aa89df010c19642fd85b62cec5d1837f038105e60b6836505f905be00f853906e903d623983d505b605e40ff816f021a010407a42f189d600640098517029a0bc217ec3a90452132c17e8e3682db007438f82830ebe0eac4d6822101b2034c7fa82a307aa046c2c8816d0f2a13bc306416d8d321a8434e8f2302da245404d89ab0e6e1e2a116c2db045a07041c186d68a0f0f142188041012a0a02277c6690c1d130e44c88910832224a225ca03089511363a48132874702e42774375861239bc09940eb84520b742a285490a3a09aa00ec01d07de00742d883750442086c00e871f05060fcc0758bf31d2218547028fa70f5909ce6c58501123503ae00e801909d213d422483f30c4a15841f283750442086c13984f90e3e0a0c1d180d901a6185437c85ff0c0617142e1837301d6141c19283cf060a1da433687ad0f290dd600e856109f20eac1ba85c50e4d0dd637c801c84e713d400e871f050611ec1f28c0506ea088413984d30c2909ce10d84f907460364069827286eb007427a847b07ca301427c871f0756134c1ba896312b6170c3df841712c10dd6312828302f21f0c101829b04510c1600c8fa7021e1132139c0190c4a158427c81f902be08243dd81790a22170c1c689ab001a005426182730401007627c84f50e3e006400e83750abe177c2f083051dd63d441f88f55035206b40d783c307c628c43bf841109a61d0c7f78711115227744dd88f101ce2752182c3750bc2006400e84f9060a1f5c15382db0efe117e22f83f6860b006427483750aca17842ef801d0e3e12d42e0830509a51f5e3df896312b6105c212896109a2233a3eace1b1bee0cdc62847cd9a660d8463647cb9c523f6c3448dcb1aa6304c61847bf9be63f6c6a147ad90fa1efa39fcf5505550dd61ba82ed003a0ebc2f187278b7e159a31fc1d32065159e029890d04890dd600e831b8556053402942fd87ce301200ec01d0abe13a427c84f500320bf41f882a71fea1dcc20083a685fb007427484f909ea00643ea855f054618fc3b9401d89f21c7c518801d05fa114422783f107c6178c2ff86030b8a170c7fa83a70f5a0f3c1cc82fd0e3e28c400e8451089e0f8c2f185ff0c06170c27c83f11fea0e9c3d683cf054e17143dd87d906ea0df418d89aa86eb0dd41ad876711a21cfc160894086b70dd42b387470f5238a434786bb0e4e090412d835b019e36223d6c3c501d60e043e5435b8f5a0d6c12d8c9c8e7f150c61b47278f1e12aa17ec01d09d213e427a871f00320eac11082a30aaa0aac1f3814d079e0bf4393873e85fb0aac0a683a105fa1f3200ec4f9003a17143eb844f0bc51f5e1d582210fa30a0c30a401d946213e43e882d705d6088417682190fae0fc43dd801d054e165c3ecc019032636cc715810f1f3607fc02f47d789f21f443eac221075519b633e866c8fa70fc415547d18fa20f3c39f83d28fa3053415547cf98ce3f6c64347bf91d238847fd8d8b0a02268c16088e081f317d407c451d845208541d044b585ba1efa1d0c51d05450c1625a83a1060a1efa271c2d70432138a3e6c4cf0f97007c2f2855d84b215722bec3210af91f2628084ff124111be0bc846e8f8f140477047bf85ae1efa122c24518411f1624883388f87086430a45978b2e256a3e0c941058625da3a4c1790a2d165e4278965119e259c3a4891c840b38c410285968f7f399411447bd83e226b23ddc01909ea0dcc2f147b99a4635fc1248dcc8f6f3dc445387b58aa23d02283c01909ea141a3d9c0ff05620a82283c5e30bfe141a3d8c17d19491ebe7ac807a8f5b321c12d8c948f53083424684891bf91e9e1ac835f06c2115c6e147a18dae0a02397c72f1cb50c7600f80bf8bca096c046401d85ae006427a83af0bc617f42ff85bf06e60bdc18e82a10976007405f479f899608a22a1cdd51b0a372c2a18d2a8f2b30e46e483371bc51e4e6948fdb1b911e467c6899e8a131424114478f86be0d846e1478d9daa36c23c5cdf9194a0d74708437186ca0dc23c4cdb305021e1e0c98e8f12191e1657883be86eb18b41ba432f8a0240ea064c097019108c61188bcf065d011e10680468eff157c2ef83a108dd1d8e73b803c8e3f3bc433bc2210c67054c01e4195832a0f4a122c245187d18b638f8d4904823632304c5fd0c0a18242b143db89be0f6a07bc0f7046514262658e311c6d130e26f837d0ced0a366948cab02fe319a029c0530ec6) (ReplayFast.packedGroup 6 0x88413940a3814626644a9899705c612fc7ac42738436023630a808d17de3fec1398954811b26644c389970ad60232051cbef13e2253c4ab87370145051e4ae8965119e101c4ad40eb828e34340758d2685db0bb4578889288b7116c4394517886610dc21c8a0486c7155c1b1446f8bc2177c27484970ba2114c2a4846e8a0f19a428388de83bb077406e8907122e1074489415985b6056444f8b3e8a1b04cc25d84628a0f10944cd437588921aca17ac2f504a30dd4128824d1a9113be241843f1afa0b640e044e38abe177c2f0846e898705b434c44838d460ba20eec48303b91296288857c890b14ec518445786ca115a1abc09306ad11960158027005a31a46368025000d09de3ae857483eb07d413b445f859214321b1c2c906c5112e2c589808883264c20d8998887f0ba44538d7c812b025427e44318776060c0c08c5a882b058c0c843cf821e0424011413f827e1d5a1ddcccb1b2e05fc63c43838c52178a1c0c6291d490dfe1ed877d135504a6239857b02510dd669482551bc90ba617482f185e20dd421f8caa86eb09441278cb685d30ba41adc7291a420974654431d8a02410218dc5f50c110c0e181902504a209546934303a04a105468d42fd8b06345217acdbf1b2d0ae62b682b885e3094c126825519cd03ce079822e85db2bc43bd41dd93f207720cac19507de1f4c0ca42eb89320b8627c82cf9c8e064a0dfc1bf0c161a520cac01d032a0a64029429b99c634a412f8de485330f2c00e419586d20eaa07ace311c6e03d2083c56b022e041c1ec413f832a04fa140c371075508363d4820d1a72121469b426f8c323202120cdc520ba349a116cd27030631b2107c5e10efd080e54289bf148907fe1e783e3086107f66758cf7066e2ff20eeca01083e28520cac181030631820b7c5df0bc20bd20a3c77104b2090466240f192d240744b140ed9342266421388dc80cf1864290405f91ba025c42e405b836a06b40c540478a3e236a00ec05f07e20f8c1f7871f003a28c402382a700ce1b440ee819303220f141e6816302de0bb410c8f5501da315402d831c81db38ac6d981bd0e2626ac3c380ed06b61f02076c01f09561e543d3876701d9023625f851f118e164a033c05f07e20fbc15383e30e3e00745188047003205bc17582ed0432019c27b84eb1eaa31542aa80f1011a02fc02dc2db064e110412585d3065211cc02d87b2811b007c0af814680cf05bc10c805f07e20fbc1538ff507c61c7c00e8a31008e1d7c3898f7b00ce0b6c05f832d064e010c046805280cf007c0af806682df017c1f787d282db3a2c7bd414785b60fc41f183ef0032381400f844f06ca0e3c7378507065216d402183ce80cf0b6c702801f089e11441d38a230702019c3d9827102dd023617682eb011a02fc1c0837f00ce040e13782710f660b4407f406782062cec2774047808e017c00e8067028e07747158db3037a3d544d9414780ce017c7aa816c80cf017c023801d08a2019c7158db3037a25a4161893e80cf017c023801d02da088410c83f107c60fbc2cb838f028e25a416688470f361e7447188f310ea23ec47a85cf00cd05e60bc88e711fd05e616682c1137105b6023801d0d6d056616b82d90d31023610c808c828f27bc16688fc82430fbc267404780be0fc41f7873f1462017c02383f1089e0fbc00e80f19ef60aac389838f09c5011e38f805f07e20fbc1538ff50556098410c896712ca213c023891d0c3207e425240ed8a863782046c20304da396c7a7804307a5011e3e7808d1a5634046918c091fc21924023408d8e8e1ea43e5405f80be16c402f871f011a048470285ab032903ae1218cb0811b017c2d8808d0432048411083a900be0a6c1d5836501ea3fac175801d0e3e0a0c07585ab07ca03b41c38e8f03261edc07e862d098603c43b6899a81e32bc4078806b1e6e187c3a540f190920efc42d40ed80be1c7c00e8121011a088410c829b07520eac1b280f501d60a0c1f28feb0432088434e844b15e2166c1df815900d61d2a075c3591fd60a6c14184ab0b560f9407581930f6e1ee4106803311761192075c2210432112c57881590b3601ac0538c150e96305c79e820f1c99023602f85b10ab6006402f80eb09ee13ac224812101e20e4c1b283590e3e086c04680d301b2030416d829d0b560f942d78507079e03b40a38e8f1b661e820a3c043065215fc16785e50f5228fa075c55b02420074389875f0e3e017c078821b011a034c06c82830aee051c3c480eb0dcd051e2bb82db003e16bc51183750f660a02046c08d092211ea046c15f003e179412d85ab011903c607883aa8243017c3e8822104323fac48e888912ca1e144b140f582be08042598059071903c61b283a90452132c26b8e3681d73fec46682cd12b1017e26780f500be007438f80eb054e046c0a38f7b1d160f9c15182d705d60bb42718bc30242134c0784147899e03ac153811b00be007438f81ff025b233c4b489671672258a078c36b069605e2075c2db00be007438f8019050603ac1108bf31fea07f473a814707ce02cc194816c81d70b6c07a805f003a03c47bd80eb05da0a642da84e306d60e0c22f40eb8c6e03aa078c2e10532086417682eb003203d427584f70aaa017c00e871f06d607fc1fb812d05060bc40298281078a03c42018fd5045a1e1a178c26d0489))) (q (ReplayFast.packedGroup 6 0x13c427983dd04d2064c32343dd8e2239e2059c0b306d63fca004c2f10a220e14190800881671dcc05942f18a2202dc799423f866e121c11f40ef81de0f74178801d19b103be077836919f10f1672e8e39053d03be20a83c5092a0c3c00683dd19f20eac072841708e212a4256906d06aa133c25483dd156e03bc2e1875e882f0f1420a849519f20f7454483aa882b0f141ee812087c33ccc1d543c599f20f142538c02878b33f465b808b0d1e19646318027078a33e21eec53719f10f6e1118632809f117402743c599f6001c006849906d214dc65f8ce7010e02840c18cf301323ef44d580c107020eaa1adc35b0ac50ede437883f10ca398c43541f58d9207d45214061892e018425c832d07ba0cac7e381f30b460c241a085470af214540af4217980a132c70f8216876b3a0c1d543358e1223720f6c03303d905be24b847502dd0c16182899b083a25c2182c4170add0b861708c071a3e345c7a68cfe85c3352c7ed8c2503f6353a0e0c209158e28d45ac81fa81ef070407b429f80623f7a142c4890f55098623884670ee61dba015c02b1a0901be1128a30805708941308d4d053e35a4170806f183a00ac08e8d75066a35b414284b900c235dc7f182491ab101be33b82e0805709846a6802b1e5e35b2015c04b00560b8403880c100de195438a83051aea12247ec85851fe90c161308d4d053e35a4112811c85c33574170825319790b86170829f98ea41741b08d7284c30edc60e802b04c20ed46bb83c91ad20a7c32a86bd18ea033c6b9429f80920894060806f06660cdc6b68d75095a124c7e5426184c20a7a142c22507b635d424985a9098e12b46b6833305090a7e1828d7684c33074015804900e203041e28d7507b601bc32686550cc21c547f0829f04c23c721edc33705090f1611285a9099d0ede06b8d70876b09546ae430584b6358a170c3cb1ad10a161e48d6884fb0db41d3426388ae00541f0408f8912022c19a808e847f24040018704821f13cc00e404f9ad6013a084c0d1076901e60498078812b0b3416488cc80c7018c50f84f90102099c4d58f3b01ae3b6427882eb003a13a427a8019032600ec5268095045e388a031c02309e213e403182eb003a064c1d580db879a0c0a031c1d9004613e40c984f105d6018c00e903909d213d400c8e2b1f4e036c71780e506da04241e684c08213180408887671b7a36d46428d99185a3584232823f0141018e24884f1032638ac6d9810f0212098c22e8305002a018c2648e5700ed098e13184f1004609f42b084f907aa0eac181427d89e2133a131c49505c1058e0a58e6882c301ac428411d892a11ea011c023032503a61318b328047008c1e286851dd611440c8836507b5008e08d84f509d236cc79f827d0032008c27e83cd0905008e08784f91dd60f2c2788451032205840b181b71c5636cc79f83ef04fa40e400c80fd0c521ddc01183e3079a0e0c02a80f90f7616fc3d983b70fb2047407482851142087c4dd42858576269c4db8285043d03a600f80e884fb0f2c1ea411d882a044413e889a81d3276c08e88a901d226ea081c0311f8a1eaa07bc10301ed11d631384930bbe139429384750a050fd61fa83aa899b175457c44c58e02068476444c3822e3dda23fc0a70a0211fa258c2970f5d0bfe0e5806b0c3a0a5c7d28ece815302a43a282ff0cb912ae0e5806b1ca5127e24f861f1449127e4cb8619133109ee5da827b0a920d02237c2d70811118e16b82db1135117611280d7099e169c5188302889b1d843004035806a1992220cd2f055d103e68e905d1b45102e5318361169d05de248817713590f86256900080fb03741d54017801e005c03e43d589e200721ccc53707550dce1f783f105510d6e252846285a300fc00342b98a6e007206ec4f301b9026e4aa809b132d0ac6731898884f300641e741a78bda069a139c499003908ee2588dfe81d31884074411d935e22ac08e889c83bf194c262412388822372086c10d12b5027e3c58c45013d02361bd8093011a0b42086c97512e625b4568896a81bb007427584f91e0502fe2b888ce8167177c2f0849e804707cc03080228163006415c40a38b4e133a046c40b06a901de00c83730eb101d618d83e080e3046c139801900e206ec05880b3021a034474f4071811a01dc00c8075081e05140a583f304e60d6c06b821b0442028c174849708de0ab403840a3913e0ba40d88fb905d230bc26184f91d8902360ef80db07e60fc41f3801904e60d6c112821b0442133c11d8f6107aa0f341e280a3011a0374091845d017e194435340bf844a133c05f412382460b6c10d82251aaa13dc27c84eb0c6e1a6413c85550562113206ec1df07aa048c7b082db1d3a3bdc5ff85f50c0a04341cc8093203d0236051822509b230146aa83791dee17f407c8783011a103406e8250847708941f983f107ce227c04640a3844a133c31c80a3003e1e5425584d906f21e3c6aa870e816b08ec05a445d8e1e087c2664217980a085c2658bde867711ac19d435b86b6042c13981df0a3a01d403b845c8a3b042c2dd851c86b70f24139835b0796035c21540719d3a01c413c452187ce177228ec3cb02a90d6e1e581df04e60f241128f6107ce0fc41f98221113e0d6c0514273823609ca203c48d0e590b8e33687688147028c2c7427387e60fc41f38283044a) (q (ReplayFast.packedGroup 6 0x115c1bc80151fd21dd45ee402782f62edc0498a53004e2f2c1688cef01de2e9c179804b05720ecc071864082f705ec1af8bd882f705ec5c78bcb05a203bc0498a53004e359c369865b164e3edc0bf8bd882f7024c5298bcb06ba359c36586bf0a6e1b0435a82cf02f62e9c3e28bdc81272f2c2538b8f15ea024c5db81f706b22a046b386bf20c107de5e58093176e129c5c7843708662a041ae80d7010225b41f58970812707dc5e5809186ca115c1bc80910126081407241f795ea2e9c5e584a7171e10e421b82a106b20d945408bb71ace07dc36583310d822f74248852f08f6294458942a197960b5c5ee845d0a5e0a8216bcba71796129c5c78331062e18ec35a8b0083ef123c0fb42d58de210b2167c439086e012c199831885730f045e842a1870a0fd4804429f8d3e01e60488078827301ac0a48f13027100ae0438089005505de297845d09220d9426f8fbd074e0eac1be837b0c5201e40bb89ab0b8606ba123c2470e210016002832884d713fc77d42098266170c104416f803205ba102c451040909a6638817f1a9100260048fc32055092e29b83a70f3e088c1da402d805a0d6a0b7c02d02dd01e60168078821300b40844177805a05da07bc02d01ed03ce01680f2846300b41184249805a1432123c02d06fd091601687bc841f00b41074239805a0a8211bc02d09c108260168350840b00b41ef4203805a0ec2070c02d01c10016016800483f300b417c41f1805a0bea0efc02d0611075e01682f6838300b413541b7805a092a0d7c02d03e104ee016813a826700b409940ff805a03fa0d3c03b14990646230820482cb4174666414983963c6a05cc0b9079d042e29b8f270326042c0a482230a6e14c427884f3044a02040b2807302e739fc4b4895b0846258a0b2ce05154a0f340b9410b83ae064c0858190829313b427982ce821713b42798e4709ce38bc29b8711021613cc0da84e71c5e14dc112852b0a6213b47238081029209fc289895a829300b427385370a6a14ac0b2816709da13c400c82230556052422483470b7a1544122418f8e6e25220c6cadf097e069a0c5c27309f5056614b8c4082330de41c840e987e20ea2047c33317e1019e24a8338806b00d46728cab01d22fdc045868f0d76046401a8ce5195603a45fb808b0d1e196434486bf18ba32ec670853706d2338c033835f053e3974060827c80cf022c345863d0d1218ec2448cdf19de33747f28fd9011e293c27f8ecb1cbe019a08cc6cd19b503a667084a719563174018803519ca1224714868f0d76336c3cb8ce2806b03a466d8cab091e00d42988e290d1e1aec62e8cdb099e169c0778fd719c503a629883c9082d01a61268239049e329a01fc1cb1d763dda016c069005a0f2c1e4803f0c0617ec0d781b705ae063c2f1815880d300fc0748b11005900fe0c5803f00d200b40038bc880d301a401f802d04be09240038aa714b62cda034c03f005a001c570403f80d200fc29b8ae0807f01a429b802d007e2a9c08c8247166d04660078b8480d301a416d82d706e501a60c68119038201a41d541c1805a00fc7e98a72831b0a0c016803f05b206bc0db82d7038213e40c6869908e90706016803f035e06dc16b8fc9031a0b8c75e4119861a00b2074c0e9044a28c408c818b879200b208cc0e9005a1254544847305b610fa074c5310e1901a60388b5e809309a4422845a8073121c7b1402d80d200e403280490316030403880e900ca082454282db05ae0cdc0168bed038103a603882db05ae10245a9404980d2012415c8bc4809300e4542877505722b8201cc069150a012401c801d0a6e29145428069009200e41ed801c80732b1c5a98a630072046434786bb019e2d3a024c04905b60b5c44f404980920fcc14180c1041207e416b844d0506062c034846305b20b6c3ae854905aa08da024c2db05ae012407483f310c1062e10481f905ba0b5c1ee40e985b60b5c2c6404980e20b6c237402d809200b424384a3066e077a034c06901d22b1c16d82dd05ae102403882290a762b82074c2db05ba0b5c2d8818a80d30b6c16e82d701d201a42d4818b855201c4298822880d301a40c58a39049a28d20c5c531098d03a616d82d9090601a40748485148903a616b863280d3019403482d9035e06dc16d82d7090a15cc25a8b65031613c434c4069899208240fc806504fe2a142d380e9135a12b4101806881d3169c24780391c521a243308aed201612b40348333169203a45668253153901a6104848f05b60b5c62380690bd2102a264c2db05b2120a074c209093612b40748f78898f0b7416b845d04511306310867e8973021c0f64477844a01c444a447591b227c4466446b8f2225a2233c467030205fc64544678f62378a232c193086304fc468441589f213a420a84911c8e105e51882e8882b1d9426743dd84fe08a21dec1f309c50c6e239831a877713e44ad4035860200d21c2c45d010109ce2768272830f392c0c3420583e6081218dc46b07790bc624b877284d3070c0e281c71079025604a8959058e237a113c4310776320c0be8cd4837f0c6c22483f6825704ac6a284871a6504ae244848f1be900260048511016e10f2059c12b2099002617885110d2a06ec0d681b5070a0c8425c80b7037e0e2423b847308e2119c00484fd044e35ac01d8269044602cc21f42698452) (ReplayFast.packedGroup 6 0x3354669853706d232e40038cd7009e334401587ab091a03bc010855f0e25013e24c84151f7900ae34786590d121afc19e802a800f334c003800d1972013c5fa836918b602b46548cd501161a24347863b0d7e19640b28cd100570d7c72e802b04f905960278bf519a60da467781511b0e333a081c2151c69013e081804f1999040e180810302f601c40b283f102ed05ee7348cd282cb14dc669410386b20594654404f8c960d64654804f19ae122462d873d19a2089c08141778756334a0b7c899052e2562054c117039601ac054414183860a54596409d91b6234c421863f11b100ae060802b013904ee25482251c4d005600a86668273108c4c740b38c3602ca07cc0c50cae3f0207bc48b0615028631285611d49027e0fe8aa504b23812025c11b00c5000e0018678805b13543ac4029861e09fa013c9b320c61ada012c0f707a50086010802500321012010cb8d0ebe0082012c16f0bbe04ea010c405092626b40bd8340800700b401381410412008421a843300520d84001802502fe10b437a86b908fa0d940488ba10b4e0812012c027005a07dc0488a9e800705041048361005a07dc0138021004a000c55985a706ca0812001c14104120d8421c8435086e10cc0bf842d0de21bdc37a863b0cb61ae43cb8455063e000c7954029805a07dc0138209155e012c0148b9b03d62f5400c81768053009c014802d06f20f8c2ee404b83ee2abc01680270412008452583c3179a0ecc37086430d821ae416786cd1736098c5ea40258412121c0a0803306620094183402d85ae07dc0a08021005a0f0c14f402d85ae009c0a080211ace1b3c37a802d0b4e4022016c2090282012c24381f717aa027c5594029886a10cc4c782d9004e08240a08433005a0894050813901f2241c01488f88273009c0a08225041210cc436886900530d8416b80290a5e2f5207cc141014210cc04b89d9086e10cc0a0809713ea066c0d181a507ce22c4171817f02710286279802d85b2009c01084370866028407c82db120e24443d282d7069e0dec150849705723fcc1de802c85b7028421982db05ba25c2171c2db16d50b76104814106c22daa07cc0e5004d028607c802707260d6406081f70282082401983650056027432b80a10d7e359c14f40f985ba009c1d4834b05b210cc07c82db11b103e60fb814116c600d407c8b6a85bb0eac01342db83ee05040be8183155d0b660fb819285af08240a0835d06c22ec215cc4970bc214cc27d4027804e07dc55440278042009c1e18bba804f08241d986e30de60c040a084350866009c6858bc0853f10d42198bb1154611645d6420980420f240a08b83053e2e2415c8b7706be0824369865b15aa00c458e87a316b50ae65bd853b00420064150c49306ca137c1028fbd0b420ddc2ef81ae853f050414f868d050a2b5214fc64300420f341e18b7f153108261af8d6683ef0f340104141804205041e68a56828300840a0864307660f0c53c414183ee29b43468a5d091e0502102c4df02de3d920fbc3c9004107ae198802506dd05ee26e813a81f3022421c843506be330c04f40a18772145a04fc43508660d7c685404b86ba41946b3402986620cdc5cd829f1495009e53a8bc106c22dea012ce3d062d008601080270052009c0bd804b09320c3c7238025013e297412d8a68813f027c5608acf15d22b741a48e390141027e01380f9004e027c1af81ea813f009c04f81eb84b62d8a04fc439086a02241a186d30cb6028412f80348097012c04f8ad4809707ac29b801d03ee29ec5748bb106ba012a0bdc02702f607ac29b801d05ea14dc00e81f783ee08140c1825b14b908165678255168107de0fb8b5b14d22c642458361097107de21a84330baa10bc37a86b904b629747eb8ad483d729d45908ae316ce2f045bd8087091a024a0bdc02702f61264187800d135614dc1d58381041500a60bd835906ca0da406e8029009629a41268a648097027c02580f984b62daa04fc25b16b5012e7eb86b50d7e096c6b38b628053297456a8ac1159e2ba4245808700950086010802700520da40bd4029844a0074013802106b20304110821b013e29d4571848d0051027e013839f040a03e2014ca3f1641008601080270442089406081eb003a00a40fb809f040b10cc038871a813f10e421b8e73013e0fa44bc409f80e208942678e3b0896027a0fbc439168a2d3458b8ac914ca0d741e241eb804e12647238021044201c4219819303d603e438d81ed87de18020f5c02702f608942f78439086e0a0c0f5839707c6242c5038eb5138d07ae1418499061e002c013817b0032089407281eb08e2136c836832d03da0ee421d41ed8bde10d42198a1312263ad44e641eb804e05ec1128435086e10cc78181eb0eb20f942e18a0c83d701c41554021804e088403882250866008424c820b061e00344d583810b861d6438382ab01f105ee571825b16cd00861108225003a009c07c8029004103e6564825b168100a606b8302804301c40608027004200a412a8a2c8043137c1128435086600842678e3301f218943ac82090b8639cc4c74029804e10dc106817b00522bbc0478b8882f7009c12a843915c62b641bc84d90ea1024e1b0804b830607b2013ca8115ea2c9c04381eb02f62edc0498a53004e2e3c0258ba7059e07be361869103dd012e0498a531796)))) (q (q (ReplayFast.packedGroup 6 0xe6409f824711a101e603880d71c7e181c14381b10ed1017e02882250549014605683cd0732350c6db825319e900a62768029044a020400c84f109ce088c05684531ef607e444f8db68053089421e400d844a4034278815109da137c00c800d06aa00a413f83c11c8e0f24015819f0a620dd40288e971ca21cac20840518a1600640df83f7049214cc7fe4029844a020429b83f3001a137c1aa801908a6088c0858f230d32227c6ca400d844a003403c8028807f20ec04b887080430084028892b007e03b2028c219004100fe010818712ce029c0288897007e2684010808d1332146430982090955014604683f1133100fe04689990042008c27c822111ba25d4741885d00be086414181c51256029c065865f0cde02344cc83e307e2259c4c584c3112d0086010803f00a203244ba405189f2008201fc08d1332008401188dd058e255a010c0a90312008480a808d1e7e2662010c957011a2664054818907e2225c0e6899d0c420b9c354870b134200844ba80510da2264a010c957011a26641f88897039a02a44ce862105ce133c4b381231bba00fc42e85d7032600847ae852c8193255c054899d011a266401188dd1da61abc33183f1112e03240a38f52819321742e480c8828f255c054899d011a266401188dd072e09ac4c0412392ae02a44ce8621011a26641ce838f10ba11144c040a992ae02344cc80a911ba008c4d0821d12560b24112885d014e02344cc80231342185c1f8889703a20b9c35786630292259a054c21d09e226840548975044a05d402f89570596185c42e8807125502a64ab808d015103b6110885c811b0234221812301da268446e8147032e255a0a3c14712560234221812301da088442e831d030f088c4ce41478246023410c821d0311048e04688dd0886051c0c389571e46048c1638ea0830f061c42e84f1133a023446e821912560ff40d041878442255c278808d11ba072422181c7030e1abc381822a838f08840388600828f251c0a381a189f225d20a3c4f1133a06844ab822110ba023446e83fd028d068604688dd057a34f20adc15b1a2102360d089a1038e26740468221043221744958501070e264c20c9040838f088c046c957034202344d041a180c606842688992834301c442e81a11256071c4ab8223133a13e439c8974838f068403882df021608a20d0c2191e76255c4a382bb1a7902a64cc83f107c6225c4c5822512ce3b9446e885d015226041ff8993042a13e44d041899342255c46e899d040a259c0c48071112e068416581c70882082a10ac2cb038e10847734189933a255c165885d0e42384c0c486af130225d436383ff071e264c7718f4b0451081646e8957134226640768196834323744ab89a1034221744ce82050417086c4954205859620320d0c99d12ce0b2c098806b040a1c8470981890d5e26043b386630d8e0ffc377899312563b8c19e8dc6807f081410487370272008c235829100d641ac0d0803e840b12fc105849f13323e5c3808127040a04e2105c4bf133204e439b82911ff5082609c84bf1d060a0c102865f0cde130c1f1898a840b05240538147843224aa09cc895112e12fc44440dd81ba062a086c06b12c502de44a885b00d62592046c2c91a79009605b8537016e00941d583f10796129c0468138804b02dc012839707de0f8c0864025816e088403885f10023034c06c83c9079600442cf85af03163a040124011879200ac0088481005a082c83740b78932391c05b810b086102de05b814704160814114838910a225cc4a5896b0d420e92102c0b704323d544288973123e0cbc4b841478932391c1758430816f006424c82211f76391c5f988b9016e3a4420a83bb1d8a00ac29240b789320c3c0058fbb0eb6313c3af820b016e02c4209832b1d8a14940a341fd84a6093401a41f79f7a1c420fac62f0a0907ae26c8c05064207d20ebc949111225a41b18966834b15dc223419b91023bb4446418b83be062a01cc15f09660e2a019c0210a5a006438f819b06b20dac26f8497034a114c4988d95191237746e2803309420a2401c41a586b2020406081a39912349c6ee8de91ac9066e010901312b505ee09f88ce82ef1d4c44d40218c960d6439e84a707960f0401a8ddb1912374c09f8dd9005e0082051c5310145059601a8c2f04a608f4684404d929224c4026893e82770bbc0d68e83027638cc3e28281071505861b8838a82773a0c7ff849108f60bbc0d5839b0c56389c0d785c5043208c4711413983262f84468412f825e04e46cc82531a5504e612782591a3d04be0038035049a32d207fc199081100b62b0802c81f312fc6ee408d92b6058444540118a76133c1f78495090a133c033847b061e00442348449001a03941d5813b20da0d54038800f00160f042d683e51f3e023409781d720cd023606c80d307de03fc072808d20dd02b6182896f02722652027c22f0f6a08ca012c02505d100ae1e583c9015a00ac02783c9079602b40158193006a097c646817f11a20d7c0298cef1bad00ae0c980f90056319c14688d106be349c6778d2481f303bc1348c7111a20d7c6a38cef1a8100ae12e8c59030623441af802b19de32ba056c0ad1a5232cc12e8d48815b0a6c027c25904b603ba015ccb104ba349a010c0e301f1001e66a8c5b000e33341b0905d1951001e62d80ad1952) (q (ReplayFast.packedGroup 6 0xfbc01083f1009e221c5c3888e809f2a5c1f183ef004218440e5806b009e25344bc813d0baa1672027c3e307de00845b882ff129d0126026804710be013c024895907de00841f8889905fe25a2024c3ef00420fc444c885f07c625a44c680510506130c5b8867313061cd454b804880a318d41eb404f808e0d64056804d070e217c4cd895909a2013c44c829112b1013e0e98f0e809b0d6402680ad04ce011a026c22100e208941f78021009a267c44c895908d612c2026c04707de0084112841d009a099c02b8960809b0fbc010822100e208941338991112212c44a84047808e141c027822500e20884026842911b621c446688cf07de15c42588020809b011c283804f044201c411288df133e22644ac8621038601341f780210ad605bc23580df03021faa027c0470a0e0154421804f00f23d541f888cf07de21c4035805080f323341f8887107de013c0108e63119d015602385070852217c0e2809700aa01e41f8889880f3256403c804c80ab01347aa83f112d20fbc44c806b018e00842fc8eef130619cc1ca8735009309944cf40478092011c04680550cda020c2e186f9014200841ac84f112c6133c1d580f9132d02861638952811b015402380490cda020c42c80970b8618ac046889301423c442f183c707a902860418859012e170c7cf894301420b04010862b0446265c1228c8b097e258a046c131011a3e7c4a182c10b8604c404684110142008414a81570202161c42c81850cf619bc64d8962811b170c37c808c81070884041408d91260ee44c381170042023437686750281020e03888930386170c37c8225132e254c310807111260084383808302e2388417286ab0d5a1cc438b8faf12c5020e4a980831d2202347108a0a811b0eb41dc8f95130d012602a80490442089404680a992ca0f8c1f78085004102361f786291dba08841cb8071011a252475483ed12b902360108071097e147c38e87250dd21ac405483e3011902a60e384c0811b1d544434085844a11dc158895480af12fc4c840498092088c0248055083e015c1c08e8300bf0f2400e404980aa13c402483e307e2223c44383ef004204e42b5815c809301541f184f10092017c4af807987de039c010405f80aa107c278805700be3d440d4808307860e0202fc04907e202041f78021099e0a5c15583e306b20e041e483c3043e04641a9404987de25241f1894f109a01ac4aa83f1009200840c786190c021b9202bc96110ae025c02b8f5500be254202bc85712c20fc44488057072a264402f895107de008423f82191249017e1f8889105fe0fbc010405790ae25841f8889112f6031c1f1898480ab011c46c83f110e2015c01088cf00be08947a983e300aa236c05f839711aa18642ca88d280bf233c1f888711086172c02f83e31eaa2354028c05105063a0a028c1cb0042014458d88db072a234a02fc021119e210c1f8887105fe233202bc04707de2362028c6190a32072c03585710dc9011e212867d00a2011a02ac283052e38fc466404789e221c40e785c311b6233c57e86f90e021c5c0234051884a01c442181d307e613c446d8afd0e021c5c46780478ae2011a027c3e311a901361f1898c807703fc3004033837a03ca00ac01f0bca093410f400b80160052014c1cd02b10036141844c801300340a5815300120ba2006c0090ec6003400bc3cb05d1003604080d51cd208841128763070a0024032800d05d203f401d8f5d0042005c0bb889b0bea16042e64017972622244b2826f129100363b18009010208841c2808101a2035476c8a1f1cd20ba401d8e930406069c0d2800d1d1e013c026400d8016015c02a81a508122e4a004c00907de0f2438f801700f2028c040821b001200341f18f7b08e615240948e8b1f860a1c5c9876a802f0fc4004400d8bc23d4c0f18080801301442d1800d001218dc05183c90e3e01e402f8497003200a411084eb0102005c0a5845303260f9c3b789b502da3f0c019817900d22e4a028c0a300121c7c02f8019005201442fe85ff0a8e004c25d808500e21a5c11484cb0a41021602f80a300a217f42ff80190052151c00984bb1eba0d6400683c900f202041108193012a0902028c00907921c7c03c805f092e006401484eb00a2287c04081bf0442086c099808d01460f24042408d837e13f413d83c30366144416940859db226d420482b5009a2e4c11d836a80a3125c01484eb00321c7c03c805f00e2114c00b89b51c4500a600c800d00121c7c02f84970ebe3ef41e1843b00a1003638f807900be125c2ef801909f20f0c2af820f00a23ab41a9841102a206d43a14009878613cc0428153003214c403c805f001a00a41f3831b081a00242fe852107a101e6734816301ae054c05180790be6113c2d185330bc20eac1b2808d0a92064c23983a90bee0f9c7e1812d071a06d401082b70e9a12fc097408d80f2168c2f08f7a80f301e429b80d707c101e603c853706ca39a40a980d700be125c00c869709d6114c28440798a6e035c0748e6880bf01e41f98055092e01e40a9805f077a3dea02fc1f308e6017c103407980aa040c0d38e6903e60f240408763044a3cbc10d8fcf1dea080423882f10ebe0dac13081f106ae042413a80b480bf11e42a485d080a301e4028805f044a168c2cc823680f30f343258561009601e4040814f028a) (ReplayFast.packedGroup 6 0x6c408880910092088402583970055012e0d8835901ca04447f780910092088411286d11e46012c00b89491e021f1a024c0090a821b641b080308087011c6d1403198f6345c0188d5b010e36440048c25009a1a24347863b0cb2010c1ac804f1b4a014404c80c1009101466c881831b45013e0518da71b22096c68b404d84b60a146d380a31b4901266d08537074e04441b683791fca3672021c0310f46368a016c5b1005a028c174402d81463fac318800f03ca396402181ab04323bcc0cc802c807f1f24535402b808e39fa012c1f708c900760e98a11098a153a008c0bb0172016a007c011004a00ac01f8273003a13e4723830f001e01240ca83af070616fc11a83d2809300ac02f403f804a0fc401283ef0056017c155803f004a0aac31a82a700563d5406e827107a500fe0158025003a0b447aa402b8446012419f8025804a004403e802b004a017a015c02b004a007424c8e4700a500ae01581930796043a015c0250022043c00b8367079604fc04e884311b20e240e983bf1191009629b8273002214fc14180490102042c27984f100560094723813f008e02046268c9f0b9600fa015c223007a00ac79181dd0d0e05ca01ecd271b8a404c7028c468057088c34c401180220884038803d044a00741b48bf31f4e13e41ac806f0442030404a81a28023013401582250b3e16bc0c5801d079209cc03b86f908e6171400885668057089400e804d044201c415483f70056283a026c22100e20cfa025c017123623243e48eb4805b13bc21f833b0901006e00d8625005a1f147138e3308d212bc0d785c5001204ec11484f9082a092c39987111d8a12741dd401b8036018c00482b28037042c2b081950036018a024c537029a088c025804909ce00642768555053a13c40a6822307420c54029404b84460534024826d01d5012615185ab00a500e61008059007100ce20083710e85005e00b899f009e265c0248427006600847ba86fd0e160b342ab8e8d058a16dc4a28f231321012646d804902362252024c8db009200cc0108955009e265c00b899f0592277a024c1db00aa00cc0108017133e155c0278997009a216c0e985b90586176420c8387132100ce00b899f009e265c02489550096236c1c381db1e5a36cc7158991116a2514019841912720b0c7b7404b802e267c02789971eea1c04093804912aa013442d81d304323fac49480a7016e0332024c04f132e005c4cf82c913e20a441f98894802f013c4cb804912aa188c00b804d10b61be42e185c509f2012c4c888e912e6056c46d404989f225cc023804f009a005c7f58050802f005c27c8972802f015c44a8017050601247888954802f013c0268021132e015c44a885b0236236c04b886712aa086400b892880af013c026813109f225cc0238051810202dc1d58c4c809f01341f880b7009a013c4aa885b07e20fbc44a802105fe2592027c04d10b6013c1f888db07de0f8c44a8023004226240e5899f0c223a0c14185570b39013e1f783f100a225147418895009e171402f838280a33a0c0ba82c107e21a6c14c8034809f04044cf804d10b6071401090110c22155c56183e31311013602682df0152013c46d899700a23ca44cf4051932e013c0388d3d05be23a42e286f909f21d044b980470135013e028899f03b2013c15f80559d1e2512028c07100c5013e028802107de013a028c2df12ca02141f1804f9a7a265a026c22112a9012614983f3004100a600484d2802f029c059400b81c60fec06282d4800b0f2400b40038442089410d831100e2012444a895512520734005839703ce0e7426c897f127202bc77686dd0d62000c0ab800501c20fa43af802100c614a447480288017089410d80491252255403888951cd2057c3e28311132e188c50886ff0df61ba436a8eed12fe0e4c4b9804700161a4c0158682801701c411288950f8a0c445218989022e0f6458185690042002c78f875f0659012610d83110092013448d804f0e9e254a027c31100920e5c02784d9125d013610d804c809f08943e28397073a1f2428d802107d218bc1938277036e177c3af404d8622088402481cd00e2057c02683970f9213642048e60809b012402681cd00e2249c28087191cc101360e6822b01560efc7fd8d8b0dfe008414585ed0dd224640cc8a4302260f64491404980e2220444385011b1e1c8c38186db03360e4c1cb888b1126011c0ea8e7c808f011c025804d008e012420e804f00a20f8c1f780210c220fc41c38e8310ae22444b089850506072c2ab806b0b390146023804f06b20e1c056404f809e01242118783008e01341ac80ad00a2254c30b885902ce38743578663043a249c3778ed7021a224a028c95310b207441ac89970f060e94736897d0bd6140422f892700420f941d582171f05013e024841d009a011c1f883ef009e014402a83e30042221c4a7884d039618442ab859d00d63cc202ac05107de008430883f100aa01e40e6805701fa020c1f185571649020e0e683ef00420fc417f8e610bd6075a03cc83b03a2117c2f58e6080af0fbc010900310ae0bfc4b040558042216c1f18b87131101461f783f10c01013e1f783f1009201341f180510c02013a028c3ef1e61013e0238a9707c60fbc010861107e2013c41d884d10a621540e68b0f06261bb408386b10baa0b92027c04707c6))) (q (ReplayFast.packedGroup 6 0x21c049400b800e0034009803f0996002c7c183e31809002e0068007002600a4267800f071e0a9402780190ece1a8400540198086011c12840138052003c001863700b2005427b8515006e07ac01c4007801a003c00383ef000613ac27b8063002616cc31880150096001c00783ef000613ac27b8063002616cc318803e802b00a400a401387de000c014802d001a13dc0224007801a003c05180190052168c2cc81df1fe6028c24b800d001e070400983c907de0f341e180090082064c0038061006e00cc0d68e5900b1001e147832500560134003404b89ae00da022c47b002b132c02c400d801a00a400a804500ae014c1b2836909f207fc014805f055901160048015008a064c0bd4045802a003c18180a30792027a00ac00f002a036a01ac0290241005600483cb0052015c02f83f107c6003c014805309f2015c01d84cf0c02016410b821f00690036006800f079a005201fc02900b100ee0f4800f0c6a396201cc005099500ae1a5806e804b13e4001c0090052000c01580290006013c0258025001e00fc1b080450072025c01d88ce808b00940148003001e006c267804f0d0d00fe0148003001e009400d84cf002e0084027895b0ece25c402a8e07154a09547c740258052000c00783030052013c24b83cd004900167188029000a03d41b28002806f00a47c18515017a00dc0014007800e00fc68e824f1a5100fe12c82531b2d001e65981fd000d006600c80448003000401f4037800200da01ac0010069004600c8010804f0064013407780020582019c001003200ca00dc001003501d600c816880e700041db4071803201d2037c01902d501b600082ec80d3000429e4067800212da032c0190a45004e00c801280c70064224405f8002275a02ec019023d016e00c812480b30004114405780020ea202ac00110a1014e00083a680a30c34020404d80a226542c4898e808b143c288846c807f006407d8553074600ca01ec03d009e30c201ecc09007e002c01e868f0d762f940678c38807f00fc60480a3187a16c412a8c22807f402461a403d8912022c3d58be480770acc03140398002213a001c003075500de0148f7d02c100d601489490b4a26cc79f807e803b003c7418029002e179c2f685eb0a02249c496801d0372008402485c7099a002a00ec1db03c223244408645114605f400e401f9d5207d4753400b8016003c6cc400b8052007c01a804f1b9600dc6ee803b00720d641b28de31baa322c233800b07520db40048c3b026e00f4335810504ae038c6f383c31bc100f604486bd0da60d143cb400b9bba00e400f803508ce378c64583651baa0d64221800b1bc20f0c01e8de68073378c0278dcb003e00d4645846703260d84468401f807e34ac6ee82d11b96123c64587ab0d1e1aec022801f012200e2022cddd05a2372c62380471bc500fe0b18ddc807b00d412f8d2a8077000c6ee40398f323752017c33510e100ae0178c6d20ba00aa017c047193d00ae64883c918da328c64883cb04be3182014c02b044a13c4279802f009e14dc298810b04461adc467895b1e9200a2017c009005614c429b804f09a500ae0048779001e013c13f40278d9217441fb401582ca01a400382590486341a006c00f1af900167c1803880030304001800d00ca088401384bd0146089426780170002019c08e84951da23f3c10d87c9000a2a2424d8301009a19c44528071002a00ec0158c6d005e32c201dcca301de00be0bf88cd10e2073409b81148057123412f80c1000600341108027097a028c11284cf002e0004033811d1da23f3c10d87c9000a0c040268c61027e28da00acc9f1a8638646ab801519e900164528301009a011c6a18e011c32355c67a83e5091a101c0368137026a04542ed40018006003401380a3044a012c00080470f8a39c4002400180060034735804b004e028c060802b18da350c6a380f70d7a196c11680008057000c015402780060034032821b044208940608027009604ac0178ca11a8a385c1b08a37030600f2017c12b00960cdc00b8949123a18840178c6d1a861f3411f402f80960cdc39d81fb008a084a015d05d0095009e0078003060201341e4842a802b00bc24686a5018628fc51b821102fa37ac4a6400d8012000c607800f1852093461a4005800603046a1808f1c01000e0018491097a003c0028071044a0294713847b0442086c00a871b007600340d981ab037608e4748875f07263e9c43e803e802b089400187c5002a035c027800f0146218c362825b0a9500560018221044a12f40028071002e22244b18949039e1e32001c0d901a60884007804f000a035c060821b0006005401582fd05c20eec0134015801e013c06b805280070884007804f01ae01c403980030029009e01386b7136601740de40538006087a028c3f91dfa162420d88de807f00fc00b4005800a088403881ec809312fc010400580a2003c002804880a3014410d8221072e0e7403882251116252c00b807b0d5e1ab436d871712d6247c83482af12da0fa43b34051873a256c02783ef001e08840388ea90091013e0078004803b01ac00e404d8796012e6e2800f1b42093469940298052213a021c04903620d6429b8043092211ec12540438362044402483590a6e0e9c1bc836d0012010c0238c831b5636f46af8d1d185607bc7f240498436) (q (ReplayFast.packedGroup 4 0xf24002400787c60052002c02307e213e431485e30b8a013c1f1800d0016001c002800f0086002401a801f00ce193c017400b800a001c44583bb1d8a01cc035800a801b003427c801107c60014009401587e2008c30082ab00861baa009cc0500290036009800f00063a0c0068f83007d004e000800f00063a0c27a84e9000618a40c880150019004601480528017002401e4007801e00a400d40058076000e01280018026002c01d800309ee13ac10c8009000e0034014800f00a200641fb801d002200140af8027000201c2008c02b001a002c01d80030012003c003805100320fdc00e80110052133c27b84eb0dbe1294010801700da0a1c0588403031a0672015c00d001600ec0018009001e001c028801907ee0074008802909ee13ac10c81a9036a39642fb807702be0c8c36f80750042005c03680f1033a0a1c0c6401d83660d3402d401983c23a5c0aa834d00b9004e007800b000e00ec10c8029099e0f3400184f70796083400c86970bee050c275800d00ca0f9c03b8c050dbe005c009854d0ab201a4024801d0f01006600184f7079613ac1fb802b0d020062015c00d001e0c840af8a230dbe00661438012802300ec001800d0052003c08d83d71f020fdc2fb8011032609e419180768027003c018804320ba103c6818c651a2a) (ReplayFast.packedGroup 0 0xc00084f9000a003c7418561000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22375 : (runProg 6 (evenMask 217) (s22375,get4 s22375 0) p22375).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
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
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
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
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h20 h26 h40 h84 h86 h88 h94 h100 h106 h108 h110 h118
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u85 := (R u118 (R u88 (R u86 Z1106 86) 88) 118)
  have u82 := (R u118 (R u88 (R u86 Z1115 86) 88) 118)
  have u70 := (R u118 (R u88 (R u86 Z1118 86) 88) 118)
  have u24 := (R u88 Z1182 88)
  have u90 := (R u26 Z1288 26)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s22375 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4476 u100 100),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z964 u84 84),Z5813,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2304,Z6745,Z2304,Z2304⟩,⟨(R u127 Z3255 127),(R (R Z7778 u40 40) u110 110),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),(R (R Z4922 u20 20) u84 84),(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨Z1393,(R Z6099 u70 70),Z1393,Z1393⟩,⟨(R u113 Z2539 113),(R (R Z6975 u40 40) u70 70),(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3463⟩,⟨⟨(R u26 Z471 26),Z5157,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1712,(R Z6250 u94 94),Z1712,Z1712⟩,⟨(R u63 Z2815 63),(R (R Z7177 u82 82) u94 94),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3761⟩,⟨⟨Z690,(R (R Z5290 u20 20) u84 84),Z690,Z690⟩,⟨Z2010,Z6548,Z2010,Z2010⟩,⟨(R u127 Z3063 127),(R (R Z7581 u40 40) u94 94),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4088⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4616,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 (R u86 Z1222 86) 88),Z5918,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2358,Z6817,Z2358,Z2358⟩,(R u63 Z3273 63)⟩,⟨⟨(R Z272 u22 22),Z5003,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R (R Z1441 u84 84) u90 90),Z6136,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u49 Z2597 49),(R (R Z7019 u40 40) u70 70),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3589⟩,⟨⟨(R u79 Z543 79),(R (R Z5214 u20 20) u84 84),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1808,(R (R Z6323 u40 40) u85 85),Z1808,Z1808⟩,⟨(R (R (R Z2883 u24 24) u40 40) u54 54),(R Z7237 u82 82),(R (R (R Z2883 u24 24) u40 40) u54 54),(R (R (R Z2883 u24 24) u40 40) u54 54)⟩,Z3830⟩,⟨⟨(R u15 Z735 15),(R (R Z5312 u20 20) u84 84),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2076,Z6591,Z2076,Z2076⟩,⟨Z3108,(R Z7645 u40 40),Z3108,Z3108⟩,Z4158⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z4745,(R (R Z87 u70 70) u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨(R u26 Z1293 26),Z5996,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6841 u40 40),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3323⟩,⟨⟨Z353,Z5046,Z353,Z353⟩,⟨(R u26 Z1506 26),(R (R Z6175 u82 82) u85 85),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨Z2668,(R Z7096 u94 94),Z2668,Z2668⟩,Z3644⟩,⟨⟨(R Z591 u44 44),(R (R Z5249 u20 20) u84 84),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1885,(R Z6451 u94 94),Z1885,Z1885⟩,⟨(R u49 Z2927 49),(R Z7271 u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3878⟩,⟨⟨(R u79 Z757 79),(R Z5716 u100 100),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u108 (R u106 Z2164 106) 108),(R (R Z6639 u40 40) u110 110),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u127 Z3152 127),(R Z7688 u94 94),(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R (R Z4222 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4827,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1341,(R Z6040 u70 70),Z1341,Z1341⟩,⟨(R u49 Z2518 49),(R (R Z6894 u40 40) u70 70),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3395⟩,⟨⟨(R u1 Z414 1),Z5091,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1627 u24 24),(R (R Z6206 u40 40) u82 82),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2738 113),(R (R Z7121 u40 40) u94 94),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3699⟩,⟨⟨(R u79 Z645 79),(R (R (R Z5272 u20 20) u84 84) u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1942,(R Z6500 u94 94),Z1942,Z1942⟩,⟨(R u106 Z3003 106),(R Z7431 u85 85),(R u106 Z3003 106),(R u106 Z3003 106)⟩,Z4018⟩,⟨⟨(R u79 Z790 79),(R Z5774 u100 100),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z2241,(R Z6713 u70 70),Z2241,Z2241⟩,⟨(R u118 Z3214 118),(R Z7720 u94 94),(R u118 Z3214 118),(R u118 Z3214 118)⟩,Z4340⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4538,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z969,Z5828,Z969,Z969⟩,⟨Z2338,(R (R Z6753 u82 82) u94 94),Z2338,Z2338⟩,⟨(R u127 Z3259 127),(R Z7793 u110 110),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u1 Z201 1),(R (R (R Z4927 u20 20) u84 84) u100 100),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u26 Z1398 26),Z6106,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u49 Z2545 49),(R (R (R Z6985 u40 40) u70 70) u94 94),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3488⟩,⟨⟨(R u106 Z492 106),Z5164,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R Z1736 u42 42),Z6264,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u127 Z2837 127),(R (R Z7216 u82 82) u94 94),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3765⟩,⟨⟨Z695,(R (R Z5300 u20 20) u84 84),Z695,Z695⟩,⟨Z2027,Z6559,Z2027,Z2027⟩,⟨Z3082,Z7596,Z3082,Z3082⟩,Z4104⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4674,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z5960,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2368,(R Z6822 u40 40),Z2368,Z2368⟩,(R u127 Z3293 127)⟩,⟨⟨(R u15 Z309 15),(R Z5012 u100 100),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1445 u84 84),(R Z6143 u40 40),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u113 Z2621 113),(R Z7041 u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3615⟩,⟨⟨(R u79 Z555 79),(R (R Z5219 u20 20) u84 84),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1813 u100 100),(R Z6348 u85 85),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u118 Z2888 118),(R (R (R Z7244 u82 82) u94 94) u110 110),(R u118 Z2888 118),(R u118 Z2888 118)⟩,Z3847⟩,⟨⟨(R u79 Z742 79),(R Z5598 u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z2081 u100 100),Z6600,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z3112,(R Z7653 u40 40),Z3112,Z3112⟩,Z4184⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4769 u20 20) u84 84),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u26 Z1297 26),Z6008,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R Z2477 u44 44),Z6855,(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3328⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z5058 u20 20) u84 84),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u26 Z1513 26),(R Z6187 u82 82),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R Z2695 u84 84),Z7106,(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3661⟩,⟨⟨Z605,(R (R (R Z5258 u20 20) u84 84) u100 100),Z605,Z605⟩,⟨Z1897,Z6458,Z1897,Z1897⟩,⟨(R u113 Z2947 113),(R (R Z7289 u82 82) u110 110),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3885⟩,⟨⟨(R u15 Z762 15),Z5729,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u108 (R u106 Z2176 106) 108),(R Z6650 u40 40),(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R u127 Z3163 127),(R (R Z7693 u94 94) u110 110),(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R (R Z4234 u20 20) u84 84)⟩⟩,⟨⟨⟨Z150,(R Z4864 u100 100),Z150,Z150⟩,⟨Z1364,(R (R Z6059 u70 70) u94 94),Z1364,Z1364⟩,⟨(R u113 Z2526 113),(R (R Z6907 u70 70) u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3417⟩,⟨⟨(R u1 Z424 1),Z5135,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1631 u24 24),(R (R Z6219 u82 82) u110 110),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u118 (R u86 Z2788 86) 118),Z7128,(R u118 (R u86 Z2788 86) 118),(R u118 (R u86 Z2788 86) 118)⟩,Z3719⟩,⟨⟨(R u79 Z656 79),(R (R (R Z5276 u20 20) u84 84) u100 100),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u118 Z1962 118),(R (R Z6508 u40 40) u94 94),(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨Z3018,(R Z7445 u85 85),Z3018,Z3018⟩,Z4038⟩,⟨⟨(R u79 Z794 79),(R Z5782 u100 100),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u108 Z2274 108),(R Z6722 u70 70),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u63 Z3237 63),Z7733,(R u63 Z3237 63),(R u63 Z3237 63)⟩,Z4364⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4560 u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1153 u24 24),Z5859,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2344 u110 110),(R Z6761 u82 82),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u63 Z3265 63),(R Z7812 u110 110),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4932 u20 20) u84 84),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u26 Z1406 26),Z6120,(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u118 (R u113 Z2568 113) 118),(R (R Z6994 u40 40) u70 70),(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,Z3496⟩,⟨⟨(R Z506 u90 90),Z5179,(R Z506 u90 90),(R Z506 u90 90)⟩,⟨Z1765,Z6290,Z1765,Z1765⟩,⟨(R u127 Z2849 127),(R Z7224 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3794⟩,⟨⟨(R (R (R Z721 u70 70) u94 94) u110 110),(R (R Z5304 u20 20) u84 84),(R (R (R Z721 u70 70) u94 94) u110 110),(R (R (R Z721 u70 70) u94 94) u110 110)⟩,⟨Z2059,Z6568,Z2059,Z2059⟩,⟨(R Z3095 u44 44),(R Z7633 u94 94),(R Z3095 u44 44),(R Z3095 u44 44)⟩,(R (R Z4122 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4688,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1283 u90 90),Z5968,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2401,(R Z6829 u94 94),Z2401,Z2401⟩,(R u127 Z3297 127)⟩,⟨⟨(R u79 Z328 79),Z5025,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1492,(R Z6156 u110 110),Z1492,Z1492⟩,⟨(R u113 Z2632 113),(R (R Z7046 u40 40) u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3619⟩,⟨⟨Z565,(R (R (R Z5237 u20 20) u84 84) u100 100),Z565,Z565⟩,⟨Z1821,Z6412,Z1821,Z1821⟩,⟨(R u118 (R u88 Z2898 88) 118),(R Z7249 u82 82),(R u118 (R u88 Z2898 88) 118),(R u118 (R u88 Z2898 88) 118)⟩,Z3860⟩,⟨⟨(R u79 Z746 79),(R Z5615 u100 100),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z2104 u42 42),(R Z6615 u110 110),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u108 Z3117 108),(R Z7660 u40 40),(R u108 Z3117 108),(R u108 Z3117 108)⟩,(R (R Z4202 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4775 u20 20) u84 84),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u26 Z1301 26),Z6020,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R u108 Z2498 108),(R Z6868 u40 40),(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3355⟩,⟨⟨(R u88 Z385 88),(R (R Z5064 u20 20) u84 84),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z6192 u82 82) u94 94),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R Z2699 u84 84) u100 100),Z7110,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,Z3668⟩,⟨⟨(R u108 Z610 108),(R (R Z5263 u20 20) u84 84),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1918,(R Z6480 u110 110),Z1918,Z1918⟩,⟨(R u113 Z2956 113),(R Z7336 u40 40),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3980⟩,⟨⟨(R u15 Z766 15),Z5749,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2189,Z6671,Z2189,Z2189⟩,⟨Z3183,(R Z7702 u94 94),Z3183,Z3183⟩,(R (R Z4242 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4904 u20 20) u84 84),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1371,(R Z6068 u70 70),Z1371,Z1371⟩,⟨(R u113 Z2530 113),(R (R Z6916 u70 70) u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3436⟩,⟨⟨(R u65 Z440 65),(R Z5148 u100 100),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6224 u82 82),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u118 (R u86 Z2794 86) 118),Z7142,(R u118 (R u86 Z2794 86) 118),(R u118 (R u86 Z2794 86) 118)⟩,Z3742⟩,⟨⟨(R u79 Z660 79),(R (R Z5281 u20 20) u84 84),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1990,(R Z6524 u94 94),Z1990,Z1990⟩,⟨(R u127 Z3045 127),(R (R Z7461 u40 40) u85 85),(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R (R Z4054 u20 20) u84 84)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5791,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u108 (R u106 Z2281 106) 108),(R Z6731 u82 82),(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨(R u63 Z3247 63),Z7745,(R u63 Z3247 63),(R u63 Z3247 63)⟩,Z4440⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4580 u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 (R u86 Z1210 86) 88),Z5874,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2351,(R Z6783 u85 85),Z2351,Z2351⟩,⟨(R u63 Z3269 63),(R (R Z7829 u40 40) u110 110),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z268 u22 22),(R (R Z4936 u20 20) u84 84),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1426,Z6131,Z1426,Z1426⟩,⟨(R u118 (R u113 Z2573 113) 118),(R (R Z7009 u40 40) u70 70),(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,Z3542⟩,⟨⟨(R u15 Z524 15),(R (R Z5209 u20 20) u84 84),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1787,(R (R Z6307 u85 85) u94 94),Z1787,Z1787⟩,⟨Z2859,(R Z7229 u82 82),Z2859,Z2859⟩,Z3823⟩,⟨⟨(R u15 Z728 15),(R (R Z5308 u20 20) u84 84),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2066,Z6580,Z2066,Z2066⟩,⟨(R u108 Z3100 108),(R Z7640 u94 94),(R u108 Z3100 108),(R u108 Z3100 108)⟩,Z4146⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4733,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u26 Z1289 26),(R Z5986 u94 94),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6835 u94 94) u110 110),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3317⟩,⟨⟨(R u79 Z341 79),Z5042,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R Z1497 u85 85) u94 94),Z6168,(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,⟨(R u113 Z2636 113),(R Z7070 u85 85),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3637⟩,⟨⟨(R Z587 u44 44),(R (R Z5244 u20 20) u84 84),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R (R Z1843 u40 40) u44 44),Z6438,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u88 Z2903 88),(R Z7256 u82 82),(R u88 Z2903 88),(R u88 Z2903 88)⟩,Z3866⟩,⟨⟨(R u79 Z750 79),(R Z5671 u100 100),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u106 Z2110 106),Z6628,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u63 Z3128 63),(R Z7670 u40 40),(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R (R Z4212 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4780 u20 20) u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u26 Z1305 26),(R Z6032 u70 70),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R u49 Z2514 49),(R (R Z6884 u70 70) u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3378⟩,⟨⟨(R u88 Z399 88),(R (R Z5069 u20 20) u84 84),(R u88 Z399 88),(R u88 Z399 88)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6199 u82 82),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2724 u54 54),Z7117,(R Z2724 u54 54),(R Z2724 u54 54)⟩,Z3684⟩,⟨⟨(R u15 Z621 15),(R (R Z5267 u20 20) u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1924,(R Z6494 u94 94),Z1924,Z1924⟩,⟨(R Z2986 u42 42),(R Z7415 u85 85),(R Z2986 u42 42),(R Z2986 u42 42)⟩,Z4000⟩,⟨⟨(R u79 Z786 79),(R Z5757 u100 100),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z2214 u44 44),(R Z6699 u110 110),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3200,(R (R Z7712 u40 40) u94 94),Z3200,Z3200⟩,(R (R Z4250 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4915,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1388,(R Z6079 u70 70),Z1388,Z1388⟩,⟨(R u113 Z2534 113),(R (R Z6971 u70 70) u94 94),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3452⟩,⟨⟨(R u65 Z450 65),(R Z5153 u100 100),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6236 u85 85),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u118 (R u86 Z2799 86) 118),(R Z7157 u40 40),(R u118 (R u86 Z2799 86) 118),(R u118 (R u86 Z2799 86) 118)⟩,Z3756⟩,⟨⟨Z684,(R (R Z5286 u20 20) u84 84),Z684,Z684⟩,⟨Z2004,Z6540,Z2004,Z2004⟩,⟨(R u127 Z3056 127),(R Z7567 u94 94),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z4076⟩,⟨⟨Z917,Z5807,Z917,Z917⟩,⟨Z2295,Z6738,Z2295,Z2295⟩,⟨(R u127 Z3251 127),(R Z7763 u110 110),(R u127 Z3251 127),(R u127 Z3251 127)⟩,Z4460⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4498,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z965 u84 84),Z5815,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2312,Z6747,Z2312,Z2312⟩,⟨(R u127 Z3256 127),(R Z7779 u40 40),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),(R (R Z4924 u20 20) u84 84),(R (R Z193 u84 84) u100 100),(R (R Z193 u84 84) u100 100)⟩,⟨Z1394,(R Z6100 u70 70),Z1394,Z1394⟩,⟨(R u113 Z2540 113),(R (R Z6978 u70 70) u110 110),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3464⟩,⟨⟨(R u26 Z473 26),Z5159,(R u26 Z473 26),(R u26 Z473 26)⟩,⟨(R Z1733 u42 42),(R Z6252 u94 94),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u63 Z2820 63),(R (R Z7190 u82 82) u85 85),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3762⟩,⟨⟨Z691,(R (R Z5291 u20 20) u84 84),Z691,Z691⟩,⟨Z2015,(R Z6555 u110 110),Z2015,Z2015⟩,⟨Z3068,(R (R Z7584 u94 94) u110 110),Z3068,Z3068⟩,Z4092⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4628,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 (R u86 Z1223 86) 88),Z5922,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2362,(R Z6818 u94 94),Z2362,Z2362⟩,(R u63 Z3274 63)⟩,⟨⟨(R Z273 u22 22),Z5006,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R (R Z1442 u84 84) u90 90),Z6139,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u49 Z2598 49),(R (R Z7021 u40 40) u70 70),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3591⟩,⟨⟨(R u79 Z544 79),(R (R Z5216 u20 20) u84 84),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1809,(R Z6328 u85 85),Z1809,Z1809⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z7238 u82 82) u94 94),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3831⟩,⟨⟨(R u15 Z737 15),Z5443,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z2077 u100 100),Z6592,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u108 Z3109 108),(R Z7648 u110 110),(R u108 Z3109 108),(R u108 Z3109 108)⟩,Z4169⟩⟩,⟨⟨⟨Z88,(R (R Z4751 u20 20) u84 84),Z88,Z88⟩,⟨(R u26 Z1294 26),Z6000,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2454,Z6847,Z2454,Z2454⟩,Z3324⟩,⟨⟨Z354,Z5047,Z354,Z354⟩,⟨(R u26 Z1507 26),(R Z6182 u82 82),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R Z2670 u20 20),Z7097,(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3651⟩,⟨⟨(R u108 Z595 108),(R (R Z5254 u20 20) u84 84),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1893,(R Z6452 u94 94),Z1893,Z1893⟩,⟨(R u49 Z2932 49),(R (R (R Z7274 u40 40) u82 82) u110 110),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3880⟩,⟨⟨(R u15 Z759 15),Z5720,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u108 (R u106 Z2165 106) 108),(R (R Z6640 u40 40) u110 110),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u127 Z3153 127),(R Z7689 u94 94),(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R (R Z4224 u20 20) u84 84)⟩⟩,⟨⟨⟨Z139,Z4836,Z139,Z139⟩,⟨Z1343,(R Z6054 u70 70),Z1343,Z1343⟩,⟨(R u49 Z2520 49),(R Z6900 u70 70),(R u49 Z2520 49),(R u49 Z2520 49)⟩,Z3397⟩,⟨⟨(R u1 Z415 1),(R Z5092 u100 100),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1628 u24 24),(R (R Z6207 u40 40) u82 82),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2743 113),(R (R Z7124 u94 94) u110 110),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3701⟩,⟨⟨(R u79 Z646 79),(R (R (R Z5273 u20 20) u84 84) u100 100),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1951,(R Z6503 u94 94),Z1951,Z1951⟩,⟨(R u106 Z3005 106),(R (R Z7436 u85 85) u94 94),(R u106 Z3005 106),(R u106 Z3005 106)⟩,Z4020⟩,⟨⟨(R u79 Z791 79),(R Z5775 u100 100),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u108 (R u106 Z2269 106) 108),(R Z6719 u70 70),(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨(R (R Z3226 u94 94) u110 110),(R (R Z7727 u94 94) u110 110),(R (R Z3226 u94 94) u110 110),(R (R Z3226 u94 94) u110 110)⟩,Z4348⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4548,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1038,Z5830,Z1038,Z1038⟩,⟨Z2341,(R Z6754 u82 82),Z2341,Z2341⟩,⟨(R u127 Z3261 127),Z7795,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4928 u20 20) u84 84),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1400,Z6108,Z1400,Z1400⟩,⟨(R u49 Z2549 49),(R (R Z6989 u70 70) u94 94),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3489⟩,⟨⟨(R u106 Z498 106),Z5166,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R Z1737 u42 42),(R Z6268 u40 40),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u127 Z2840 127),(R Z7217 u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3773⟩,⟨⟨(R (R Z718 u70 70) u94 94),(R (R Z5301 u20 20) u84 84),(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨Z2028,Z6560,Z2028,Z2028⟩,⟨Z3086,(R Z7617 u40 40),Z3086,Z3086⟩,Z4108⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4676,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u26 Z1236 26),(R Z5962 u82 82),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R Z2369 u42 42),(R Z6825 u110 110),(R Z2369 u42 42),(R Z2369 u42 42)⟩,(R u127 Z3294 127)⟩,⟨⟨(R u15 Z315 15),(R Z5015 u100 100),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z6144 u40 40),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u113 Z2622 113),(R (R Z7042 u82 82) u94 94),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3616⟩,⟨⟨(R u79 Z556 79),(R (R Z5220 u20 20) u84 84),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1814 u100 100),Z6402,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u118 (R u88 Z2889 88) 118),(R (R Z7245 u82 82) u94 94),(R u118 (R u88 Z2889 88) 118),(R u118 (R u88 Z2889 88) 118)⟩,Z3848⟩,⟨⟨(R u79 Z743 79),Z5599,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z2082 u100 100),(R Z6604 u40 40),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u108 Z3113 108),(R Z7656 u110 110),(R u108 Z3113 108),(R u108 Z3113 108)⟩,Z4186⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4771 u20 20) u84 84),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u26 Z1298 26),(R Z6015 u110 110),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R Z2478 u40 40),Z6860,(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3335⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z5060 u20 20) u84 84),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1516,(R Z6188 u82 82),Z1516,Z1516⟩,⟨(R (R Z2696 u84 84) u100 100),(R Z7107 u94 94),(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,Z3663⟩,⟨⟨(R u108 Z606 108),(R (R Z5259 u20 20) u84 84),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1899,Z6460,Z1899,Z1899⟩,⟨(R u113 Z2952 113),(R Z7291 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3886⟩,⟨⟨(R u15 Z763 15),Z5740,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u108 (R u106 Z2177 106) 108),(R Z6651 u40 40),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R u127 Z3164 127),(R Z7694 u94 94),(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R (R Z4236 u20 20) u84 84)⟩⟩,⟨⟨⟨Z159,Z4870,Z159,Z159⟩,⟨Z1366,(R (R Z6060 u70 70) u94 94),Z1366,Z1366⟩,⟨(R u113 Z2527 113),(R (R Z6909 u70 70) u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3420⟩,⟨⟨(R u1 Z426 1),Z5137,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u88 Z1649 88),(R (R Z6220 u82 82) u110 110),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u118 (R u86 Z2789 86) 118),(R Z7130 u40 40),(R u118 (R u86 Z2789 86) 118),(R u118 (R u86 Z2789 86) 118)⟩,Z3722⟩,⟨⟨(R u79 Z657 79),(R (R Z5277 u20 20) u84 84),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1972 u70 70) u110 110),(R (R Z6519 u94 94) u110 110),(R (R Z1972 u70 70) u110 110),(R (R Z1972 u70 70) u110 110)⟩,⟨(R u63 Z3024 63),(R Z7450 u85 85),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z4040⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5784 u100 100),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u108 Z2275 108),(R (R Z6724 u40 40) u70 70),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u63 Z3238 63),(R Z7734 u40 40),(R u63 Z3238 63),(R u63 Z3238 63)⟩,Z4428⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4568 u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1154 u24 24),Z5863,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2345 u110 110),(R Z6763 u82 82),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u63 Z3266 63),Z7816,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4933 u20 20) u84 84),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u26 Z1407 26),Z6124,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u113 Z2569 113),(R Z6998 u70 70),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3498⟩,⟨⟨Z512,Z5183,Z512,Z512⟩,⟨Z1770,Z6291,Z1770,Z1770⟩,⟨(R u127 Z2850 127),(R Z7226 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3799⟩,⟨⟨(R (R (R Z722 u70 70) u94 94) u110 110),(R (R Z5305 u20 20) u84 84),(R (R (R Z722 u70 70) u94 94) u110 110),(R (R (R Z722 u70 70) u94 94) u110 110)⟩,⟨Z2060,Z6572,Z2060,Z2060⟩,⟨(R Z3096 u44 44),(R Z7634 u94 94),(R Z3096 u44 44),(R Z3096 u44 44)⟩,(R (R Z4124 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4704,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1285 u90 90),Z5980,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6830 u94 94),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u127 Z3298 127)⟩,⟨⟨(R u79 Z331 79),Z5028,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R Z1494 u85 85) u94 94),Z6159,(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨(R u113 Z2633 113),(R (R Z7049 u82 82) u110 110),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3620⟩,⟨⟨Z567,(R (R Z5238 u20 20) u84 84),Z567,Z567⟩,⟨Z1822,Z6414,Z1822,Z1822⟩,⟨(R u118 Z2899 118),(R (R Z7250 u40 40) u82 82),(R u118 Z2899 118),(R u118 Z2899 118)⟩,Z3861⟩,⟨⟨(R u79 Z747 79),(R Z5653 u100 100),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z2105 u42 42),(R Z6616 u110 110),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3119,(R Z7663 u110 110),Z3119,Z3119⟩,(R (R Z4204 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4776 u20 20) u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u26 Z1302 26),Z6027,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R Z2504 u110 110),Z6871,(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3357⟩,⟨⟨(R u88 Z389 88),(R (R Z5065 u20 20) u84 84),(R u88 Z389 88),(R u88 Z389 88)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6194 u82 82),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2712 49),(R Z7111 u40 40),(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3670⟩,⟨⟨(R u108 Z611 108),(R (R Z5264 u20 20) u84 84),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1920,Z6482,Z1920,Z1920⟩,⟨(R u113 Z2958 113),(R Z7343 u94 94),(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R (R Z3982 u20 20) u84 84)⟩,⟨⟨(R u15 Z767 15),Z5751,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2204,Z6672,Z2204,Z2204⟩,⟨Z3189,(R (R Z7705 u40 40) u94 94),Z3189,Z3189⟩,(R (R Z4244 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z167 u20 20),Z4910,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1375,(R (R Z6074 u40 40) u70 70),Z1375,Z1375⟩,⟨(R u113 Z2531 113),(R (R Z6921 u70 70) u94 94),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3437⟩,⟨⟨(R u65 Z446 65),(R Z5149 u100 100),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6230 u82 82),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u118 (R u86 Z2795 86) 118),Z7151,(R u118 (R u86 Z2795 86) 118),(R u118 (R u86 Z2795 86) 118)⟩,Z3745⟩,⟨⟨Z669,(R (R Z5282 u20 20) u84 84),Z669,Z669⟩,⟨(R Z2001 u40 40),(R Z6532 u94 94),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z3049 127),(R (R Z7464 u85 85) u110 110),(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R (R Z4056 u20 20) u84 84)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5802,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u108 (R u106 Z2284 106) 108),Z6735,(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨(R u127 Z3248 127),(R (R Z7750 u40 40) u110 110),(R u127 Z3248 127),(R u127 Z3248 127)⟩,Z4448⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4584 u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 (R u86 Z1211 86) 88),Z5882,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2352,(R Z6784 u85 85),Z2352,Z2352⟩,⟨(R u63 Z3270 63),(R Z7831 u40 40),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z269,Z4980,Z269,Z269⟩,⟨Z1427,Z6132,Z1427,Z1427⟩,⟨Z2594,(R Z7013 u70 70),Z2594,Z2594⟩,Z3572⟩,⟨⟨(R u15 Z525 15),(R (R Z5211 u20 20) u84 84),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1788,(R (R Z6308 u85 85) u94 94),Z1788,Z1788⟩,⟨(R (R Z2880 u40 40) u54 54),(R (R Z7231 u40 40) u82 82),(R (R Z2880 u40 40) u54 54),(R (R Z2880 u40 40) u54 54)⟩,Z3826⟩,⟨⟨(R u15 Z730 15),(R (R Z5309 u20 20) u84 84),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z2070,(R Z6587 u110 110),Z2070,Z2070⟩,⟨Z3101,(R Z7642 u94 94),Z3101,Z3101⟩,(R Z4149 u100 100)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4734 u20 20) u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u26 Z1290 26),(R Z5988 u94 94),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6836 u94 94),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3318⟩,⟨⟨(R u79 Z344 79),Z5043,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u26 Z1501 26),(R Z6170 u82 82),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨Z2645,(R (R Z7071 u85 85) u94 94),Z2645,Z2645⟩,Z3639⟩,⟨⟨(R Z588 u44 44),(R (R Z5245 u20 20) u84 84),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R (R Z1844 u40 40) u44 44),Z6440,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u88 Z2904 88),(R (R Z7258 u40 40) u82 82),(R u88 Z2904 88),(R u88 Z2904 88)⟩,Z3868⟩,⟨⟨(R u79 Z751 79),(R Z5708 u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u106 Z2112 106),(R Z6631 u40 40),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u63 Z3138 63),(R Z7672 u40 40),(R u63 Z3138 63),(R u63 Z3138 63)⟩,(R (R (R Z4214 u20 20) u84 84) u100 100)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4781 u20 20) u84 84),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u26 Z1306 26),(R (R Z6034 u70 70) u82 82),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨(R u49 Z2515 49),(R Z6889 u70 70),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3380⟩,⟨⟨(R Z401 u70 70),(R (R Z5070 u20 20) u84 84),(R Z401 u70 70),(R Z401 u70 70)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6200 u82 82),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u118 (R u113 Z2727 113) 118),(R Z7118 u94 94),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,Z3686⟩,⟨⟨(R u15 Z622 15),(R (R (R Z5268 u20 20) u84 84) u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1929,(R Z6495 u94 94),Z1929,Z1929⟩,⟨Z2992,(R Z7424 u85 85),Z2992,Z2992⟩,Z4002⟩,⟨⟨(R u79 Z787 79),(R Z5758 u100 100),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u108 Z2217 108),(R Z6700 u110 110),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R Z3201 u54 54),(R (R (R Z7714 u40 40) u94 94) u110 110),(R Z3201 u54 54),(R Z3201 u54 54)⟩,(R (R Z4252 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4916,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1389,(R (R Z6087 u70 70) u110 110),Z1389,Z1389⟩,⟨(R u113 Z2535 113),(R Z6972 u70 70),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3454⟩,⟨⟨(R u65 Z452 65),(R Z5154 u100 100),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6242,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u118 Z2800 118),(R Z7169 u110 110),(R u118 Z2800 118),(R u118 Z2800 118)⟩,Z3758⟩,⟨⟨Z686,(R (R Z5287 u20 20) u84 84),Z686,Z686⟩,⟨Z2006,(R Z6543 u40 40),Z2006,Z2006⟩,⟨(R u127 Z3057 127),(R Z7571 u40 40),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4080⟩,⟨⟨(R Z940 u20 20),Z5808,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2300,Z6739,Z2300,Z2300⟩,⟨(R u127 Z3252 127),(R Z7765 u110 110),(R u127 Z3252 127),(R u127 Z3252 127)⟩,Z4464⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4508,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z966 u84 84),Z5824,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2315,(R Z6751 u82 82),Z2315,Z2315⟩,⟨(R u127 Z3257 127),(R Z7781 u40 40),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z194,(R (R Z4925 u20 20) u84 84),Z194,Z194⟩,⟨(R u26 Z1395 26),(R Z6102 u82 82),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u49 Z2543 49),(R Z6979 u70 70),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3465⟩,⟨⟨(R Z481 u42 42),Z5160,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R Z1734 u42 42),Z6256,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u63 Z2826 63),(R (R Z7194 u82 82) u85 85),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3763⟩,⟨⟨Z692,(R (R Z5298 u20 20) u84 84),Z692,Z692⟩,⟨Z2024,(R Z6556 u110 110),Z2024,Z2024⟩,⟨Z3071,(R Z7585 u94 94),Z3071,Z3071⟩,Z4098⟩⟩,⟨⟨⟨Z35,Z4636,Z35,Z35⟩,⟨(R u88 (R u86 Z1224 86) 88),Z5930,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2363,Z6819,Z2363,Z2363⟩,(R u127 Z3291 127)⟩,⟨⟨Z300,Z5008,Z300,Z300⟩,⟨(R Z1443 u90 90),Z6140,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u49 Z2609 49),(R (R Z7031 u70 70) u110 110),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3613⟩,⟨⟨(R u79 Z550 79),(R (R Z5217 u20 20) u84 84),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1810,(R Z6340 u85 85),Z1810,Z1810⟩,⟨(R (R (R Z2885 u24 24) u40 40) u54 54),(R (R Z7240 u82 82) u94 94),(R (R (R Z2885 u24 24) u40 40) u54 54),(R (R (R Z2885 u24 24) u40 40) u54 54)⟩,Z3832⟩,⟨⟨(R u15 Z739 15),Z5461,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z2078 u100 100),Z6598,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3110,Z7649,Z3110,Z3110⟩,Z4174⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4757,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u26 Z1295 26),(R Z6002 u40 40),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2470,Z6848,Z2470,Z2470⟩,Z3326⟩,⟨⟨Z364,Z5050,Z364,Z364⟩,⟨Z1510,(R Z6184 u82 82),Z1510,Z1510⟩,⟨(R Z2671 u20 20),(R Z7100 u40 40),(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3652⟩,⟨⟨(R u108 Z600 108),(R (R Z5255 u20 20) u84 84),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1894,Z6455,Z1894,Z1894⟩,⟨(R u113 Z2940 113),(R (R Z7275 u40 40) u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3881⟩,⟨⟨(R u15 Z760 15),Z5724,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z6642 u40 40),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u127 Z3154 127),(R (R Z7690 u40 40) u94 94),(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R (R Z4230 u20 20) u84 84)⟩⟩,⟨⟨⟨Z141,Z4850,Z141,Z141⟩,⟨Z1355,(R Z6055 u70 70),Z1355,Z1355⟩,⟨(R u49 Z2524 49),(R (R Z6905 u70 70) u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3399⟩,⟨⟨(R u1 Z421 1),Z5094,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1629,(R (R Z6208 u40 40) u82 82),Z1629,Z1629⟩,⟨(R u118 Z2781 118),(R Z7125 u94 94),(R u118 Z2781 118),(R u118 Z2781 118)⟩,Z3703⟩,⟨⟨(R u79 Z647 79),(R (R (R Z5274 u20 20) u84 84) u100 100),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u118 Z1953 118),(R (R Z6506 u40 40) u94 94),(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u106 Z3008 106),(R (R (R Z7437 u40 40) u85 85) u94 94),(R u106 Z3008 106),(R u106 Z3008 106)⟩,Z4028⟩,⟨⟨(R u79 Z792 79),(R Z5779 u100 100),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u108 (R u106 Z2271 106) 108),(R (R Z6720 u70 70) u94 94),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R u63 Z3233 63),(R (R Z7729 u94 94) u110 110),(R u63 Z3233 63),(R u63 Z3233 63)⟩,Z4356⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4550,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1129,Z5853,Z1129,Z1129⟩,⟨(R Z2342 u110 110),(R Z6755 u82 82),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u127 Z3262 127),(R (R Z7799 u40 40) u110 110),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z4929 u20 20) u84 84),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1401,(R Z6112 u85 85),Z1401,Z1401⟩,⟨(R u49 Z2550 49),(R (R Z6991 u70 70) u94 94),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3493⟩,⟨⟨(R u106 Z500 106),Z5167,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R u106 Z1756 106),Z6272,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u127 Z2841 127),(R (R Z7220 u40 40) u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3774⟩,⟨⟨(R (R Z719 u70 70) u110 110),(R (R Z5302 u20 20) u84 84),(R (R Z719 u70 70) u110 110),(R (R Z719 u70 70) u110 110)⟩,⟨Z2029,Z6566,Z2029,Z2029⟩,⟨(R Z3092 u44 44),(R Z7629 u110 110),(R Z3092 u44 44),(R Z3092 u44 44)⟩,Z4112⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4680,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1274,(R Z5963 u82 82),Z1274,Z1274⟩,⟨(R Z2370 u42 42),Z6826,(R Z2370 u42 42),(R Z2370 u42 42)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u15 Z318 15),Z5023,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1470,Z6148,Z1470,Z1470⟩,⟨(R u113 Z2623 113),(R Z7043 u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3617⟩,⟨⟨(R u79 Z557 79),(R (R Z5221 u20 20) u84 84),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1815 u100 100),(R Z6408 u94 94),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u88 Z2892 88),(R (R Z7247 u82 82) u94 94),(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3854⟩,⟨⟨(R u79 Z744 79),Z5606,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2083,Z6607,Z2083,Z2083⟩,⟨(R u108 Z3114 108),Z7657,(R u108 Z3114 108),(R u108 Z3114 108)⟩,(R (R Z4194 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4773 u20 20) u84 84),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u26 Z1299 26),(R Z6016 u110 110),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R (R Z2479 u40 40) u44 44),(R (R Z6865 u40 40) u110 110),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,Z3351⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z5062 u20 20) u84 84),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u26 Z1519 26),(R (R Z6190 u82 82) u94 94),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R (R Z2697 u84 84) u100 100),Z7108,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,Z3665⟩,⟨⟨(R u108 Z607 108),(R (R Z5260 u20 20) u84 84),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1901,Z6463,Z1901,Z1901⟩,⟨(R u113 Z2953 113),(R Z7299 u85 85),(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R (R Z3907 u20 20) u84 84)⟩,⟨⟨(R u15 Z764 15),Z5743,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u108 (R u106 Z2178 106) 108),(R Z6659 u110 110),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R u127 Z3166 127),(R Z7696 u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R (R Z4238 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4872,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1369,(R Z6063 u70 70),Z1369,Z1369⟩,⟨(R u113 Z2528 113),(R (R (R Z6910 u40 40) u70 70) u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3432⟩,⟨⟨(R u65 Z434 65),Z5144,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u88 Z1650 88),(R Z6222 u82 82),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u118 (R u86 Z2792 86) 118),Z7134,(R u118 (R u86 Z2792 86) 118),(R u118 (R u86 Z2792 86) 118)⟩,Z3724⟩,⟨⟨(R u79 Z658 79),(R (R Z5279 u20 20) u84 84),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1977,(R (R Z6520 u94 94) u110 110),Z1977,Z1977⟩,⟨(R u63 Z3025 63),(R Z7453 u85 85),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4044⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5785 u100 100),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u108 Z2278 108),(R (R Z6727 u70 70) u110 110),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u63 Z3241 63),Z7740,(R u63 Z3241 63),(R u63 Z3241 63)⟩,(R Z4432 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4572 u100 100),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 Z1162 88),Z5865,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2347,(R Z6768 u94 94),Z2347,Z2347⟩,⟨(R u63 Z3267 63),(R Z7820 u40 40),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),(R (R Z4934 u20 20) u84 84),(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨(R u26 Z1410 26),(R Z6128 u94 94),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u113 Z2570 113),(R Z7000 u70 70),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3506⟩,⟨⟨(R u15 Z518 15),Z5186,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1783,Z6292,Z1783,Z1783⟩,⟨(R u127 Z2852 127),(R (R Z7227 u82 82) u94 94),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3800⟩,⟨⟨(R (R (R Z723 u70 70) u94 94) u110 110),(R (R Z5306 u20 20) u84 84),(R (R (R Z723 u70 70) u94 94) u110 110),(R (R (R Z723 u70 70) u94 94) u110 110)⟩,⟨Z2064,(R Z6574 u40 40),Z2064,Z2064⟩,⟨(R Z3097 u44 44),(R (R Z7636 u40 40) u94 94),(R Z3097 u44 44),(R Z3097 u44 44)⟩,Z4132⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4716,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1286 u90 90),Z5982,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6832 u40 40) u94 94),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u127 Z3300 127)⟩,⟨⟨(R u79 Z334 79),Z5030,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R (R Z1495 u85 85) u94 94),Z6160,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R u113 Z2634 113),(R Z7050 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3632⟩,⟨⟨Z576,(R (R Z5239 u20 20) u84 84),Z576,Z576⟩,⟨Z1828,Z6416,Z1828,Z1828⟩,⟨(R u118 (R u88 Z2900 88) 118),(R (R Z7253 u82 82) u110 110),(R u118 (R u88 Z2900 88) 118),(R u118 (R u88 Z2900 88) 118)⟩,Z3863⟩,⟨⟨(R u79 Z748 79),Z5660,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z2107 u42 42),Z6620,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3124,Z7664,Z3124,Z3124⟩,(R (R Z4206 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4778 u20 20) u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u26 Z1303 26),Z6028,(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R u49 Z2509 49),(R Z6878 u110 110),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3359⟩,⟨⟨(R u88 Z396 88),(R (R Z5067 u20 20) u84 84),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6195 u82 82),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2717 49),(R Z7114 u110 110),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3680⟩,⟨⟨Z612,(R (R Z5265 u20 20) u84 84),Z612,Z612⟩,⟨Z1922,Z6484,Z1922,Z1922⟩,⟨Z2965,(R Z7363 u40 40),Z2965,Z2965⟩,(R (R Z3984 u20 20) u84 84)⟩,⟨⟨(R u15 Z768 15),(R Z5755 u100 100),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z2210 u44 44),(R Z6691 u110 110),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3196,(R Z7709 u94 94),Z3196,Z3196⟩,(R (R Z4246 u20 20) u84 84)⟩⟩,⟨⟨⟨Z172,(R Z4911 u100 100),Z172,Z172⟩,⟨Z1381,(R (R Z6075 u40 40) u70 70),Z1381,Z1381⟩,⟨(R u113 Z2532 113),(R (R Z6938 u70 70) u85 85),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3439⟩,⟨⟨(R u65 Z447 65),(R Z5151 u100 100),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6231 u82 82),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u118 (R u86 Z2797 86) 118),(R (R Z7154 u40 40) u110 110),(R u118 (R u86 Z2797 86) 118),(R u118 (R u86 Z2797 86) 118)⟩,Z3746⟩,⟨⟨Z671,(R (R Z5283 u20 20) u84 84),Z671,Z671⟩,⟨(R Z2002 u40 40),Z6536,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z3050 127),(R Z7465 u85 85),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z4064⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5803,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u108 Z2287 108),Z6736,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u127 Z3249 127),(R Z7751 u40 40),(R u127 Z3249 127),(R u127 Z3249 127)⟩,Z4452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4588 u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 (R u86 Z1212 86) 88),Z5890,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2356,(R Z6785 u85 85),Z2356,Z2356⟩,⟨(R u63 Z3271 63),Z7841,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R Z270 u22 22),(R Z4981 u100 100),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1430,Z6134,Z1430,Z1430⟩,⟨(R u49 Z2595 49),(R Z7015 u70 70),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3575⟩,⟨⟨(R u15 Z531 15),(R (R (R Z5212 u20 20) u84 84) u100 100),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1789,(R Z6311 u85 85),Z1789,Z1789⟩,⟨(R (R Z2881 u24 24) u54 54),(R (R Z7234 u82 82) u110 110),(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩,Z3828⟩,⟨⟨(R u15 Z731 15),(R (R Z5310 u20 20) u84 84),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2071,(R Z6588 u110 110),Z2071,Z2071⟩,⟨(R u108 Z3105 108),Z7643,(R u108 Z3105 108),(R u108 Z3105 108)⟩,(R Z4151 u100 100)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4740,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u26 Z1291 26),Z5992,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6838 u94 94),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3320⟩,⟨⟨(R u79 Z346 79),Z5044,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1503,(R Z6172 u82 82),Z1503,Z1503⟩,⟨Z2647,(R Z7074 u85 85),Z2647,Z2647⟩,Z3641⟩,⟨⟨(R Z589 u44 44),(R (R Z5247 u20 20) u84 84),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1871,Z6448,Z1871,Z1871⟩,⟨(R u49 Z2920 49),(R Z7262 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3874⟩,⟨⟨(R u79 Z753 79),(R Z5714 u100 100),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u106 Z2115 106),(R Z6632 u40 40),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u63 Z3140 63),(R Z7682 u110 110),(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R (R (R Z4216 u20 20) u84 84) u100 100)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4782 u20 20) u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u26 Z1307 26),(R (R Z6035 u70 70) u82 82),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R u49 Z2516 49),(R (R Z6890 u70 70) u94 94),(R u49 Z2516 49),(R u49 Z2516 49)⟩,Z3392⟩,⟨⟨Z406,(R (R Z5071 u20 20) u84 84),Z406,Z406⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6203 u82 82),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u118 (R u113 Z2731 113) 118),(R Z7119 u94 94),(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,Z3688⟩,⟨⟨(R u15 Z634 15),(R (R (R Z5269 u20 20) u84 84) u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1931,(R Z6496 u94 94),Z1931,Z1931⟩,⟨(R u106 Z2994 106),(R Z7426 u85 85),(R u106 Z2994 106),(R u106 Z2994 106)⟩,Z4006⟩,⟨⟨(R u79 Z788 79),(R Z5759 u100 100),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u108 Z2223 108),Z6707,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R Z3203 u54 54),(R (R Z7715 u40 40) u94 94),(R Z3203 u54 54),(R Z3203 u54 54)⟩,Z4320⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4917,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1390,(R (R Z6088 u70 70) u110 110),Z1390,Z1390⟩,⟨(R u113 Z2536 113),(R Z6973 u70 70),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3456⟩,⟨⟨Z459,(R Z5155 u100 100),Z459,Z459⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6244,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2806,Z7171,Z2806,Z2806⟩,Z3759⟩,⟨⟨Z688,(R (R Z5288 u20 20) u84 84),Z688,Z688⟩,⟨Z2007,(R Z6544 u40 40),Z2007,Z2007⟩,⟨(R u127 Z3061 127),Z7577,(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R Z4084 u100 100)⟩,⟨⟨(R Z941 u20 20),Z5810,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2302,(R Z6741 u40 40),Z2302,Z2302⟩,⟨(R u127 Z3253 127),Z7767,(R u127 Z3253 127),(R u127 Z3253 127)⟩,Z4468⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4510,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z967 u84 84),Z5825,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2319,(R Z6752 u82 82),Z2319,Z2319⟩,⟨(R u127 Z3258 127),(R Z7791 u110 110),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4926 u20 20) u84 84),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u26 Z1397 26),(R Z6104 u82 82),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u49 Z2544 49),(R (R Z6982 u70 70) u94 94),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3467⟩,⟨⟨(R u106 Z489 106),Z5161,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1735,Z6260,Z1735,Z1735⟩,⟨(R u127 Z2834 127),(R Z7215 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3764⟩,⟨⟨Z694,(R (R Z5299 u20 20) u84 84),Z694,Z694⟩,⟨Z2025,Z6558,Z2025,Z2025⟩,⟨Z3073,(R Z7587 u94 94),Z3073,Z3073⟩,Z4100⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4644,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 Z1228 88),(R Z5956 u70 70),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2364,Z6820,Z2364,Z2364⟩,(R u127 Z3292 127)⟩,⟨⟨(R u15 Z308 15),Z5010,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z6142 u40 40),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u49 Z2610 49),(R Z7040 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3614⟩,⟨⟨(R u79 Z551 79),(R (R Z5218 u20 20) u84 84),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1812 u100 100),(R Z6347 u85 85),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u118 Z2886 118),(R (R (R Z7241 u40 40) u82 82) u94 94),(R u118 Z2886 118),(R u118 Z2886 118)⟩,Z3843⟩,⟨⟨(R u15 Z741 15),Z5589,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z2079 u100 100),Z6599,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u108 Z3111 108),Z7651,(R u108 Z3111 108),(R u108 Z3111 108)⟩,Z4180⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4758 u100 100),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u26 Z1296 26),(R Z6004 u40 40),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z6849 u40 40),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,Z3327⟩,⟨⟨(R Z375 u40 40),Z5053,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u26 Z1512 26),(R Z6186 u82 82),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R Z2694 u100 100),Z7104,(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3658⟩,⟨⟨(R u108 Z601 108),(R (R Z5256 u20 20) u84 84),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1896,Z6456,Z1896,Z1896⟩,⟨(R u113 Z2943 113),(R (R Z7277 u40 40) u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3883⟩,⟨⟨(R u15 Z761 15),Z5726,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u106 Z2170 106),(R Z6644 u40 40),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u127 Z3162 127),(R Z7691 u94 94),(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R (R Z4232 u20 20) u84 84)⟩⟩,⟨⟨⟨Z146,Z4857,Z146,Z146⟩,⟨Z1356,(R Z6056 u70 70),Z1356,Z1356⟩,⟨(R u113 Z2525 113),(R (R (R Z6906 u70 70) u82 82) u94 94),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3412⟩,⟨⟨(R u1 Z423 1),(R Z5128 u100 100),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R Z1630 u24 24),(R Z6212 u82 82),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u118 (R u86 Z2783 86) 118),(R Z7127 u94 94),(R u118 (R u86 Z2783 86) 118),(R u118 (R u86 Z2783 86) 118)⟩,Z3716⟩,⟨⟨(R u79 Z648 79),(R (R (R Z5275 u20 20) u84 84) u100 100),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u118 Z1956 118),(R (R Z6507 u40 40) u94 94),(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R Z3013 u90 90),(R Z7444 u85 85),(R Z3013 u90 90),(R Z3013 u90 90)⟩,Z4032⟩,⟨⟨(R u79 Z793 79),(R Z5781 u100 100),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u108 (R u106 Z2272 106) 108),(R Z6721 u70 70),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨(R u63 Z3234 63),(R Z7731 u94 94),(R u63 Z3234 63),(R u63 Z3234 63)⟩,Z4360⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4556 u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1142,Z5855,Z1142,Z1142⟩,⟨(R Z2343 u110 110),(R (R Z6757 u40 40) u82 82),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u127 Z3263 127),(R Z7800 u40 40),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4931 u20 20) u84 84),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1404,Z6118,Z1404,Z1404⟩,⟨(R u49 Z2551 49),(R Z6992 u70 70),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3495⟩,⟨⟨(R u106 Z503 106),Z5178,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R Z1761 u100 100),(R Z6280 u110 110),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u127 Z2846 127),(R (R Z7223 u82 82) u110 110),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3793⟩,⟨⟨(R (R Z720 u94 94) u110 110),(R (R Z5303 u20 20) u84 84),(R (R Z720 u94 94) u110 110),(R (R Z720 u94 94) u110 110)⟩,⟨Z2058,Z6567,Z2058,Z2058⟩,⟨(R Z3094 u44 44),Z7631,(R Z3094 u44 44),(R Z3094 u44 44)⟩,Z4116⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4684,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1282 u90 90),(R Z5964 u82 82),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2371 u42 42),Z6828,(R Z2371 u42 42),(R Z2371 u42 42)⟩,(R u127 Z3296 127)⟩,⟨⟨(R u15 Z320 15),Z5024,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1471,(R Z6155 u110 110),Z1471,Z1471⟩,⟨(R u113 Z2624 113),(R Z7045 u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3618⟩,⟨⟨Z562,(R (R Z5236 u20 20) u84 84),Z562,Z562⟩,⟨Z1817,Z6410,Z1817,Z1817⟩,⟨(R u118 Z2897 118),(R Z7248 u82 82),(R u118 Z2897 118),(R u118 Z2897 118)⟩,Z3858⟩,⟨⟨(R u79 Z745 79),(R Z5611 u100 100),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2096,Z6608,Z2096,Z2096⟩,⟨(R u108 Z3116 108),Z7659,(R u108 Z3116 108),(R u108 Z3116 108)⟩,(R (R Z4196 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z4774 u20 20) u84 84) u100 100),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u26 Z1300 26),Z6018,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R u108 Z2497 108),(R Z6866 u40 40),(R u108 Z2497 108),(R u108 Z2497 108)⟩,Z3352⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R (R Z5063 u20 20) u84 84) u100 100),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z6191 u82 82) u94 94),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R (R Z2698 u84 84) u100 100),Z7109,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,Z3666⟩,⟨⟨(R u108 Z609 108),(R (R Z5262 u20 20) u84 84),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1911,(R Z6478 u110 110),Z1911,Z1911⟩,⟨(R u113 Z2955 113),Z7333,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3976⟩,⟨⟨(R u15 Z765 15),Z5747,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R u106 Z2187 106) u110 110),Z6664,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨Z3175,(R (R Z7698 u40 40) u94 94),Z3175,Z3175⟩,(R (R Z4240 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4874,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1370,(R Z6064 u70 70),Z1370,Z1370⟩,⟨(R u113 Z2529 113),(R (R (R Z6913 u70 70) u82 82) u110 110),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3434⟩,⟨⟨(R u65 Z437 65),Z5145,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1655 u94 94),(R Z6223 u82 82),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u118 Z2793 118),Z7136,(R u118 Z2793 118),(R u118 Z2793 118)⟩,Z3739⟩,⟨⟨(R u79 Z659 79),(R (R Z5280 u20 20) u84 84),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1989,(R Z6522 u94 94),Z1989,Z1989⟩,⟨(R u63 Z3037 63),(R Z7458 u85 85),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4052⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5788 u100 100),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u108 (R u106 Z2280 106) 108),(R Z6728 u70 70),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R u63 Z3244 63),(R Z7741 u40 40),(R u63 Z3244 63),(R u63 Z3244 63)⟩,Z4436⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4576 u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1181 u85 85),Z5869,(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨Z2350,(R (R Z6782 u85 85) u94 94),Z2350,Z2350⟩,⟨(R u63 Z3268 63),(R (R Z7827 u40 40) u110 110),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z262,(R (R Z4935 u20 20) u84 84),Z262,Z262⟩,⟨Z1413,Z6130,Z1413,Z1413⟩,⟨(R u118 (R u113 Z2572 113) 118),(R Z7006 u70 70),(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,Z3536⟩,⟨⟨(R u15 Z519 15),Z5189,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1786,(R Z6303 u85 85),Z1786,Z1786⟩,⟨Z2855,(R Z7228 u82 82),Z2855,Z2855⟩,Z3808⟩,⟨⟨(R u15 Z727 15),(R (R Z5307 u20 20) u84 84),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z2065,(R Z6576 u40 40),Z2065,Z2065⟩,⟨Z3099,(R (R Z7639 u94 94) u110 110),Z3099,Z3099⟩,Z4142⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4724,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1287,Z5984,Z1287,Z1287⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6833 u94 94),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3316⟩,⟨⟨(R u79 Z335 79),Z5031,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1496 u94 94),Z6166,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2635 113),(R Z7052 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3633⟩,⟨⟨Z579,(R (R Z5243 u20 20) u84 84),Z579,Z579⟩,⟨Z1834,(R Z6422 u40 40),Z1834,Z1834⟩,⟨(R u118 (R u88 Z2901 88) 118),(R Z7254 u82 82),(R u118 (R u88 Z2901 88) 118),(R u118 (R u88 Z2901 88) 118)⟩,Z3864⟩,⟨⟨(R u79 Z749 79),(R Z5663 u100 100),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z2108 u42 42),Z6627,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u63 Z3127 63),(R (R Z7669 u40 40) u110 110),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R (R Z4210 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4779 u20 20) u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u26 Z1304 26),(R Z6031 u70 70),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R u49 Z2510 49),Z6882,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3372⟩,⟨⟨(R u88 Z398 88),(R (R Z5068 u20 20) u84 84),(R u88 Z398 88),(R u88 Z398 88)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6196 u82 82),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2719 49),Z7115,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3683⟩,⟨⟨Z618,(R (R Z5266 u20 20) u84 84),Z618,Z618⟩,⟨Z1923,Z6492,Z1923,Z1923⟩,⟨(R u26 Z2978 26),(R (R Z7379 u40 40) u110 110),(R u26 Z2978 26),(R u26 Z2978 26)⟩,Z3992⟩,⟨⟨(R u79 Z785 79),(R Z5756 u100 100),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z2212 u44 44),(R Z6692 u110 110),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3199 u54 54),(R Z7711 u94 94),(R Z3199 u54 54),(R Z3199 u54 54)⟩,(R (R Z4248 u20 20) u84 84)⟩⟩,⟨⟨⟨Z178,Z4912,Z178,Z178⟩,⟨Z1382,(R (R Z6076 u40 40) u70 70),Z1382,Z1382⟩,⟨(R u113 Z2533 113),(R (R Z6960 u70 70) u94 94),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3445⟩,⟨⟨(R u65 Z449 65),(R Z5152 u100 100),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6232 u82 82),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u118 (R u86 Z2798 86) 118),(R Z7155 u40 40),(R u118 (R u86 Z2798 86) 118),(R u118 (R u86 Z2798 86) 118)⟩,Z3749⟩,⟨⟨Z678,(R (R Z5284 u20 20) u84 84),Z678,Z678⟩,⟨Z2003,Z6539,Z2003,Z2003⟩,⟨(R u127 Z3051 127),(R Z7467 u85 85),(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z4072⟩,⟨⟨(R (R Z887 u20 20) u22 22),Z5806,(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R u108 (R Z2293 u100 100) 108),(R Z6737 u94 94),(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,⟨(R u127 Z3250 127),(R Z7753 u40 40),(R u127 Z3250 127),(R u127 Z3250 127)⟩,Z4456⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4600,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u88 Z1218 88),Z5914,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2357,(R Z6790 u85 85),Z2357,Z2357⟩,⟨(R u63 Z3272 63),(R Z7850 u110 110),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R Z271 u22 22),Z4989,(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1439,Z6135,Z1439,Z1439⟩,⟨(R u49 Z2596 49),(R (R (R Z7018 u40 40) u70 70) u110 110),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3578⟩,⟨⟨(R u79 Z539 79),(R (R Z5213 u20 20) u84 84),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1791,(R Z6316 u85 85),Z1791,Z1791⟩,⟨(R (R (R Z2882 u24 24) u40 40) u54 54),(R Z7235 u82 82),(R (R (R Z2882 u24 24) u40 40) u54 54),(R (R (R Z2882 u24 24) u40 40) u54 54)⟩,Z3829⟩,⟨⟨(R u15 Z732 15),(R (R Z5311 u20 20) u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2072,Z6590,Z2072,Z2072⟩,⟨(R u108 Z3107 108),Z7644,(R u108 Z3107 108),(R u108 Z3107 108)⟩,(R Z4152 u100 100)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4742,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u26 Z1292 26),Z5994,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6839,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3321⟩,⟨⟨Z349,Z5045,Z349,Z349⟩,⟨Z1504,(R (R Z6174 u82 82) u85 85),Z1504,Z1504⟩,⟨Z2664,(R Z7081 u85 85),Z2664,Z2664⟩,Z3642⟩,⟨⟨(R Z590 u44 44),(R (R (R Z5248 u20 20) u84 84) u100 100),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1873,(R Z6450 u94 94),Z1873,Z1873⟩,⟨(R u49 Z2921 49),(R (R Z7268 u82 82) u110 110),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3875⟩,⟨⟨(R u79 Z754 79),(R Z5715 u100 100),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2135,(R (R Z6638 u40 40) u110 110),Z2135,Z2135⟩,⟨(R u127 Z3151 127),(R Z7684 u110 110),(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R (R Z4218 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4783 u20 20) u84 84),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u26 Z1308 26),(R (R Z6036 u70 70) u82 82),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u49 Z2517 49),(R Z6891 u70 70),(R u49 Z2517 49),(R u49 Z2517 49)⟩,Z3394⟩,⟨⟨(R u1 Z411 1),(R (R Z5072 u20 20) u84 84),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1606,(R Z6204 u82 82),Z1606,Z1606⟩,⟨(R u118 (R u113 Z2732 113) 118),(R Z7120 u94 94),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,Z3697⟩,⟨⟨Z643,(R (R (R Z5271 u20 20) u84 84) u100 100),Z643,Z643⟩,⟨Z1933,(R Z6498 u94 94),Z1933,Z1933⟩,⟨(R u106 Z2997 106),(R (R Z7430 u85 85) u110 110),(R u106 Z2997 106),(R u106 Z2997 106)⟩,(R Z4012 u100 100)⟩,⟨⟨(R u79 Z789 79),(R Z5763 u100 100),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u108 Z2224 108),Z6708,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u118 Z3208 118),(R (R Z7717 u40 40) u94 94),(R u118 Z3208 118),(R u118 Z3208 118)⟩,(R Z4332 u100 100)⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),Z4920,(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨Z1392,(R Z6092 u70 70),Z1392,Z1392⟩,⟨(R u113 Z2537 113),(R Z6974 u70 70),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3460⟩,⟨⟨(R u26 Z462 26),(R Z5156 u100 100),(R u26 Z462 26),(R u26 Z462 26)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6248,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u63 Z2814 63),(R Z7176 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3760⟩,⟨⟨Z689,(R (R Z5289 u20 20) u84 84),Z689,Z689⟩,⟨Z2009,Z6547,Z2009,Z2009⟩,⟨(R u127 Z3062 127),(R Z7578 u94 94),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4086⟩,⟨⟨Z963,Z5811,Z963,Z963⟩,⟨Z2303,(R Z6744 u110 110),Z2303,Z2303⟩,⟨(R u127 Z3254 127),Z7773,(R u127 Z3254 127),(R u127 Z3254 127)⟩,Z4470⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22375 ok22375)
