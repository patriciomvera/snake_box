import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1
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
private def s33304 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3195173) (lf 9002920916466635718676) (lf 90117)) (node (lf 1237135) (lf 864770297587728400) (lf 1237135) (lf 1237135)) (node (lf 614467) (lf 1080969471202066496) (lf 614467) (lf 614467)) (node (lf 7315742763) (lf 1062970465587028060) (lf 7315742763) (lf 7315742763))) (node (node (lf 9731907719) (lf 3162451) (lf 972867686445547556) (lf 9731907719)) (node (lf 102816082649227) (lf 131948911951896) (lf 102816082649227) (lf 102816082649227)) (node (lf 129757137682628) (lf 990866690986729480) (lf 129757137682628) (lf 129757137682628)) (node (lf 16577880275) (lf 8707628889501600137224) (lf 16577880275) (lf 16577880275))) (node (node (lf 720655664502898824) (lf 89619861700624) (lf 8707709977384637136946) (lf 720655664502898824)) (node (lf 29140480991253) (lf 7896134290838605381660) (lf 29140480991253) (lf 29140480991253)) (node (lf 103367511432038939215052822) (lf 846766896274964516) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1121531563521802424) (lf 6936642381429482881036) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 3959644179) (lf 119857706909748) (lf 990895279094595644) (lf 3959644179)) (node (lf 138001394393259) (lf 927837186387722286) (lf 138001394393259) (lf 138001394393259)) (node (lf 17181671640) (lf 1062950674377728056) (lf 17181671640) (lf 17181671640)) (node (lf 2023663) (lf 9002983962463372509196) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1204363) (lf 3440943) (lf 9002758795676143108132) (lf 1204363)) (node (lf 1335331) (lf 8855301925681393827856) (lf 1335331) (lf 1335331)) (node (lf 1035945575865442498) (lf 9298140911126400680014) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 68727060930661) (lf 7305541231908302716936) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 13624270987) (lf 3293533) (lf 9002857875967457067046) (lf 13624270987)) (node (lf 59926403915789) (lf 1135012667535654936) (lf 59926403915789) (lf 59926403915789)) (node (lf 130855776895118) (lf 860290892316508172) (lf 130855776895118) (lf 130855776895118)) (node (lf 139104933028083) (lf 7748461248061741924360) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14161240211) (lf 100066497314840) (lf 7969840217733447778360) (lf 14161240211)) (node (lf 93091568025198314593222676) (lf 864786790262095916) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8120901719) (lf 1062939679261450276) (lf 8120901719) (lf 8120901719)) (node (lf 2072701) (lf 738667311682322444) (lf 2072701) (lf 2072701))) (node (node (lf 51129505521677) (lf 1116994973108994106) (lf 8707809066472044118084) (lf 51129505521677)) (node (lf 68723570860085) (lf 1116994970222805044) (lf 68723570860085) (lf 68723570860085)) (node (lf 1925349) (lf 909834883244310596) (lf 1925349) (lf 1925349)) (node (lf 2105593) (lf 9002749779680795328532) (lf 2105593) (lf 2105593)))) (node (node (node (lf 9463472261) (lf 3277113) (lf 8707664933691781955620) (lf 9463472261)) (node (lf 125355399856260) (lf 85764859985944) (lf 125355399856260) (lf 125355399856260)) (node (lf 565257) (lf 9298239996915272777818) (lf 565257) (lf 565257)) (node (lf 1135039063399416036) (lf 7748299118475156291592) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 9731940491) (lf 3408241) (lf 9002839863767970807850) (lf 9731940491)) (node (lf 8781505959233624260750) (lf 1135039055815114776) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 133605361377491) (lf 1062926485121916940) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712130791) (lf 7748515291257270468616) (lf 16712130791) (lf 16712130791))) (node (node (lf 83418980840616371454885892) (lf 1116982328255512604) (lf 9002902921859335503928) (lf 83418980840616371454885892)) (node (lf 9076653869361651826838) (lf 864793387331960876) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 138003542139083) (lf 882798991828877354) (lf 138003542139083) (lf 138003542139083)) (node (lf 141304224719085) (lf 801717706465624076) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 88521223348365) (lf 1135043456478969976) (lf 9003074066341757288518) (lf 88521223348365)) (node (lf 139101174472891) (lf 1080983764853276724) (lf 139101174472891) (lf 139101174472891)) (node (lf 7047258181) (lf 108864469794886) (lf 7047258181) (lf 7047258181)) (node (lf 3227913) (lf 801722104512135188) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4764917767) (lf 3178821) (lf 9002857874867945439268) (lf 4764917767)) (node (lf 1368229) (lf 117653515894808) (lf 1368229) (lf 1368229)) (node (lf 15772278987) (lf 738665112055087112) (lf 15772278987) (lf 15772278987)) (node (lf 7584194665) (lf 8117306057544056471560) (lf 7584194665) (lf 7584194665))) (node (node (lf 11745222795) (lf 3375485) (lf 8707836073776157229098) (lf 11745222795)) (node (lf 92487031301390908245950482) (lf 819740897712701468) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 64327135158293) (lf 945860935041040404) (lf 64327135158293) (lf 64327135158293)) (node (lf 113643749955258445950943320) (lf 9002920909869565952008) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 14429905047) (lf 136352529055788) (lf 9003074058645175894072) (lf 14429905047)) (node (lf 12953526455) (lf 138546787287084) (lf 12953526455) (lf 12953526455)) (node (lf 1810651) (lf 945860937054306354) (lf 1810651) (lf 1810651)) (node (lf 1056879) (lf 8707709956493916209164) (lf 1056879) (lf 1056879))) (node (node (lf 270359) (lf 7084252365015470014480) (lf 9003074078436385194076) (lf 270359)) (node (lf 1564855) (lf 1116992771199762486) (lf 1564855) (lf 1564855)) (node (lf 7449927719) (lf 990907373118521426) (lf 7449927719) (lf 7449927719)) (node (lf 3424537) (lf 8117414150532183326740) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 548871) (lf 3326245) (lf 8707809040083765051412) (lf 548871)) (node (lf 2214830105) (lf 1080943082922737680) (lf 2214830105) (lf 2214830105)) (node (lf 1663171) (lf 9298140903429819285568) (lf 1663171) (lf 1663171)) (node (lf 16040960235) (lf 129749620686943) (lf 16040960235) (lf 16040960235))) (node (node (lf 1006739467) (lf 3342675) (lf 9003001990056021557284) (lf 1006739467)) (node (lf 1053944579064422562) (lf 927841584031383576) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1062970471896088716) (lf 74773770788872) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16309182643) (lf 7231925392399170682888) (lf 16309182643) (lf 16309182643))) (node (node (lf 3422724115) (lf 819744752043212816) (lf 882803390479368242) (lf 3422724115)) (node (lf 33538930286613) (lf 1080949679992766492) (lf 33538930286613) (lf 33538930286613)) (node (lf 135804250415303) (lf 891802892548751396) (lf 135804250415303) (lf 135804250415303)) (node (lf 8389615707) (lf 8117234002149041668108) (lf 8389615707) (lf 8389615707))) (node (node (lf 10537361547) (lf 138549404860468) (lf 1098981670956892220) (lf 10537361547)) (node (lf 7010609527555859234970) (lf 1135002771931168814) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 17181638816) (lf 945860937725395004) (lf 17181638816) (lf 17181638816)) (node (lf 2105473) (lf 1098955282677825548) (lf 2105473) (lf 2105473)))) (node (node (node (lf 7158066364012550996100) (lf 3195187) (lf 7231889378995314442276) (lf 7158066364012550996100)) (node (lf 417827) (lf 9150512881256066826256) (lf 417827) (lf 417827)) (node (lf 8486466157489704943750) (lf 1080981565829988436) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 110016824881924623630630956) (lf 630578721601978376) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 7453250302387237781643) (lf 3228003) (lf 6789203553321033809962) (lf 7453250302387237781643)) (node (lf 25841409253391) (lf 1080977167783411736) (lf 25841409253391) (lf 25841409253391)) (node (lf 647185) (lf 891789698409218060) (lf 647185) (lf 647185)) (node (lf 138555110105330) (lf 8707691939896383438856) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 15944596496403) (lf 138549404860440) (lf 9002857885863061717048) (lf 15944596496403)) (node (lf 65424633258023) (lf 102258474123308) (lf 65424633258023) (lf 65424633258023)) (node (lf 5973385241) (lf 860285396503117862) (lf 5973385241) (lf 5973385241)) (node (lf 68727329235005) (lf 747674510937079820) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 51131384569869) (lf 1080969474624847936) (lf 8707836088069808390212) (lf 51131384569869)) (node (lf 35738221977645) (lf 1080969471201902644) (lf 35738221977645) (lf 35738221977645)) (node (lf 1925351) (lf 972885278027612228) (lf 1925351) (lf 1925351)) (node (lf 3162371) (lf 6567806583544469602324) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10000375941) (lf 3473723) (lf 7305739405685070168100) (lf 10000375941)) (node (lf 56628003266567) (lf 837755296490422296) (lf 56628003266567) (lf 56628003266567)) (node (lf 860249) (lf 105015709261880) (lf 860249) (lf 860249)) (node (lf 7449731119) (lf 8707529810309797806088) (lf 7449731119) (lf 7449731119))) (node (node (lf 10537246853) (lf 3178869) (lf 8117414162626811232298) (lf 10537246853)) (node (lf 1581201) (lf 819740897712635932) (lf 1581201) (lf 1581201)) (node (lf 981902380672499858) (lf 738671709124853780) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577880247) (lf 8707745983091911983112) (lf 16577880247) (lf 16577880247))) (node (node (lf 10000416900) (lf 4496719916) (lf 8117513249515194957880) (lf 10000416900)) (node (lf 31339772813337) (lf 1080969471201902636) (lf 31339772813337) (lf 31339772813337)) (node (lf 1126020867820175514) (lf 990896932791222314) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 139104664527069) (lf 7231952416195958210572) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 121506840682637) (lf 819734300642705424) (lf 8117540285406610391122) (lf 121506840682637)) (node (lf 138551351550138) (lf 1135043453861691444) (lf 138551351550138) (lf 138551351550138)) (node (lf 7315693605) (lf 945866978798223434) (lf 7315693605) (lf 7315693605)) (node (lf 3260685) (lf 7231952420594004721684) (lf 3260685) (lf 3260685)))) (node (node (node (lf 13355786375) (lf 3162439) (lf 8117450188125295378468) (lf 13355786375)) (node (lf 12416508041) (lf 95661001654296) (lf 12416508041) (lf 12416508041)) (node (lf 129207314800843) (lf 801715506838388744) (lf 129207314800843) (lf 129207314800843)) (node (lf 140753663541484) (lf 7748380183268449107976) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 13892968591) (lf 3473789) (lf 1098971775352242218) (lf 13892968591)) (node (lf 837769598262853778) (lf 1080949679992504348) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 64327403610181) (lf 990896931314827284) (lf 64327403610181) (lf 64327403610181)) (node (lf 113643749955258445145505848) (lf 9002956938666584981512) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 31337759285257) (lf 819750800632234030) (lf 8707746011679214305340) (lf 31337759285257)) (node (lf 136352328261814) (lf 1080983764853276716) (lf 136352328261814) (lf 136352328261814)) (node (lf 14832853149) (lf 105015306682418) (lf 14832853149) (lf 14832853149)) (node (lf 1007711) (lf 7969876222341210996748) (lf 1007711) (lf 1007711))) (node (node (lf 221199) (lf 9297861653864642740240) (lf 221199) (lf 221199)) (node (lf 11806492703664705601592) (lf 864793388674187322) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16040911015) (lf 1062964968028889170) (lf 16040911015) (lf 16040911015)) (node (lf 3375389) (lf 7305793440084505690132) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1138821) (lf 3195179) (lf 9002983966861419020308) (lf 1138821)) (node (lf 4362346521) (lf 7600878292670588829712) (lf 4362346521) (lf 4362346521)) (node (lf 15369543813) (lf 963883575726997582) (lf 15369543813) (lf 15369543813)) (node (lf 16040943819) (lf 1099008059235991647) (lf 16040943819) (lf 16040943819))) (node (node (lf 5033287691) (lf 3424599) (lf 6936741474914936373286) (lf 5033287691)) (node (lf 33538124898341) (lf 1116992771199516696) (lf 33538124898341) (lf 33538124898341)) (node (lf 7449731147) (lf 1098953083654496264) (lf 7449731147) (lf 7449731147)) (node (lf 68727597867061) (lf 7969795155348894924808) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 5570453523) (lf 107212048072720) (lf 909824988243640370) (lf 5570453523)) (node (lf 64325255864341) (lf 8855419025868775440412) (lf 64325255864341) (lf 64325255864341)) (node (lf 135804116066455) (lf 945846088077295652) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980599019) (lf 6272631652368769122316) (lf 16980599019) (lf 16980599019))) (node (node (lf 14698111123) (lf 1080963977066709046) (lf 8117459212916736180292) (lf 14698111123)) (node (lf 9224227823600260169882) (lf 864791188308672564) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 876647) (lf 105015977771068) (lf 876647) (lf 876647)) (node (lf 8658034801) (lf 6789140490831622602772) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 2483101701) (lf 3375413) (lf 765702103586127908) (lf 2483101701)) (node (lf 1466531) (lf 1116971880478834704) (lf 1466531) (lf 1466531)) (node (lf 4765294601) (lf 1135026961187029076) (lf 4765294601) (lf 4765294601)) (node (lf 13429788193594314358828) (lf 6124985639985762959368) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 24740957888517) (lf 3211625) (lf 9002812842170206535722) (lf 24740957888517)) (node (lf 11745452199) (lf 131948912214040) (lf 11745452199) (lf 11745452199)) (node (lf 1728595) (lf 945832893937762316) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 7453331357280361742344) (lf 2023543) (lf 2023543))) (node (node (lf 29139004497941) (lf 783715955829489692) (lf 8117450199120411656248) (lf 29139004497941)) (node (lf 135802102669491) (lf 131948911951916) (lf 135802102669491) (lf 135802102669491)) (node (lf 16644776150) (lf 882796792805621798) (lf 16644776150) (lf 16644776150)) (node (lf 114852675792889672658288700) (lf 7231889365801174908940) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 85837127663781805736280076) (lf 131952334995540) (lf 1062957271447568452) (lf 85837127663781805736280076)) (node (lf 68723839311917) (lf 963883575726948404) (lf 68723839311917) (lf 68723839311917)) (node (lf 1925315) (lf 107759119622212) (lf 1925315) (lf 1925315)) (node (lf 3227907) (lf 765693307493105684) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13221666949) (lf 3350935) (lf 8707691955289546227748) (lf 13221666949)) (node (lf 10847144907794593103878) (lf 1116978477548142616) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12101532535097922191368) (lf 118760074371160) (lf 12101532535097922191368) (lf 12101532535097922191368)) (node (lf 16040943823) (lf 6567779555349635563528) (lf 16040943823) (lf 16040943823))) (node (node (lf 5301739535) (lf 3252619) (lf 7305793452179133595690) (lf 5301739535)) (node (lf 1466419) (lf 85767544471580) (lf 1466419) (lf 1466419)) (node (lf 48933972369477) (lf 860288693830090772) (lf 48933972369477) (lf 48933972369477)) (node (lf 9150697582724241866934) (lf 7969885227341442498568) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 3691192343) (lf 102259078152236) (lf 972878681561825336) (lf 3691192343)) (node (lf 66524279136281) (lf 963883575726948396) (lf 66524279136281) (lf 66524279136281)) (node (lf 51133398294557) (lf 1062954526829281322) (lf 51133398294557) (lf 51133398294557)) (node (lf 9445872513900345131228) (lf 8707691942095406694412) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 121508719730829) (lf 79170474541072) (lf 1098993765584797778) (lf 121508719730829)) (node (lf 138551351550108) (lf 7600923349557583544374) (lf 138551351550108) (lf 138551351550108)) (node (lf 16443613413) (lf 111063493050442) (lf 16443613413) (lf 16443613413)) (node (lf 3440913) (lf 7969822183543728963604) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13355901063) (lf 3244363) (lf 891802893152731172) (lf 13355901063)) (node (lf 1515657) (lf 1080959575597105176) (lf 1515657) (lf 1515657)) (node (lf 13624713357) (lf 882780300131205128) (lf 13624713357) (lf 13624713357)) (node (lf 7986896947) (lf 6936741458422261956616) (lf 7986896947) (lf 7986896947))) (node (node (lf 10035172900632860393480) (lf 3383707) (lf 7969822200036403380274) (lf 10035172900632860393480)) (node (lf 8929061901273685835922) (lf 819740899725983772) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 51132995510293) (lf 1062930883168428052) (lf 51132995510293) (lf 51132995510293)) (node (lf 136905775325369) (lf 990866691792273416) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 84628054252200188107210772) (lf 95663149137955) (lf 8707755018878469062716) (lf 84628054252200188107210772)) (node (lf 67623924949035) (lf 1135043453861691436) (lf 67623924949035) (lf 67623924949035)) (node (lf 16980353181) (lf 860290895269298232) (lf 16980353181) (lf 16980353181)) (node (lf 115457138689183988937637950) (lf 891789699013197836) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 86441664369572614215221262) (lf 864770297587662864) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12953559225) (lf 1080966172667183162) (lf 12953559225) (lf 12953559225)) (node (lf 1108016365720617126) (lf 118760074444888) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3490077) (lf 882786897804951572) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1138823) (lf 3391789) (lf 1098959680724336660) (lf 1138823)) (node (lf 1319069) (lf 9150404794865009737744) (lf 1319069) (lf 1319069)) (node (lf 47834057990151) (lf 1135020364117213262) (lf 47834057990151) (lf 47834057990151)) (node (lf 15772246187) (lf 6567671468958578475016) (lf 15772246187) (lf 15772246187))) (node (node (lf 10403029131) (lf 3490139) (lf 7969822193439333613606) (lf 10403029131)) (node (lf 59927477723179) (lf 105558753935384) (lf 59927477723179) (lf 59927477723179)) (node (lf 113813078204559) (lf 860278797688422412) (lf 113813078204559) (lf 113813078204559)) (node (lf 112434676557187077582258228) (lf 6936804508817045258248) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 14161191059) (lf 10939105304) (lf 1098976173398753330) (lf 14161191059)) (node (lf 64324987297813) (lf 9298275991627431346204) (lf 64324987297813) (lf 64324987297813)) (node (lf 1108003719927611542) (lf 990882084351082532) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16846315707) (lf 7231862344203410636812) (lf 16846315707) (lf 16846315707))) (node (node (lf 8043618171440365453450) (lf 927843788759089210) (lf 909834883848290372) (lf 8043618171440365453450)) (node (lf 35738222026781) (lf 1116992771199516724) (lf 35738222026781) (lf 35738222026781)) (node (lf 942147) (lf 1098981670956818492) (lf 942147) (lf 942147)) (node (lf 17249050865) (lf 7969732111551181389844) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 4630618117) (lf 3408183) (lf 6936777502612443775012) (lf 4630618117)) (node (lf 10773348923200854310916) (lf 9298140877041540218896) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 7047159879) (lf 8855419057754612645974) (lf 7047159879) (lf 7047159879)) (node (lf 139104396091621) (lf 6936642379230459625480) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 9887652997286160605194) (lf 3260781) (lf 7969822195638356869162) (lf 9887652997286160605194)) (node (lf 16040452263) (lf 1080983764853276696) (lf 16040452263) (lf 16040452263)) (node (lf 102157552558725185994768402) (lf 990868890211549196) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8121147447) (lf 846751503716155400) (lf 8121147447) (lf 8121147447))) (node (node (lf 46732801187861) (lf 864780749122306076) (lf 7969885253729721565240) (lf 46732801187861)) (node (lf 135801968320663) (lf 864791188308672556) (lf 135801968320663) (lf 135801968320663)) (node (lf 104576584825608357357961290) (lf 860285396771553322) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 139105067245805) (lf 8707628891700623392780) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 103914386186389) (lf 1117012565295038554) (lf 972886378143219782) (lf 103914386186389)) (node (lf 68723570810909) (lf 131948912214068) (lf 68723570810909) (lf 68723570810909)) (node (lf 8929278100447367282850) (lf 1098986069003329604) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3318163) (lf 6936777493816350752788) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1543577607) (lf 3473729) (lf 7969840206738331500580) (lf 1543577607)) (node (lf 15503581351) (lf 100059182366744) (lf 15503581351) (lf 15503581351)) (node (lf 12175328513094792527882) (lf 630578720997998600) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040714415) (lf 7305649318299359805448) (lf 16040714415) (lf 16040714415))) (node (node (lf 9731956875) (lf 3506553) (lf 891806191687614506) (lf 9731956875)) (node (lf 32439284424723) (lf 1116978477548273692) (lf 32439284424723) (lf 32439284424723)) (node (lf 64327672045651) (lf 891817739512496148) (lf 64327672045651) (lf 64327672045651)) (node (lf 66528306077785) (lf 9002902895471056437256) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 12282159251) (lf 117658683621420) (lf 8707854095871248138296) (lf 12282159251)) (node (lf 66524816023577) (lf 117653516222508) (lf 66524816023577) (lf 66524816023577)) (node (lf 1567303803656110108) (lf 846774592856358962) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 9335178535360133824700) (lf 7748479264659274694668) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 8117414157133615939724) (lf 1116971880478343184) (lf 1098997064119681112) (lf 8117414157133615939724)) (node (lf 516151) (lf 9150449851752004452406) (lf 516151) (lf 516151)) (node (lf 16443547813) (lf 1098989372571549770) (lf 16443547813) (lf 16443547813)) (node (lf 3293461) (lf 9002839851673342902292) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13745036271623) (lf 3490127) (lf 8117513238520078680100) (lf 13745036271623)) (node (lf 32438747488267) (lf 105557411659800) (lf 32438747488267) (lf 32438747488267)) (node (lf 15906611397) (lf 909801897895477256) (lf 15906611397) (lf 15906611397)) (node (lf 16577896691) (lf 7748398197666958622728) (lf 16577896691) (lf 16577896691))) (node (node (lf 88520417976457) (lf 3539327) (lf 7231970451485188653106) (lf 88520417976457)) (node (lf 64325255864371) (lf 864776895999770652) (lf 64325255864371) (lf 64325255864371)) (node (lf 1761367) (lf 860280998322323492) (lf 1761367) (lf 1761367)) (node (lf 141303956054201) (lf 9003074032256896827400) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1269787) (lf 1080959579020197934) (lf 945859282820808764) (lf 1269787)) (node (lf 103916399648939) (lf 1116988373152989230) (lf 103916399648939) (lf 103916399648939)) (node (lf 778319) (lf 972882535221231672) (lf 778319) (lf 778319)) (node (lf 2105535) (lf 945832894541742092) (lf 2105535) (lf 2105535))) (node (node (lf 1564833) (lf 1080943082922672144) (lf 1564833) (lf 1564833)) (node (lf 17248559289) (lf 8043708263219759530048) (lf 17248559289) (lf 17248559289)) (node (lf 13282196226605860044900) (lf 1098997069152944216) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3440927) (lf 7969885233938512265236) (lf 3440927) (lf 3440927)))))) (node (node (node (node (node (lf 155653) (lf 3227941) (lf 7969939277134040809492) (lf 155653)) (node (lf 1564823) (lf 927820693310439440) (lf 1564823) (lf 1564823)) (node (lf 680003) (lf 1116998268757901376) (lf 680003) (lf 680003)) (node (lf 7449960523) (lf 1098999268176199772) (lf 7449960523) (lf 7449960523))) (node (node (lf 9731907717) (lf 3195219) (lf 8707836070477622345764) (lf 9731907717)) (node (lf 129205167055019) (lf 136347495333912) (lf 129205167055019) (lf 129205167055019)) (node (lf 120959836651660) (lf 990896930509520904) (lf 120959836651660) (lf 120959836651660)) (node (lf 16577880243) (lf 9002776794681489833992) (lf 16577880243) (lf 16577880243))) (node (node (lf 1204243) (lf 79169333854224) (lf 9002857882564526833714) (lf 1204243)) (node (lf 64324987412517) (lf 8043708243428550230044) (lf 64324987412517) (lf 64324987412517)) (node (lf 119311441748167) (lf 882810541331480612) (lf 119311441748167) (lf 119311441748167)) (node (lf 1153058410315055288) (lf 7231790286609372577804) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 3959644171) (lf 131952334995508) (lf 8707854098070271393852) (lf 3959644171)) (node (lf 102816351084699) (lf 981880382318870574) (lf 102816351084699) (lf 102816351084699)) (node (lf 14765719712) (lf 882810542942093372) (lf 14765719712) (lf 14765719712)) (node (lf 2023615) (lf 990868890815528972) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1335435) (lf 3457327) (lf 6567806592340562624548) (lf 1335435)) (node (lf 303139) (lf 9150449830861283524624) (lf 303139) (lf 303139)) (node (lf 963883583311200390) (lf 9150666037728258162766) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 68727060930605) (lf 7748263089678137262088) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 11476885643) (lf 3318163) (lf 9002893904764476096550) (lf 11476885643)) (node (lf 59927477723149) (lf 113255335444504) (lf 59927477723149) (lf 59927477723149)) (node (lf 130855776862350) (lf 882810539720867852) (lf 130855776862350) (lf 130855776862350)) (node (lf 139104933028069) (lf 7969822176946659196936) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14161436819) (lf 105564055535640) (lf 8117414170323392626744) (lf 14161436819)) (node (lf 1499191) (lf 95663149137964) (lf 1499191) (lf 1499191)) (node (lf 5973401625) (lf 1098983323445657636) (lf 5973401625) (lf 5973401625)) (node (lf 70926889558125) (lf 8707601870102859120652) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 33537050976269) (lf 1135009371618508858) (lf 9002956971651933814852) (lf 33537050976269)) (node (lf 33539064438813) (lf 1135009369000722484) (lf 33539064438813) (lf 33539064438813)) (node (lf 1990885) (lf 945863686705791044) (lf 1990885) (lf 1990885)) (node (lf 17249018049) (lf 6789149498030877360148) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 10000343173) (lf 3359035) (lf 9002812838871671652388) (lf 10000343173)) (node (lf 1368103) (lf 783712100156669976) (lf 1368103) (lf 1368103)) (node (lf 7047159877) (lf 9298276025712291807322) (lf 7047159877) (lf 7047159877)) (node (lf 1957999) (lf 7969660047360073564168) (lf 1957999) (lf 1957999))) (node (node (lf 10537246859) (lf 3441009) (lf 7231970447087142141994) (lf 10537246859)) (node (lf 1581231) (lf 1135043453861691416) (lf 1581231) (lf 1581231)) (node (lf 120410953375891) (lf 1098983321835044876) (lf 120410953375891) (lf 120410953375891)) (node (lf 16712130775) (lf 7969876220142187741192) (lf 16712130775) (lf 16712130775))) (node (node (lf 85771907383428) (lf 1134996726765027356) (lf 7969903268128231079992) (lf 85771907383428)) (node (lf 9076653868811560468630) (lf 1135009369000722476) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 138003407855819) (lf 909832139498405930) (lf 138003407855819) (lf 138003407855819)) (node (lf 141304224719069) (lf 8707664920497642422284) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 103914654638229) (lf 702640708586242064) (lf 990902975675990090) (lf 103914654638229)) (node (lf 139100906021021) (lf 1117012562409111604) (lf 139100906021021) (lf 139100906021021)) (node (lf 7047258149) (lf 108858631249990) (lf 7047258149) (lf 7047258149)) (node (lf 3178765) (lf 8707664924895688933396) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4765048839) (lf 3260741) (lf 7305793448880598712356) (lf 4765048839)) (node (lf 11208532105) (lf 131948911886360) (lf 11208532105) (lf 11208532105)) (node (lf 13893197963) (lf 860278797419986952) (lf 13893197963) (lf 13893197963)) (node (lf 13577380161132323242088) (lf 738665112659066888) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 13892706443) (lf 3391869) (lf 9002983978956046925866) (lf 13892706443)) (node (lf 92487031319405306755432466) (lf 837755296490618908) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 51133264076869) (lf 945837291984273428) (lf 51133264076869) (lf 51133264076869)) (node (lf 113643749955258445950943288) (lf 8117513223126915891208) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 963870385950048390) (lf 138549404860460) (lf 7305793462074738245692) (lf 963870385950048390)) (node (lf 136902151184567) (lf 981902372551442476) (lf 136902151184567) (lf 136902151184567)) (node (lf 16980353243) (lf 972882534818578482) (lf 16980353243) (lf 16980353243)) (node (lf 1056863) (lf 9002857861673805905932) (lf 1056863) (lf 1056863))) (node (node (lf 270351) (lf 702640712344371216) (lf 1099008059235991656) (lf 270351)) (node (lf 1564847) (lf 8855419040162426601526) (lf 1564847) (lf 1564847)) (node (lf 7986798631) (lf 115461539561554) (lf 7986798631) (lf 7986798631)) (node (lf 3473689) (lf 846758100785922068) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 155659) (lf 3162407) (lf 9002956945263654748180) (lf 155659)) (node (lf 2214830097) (lf 1116971880478572560) (lf 2214830097) (lf 2214830097)) (node (lf 1728707) (lf 9150666030031676768320) (lf 1728707) (lf 1728707)) (node (lf 16846266603) (lf 134153237332072) (lf 16846266603) (lf 16846266603))) (node (node (lf 1812045835) (lf 3424597) (lf 1062939679261524004) (lf 1812045835)) (node (lf 1053937981793255562) (lf 100061195714584) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 129757137633420) (lf 1062954524547579912) (lf 129757137633420) (lf 129757137633420)) (node (lf 9224480056519836713138) (lf 7305712368694143107080) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5570207763) (lf 837759150552727568) (lf 9002893911361545863218) (lf 5570207763)) (node (lf 64325524332597) (lf 1116978477548601372) (lf 64325524332597) (lf 64325524332597)) (node (lf 119311441649815) (lf 909832139095752740) (lf 119311441649815) (lf 119311441649815)) (node (lf 8389615675) (lf 666609717644263436) (lf 8389615675) (lf 8389615675))) (node (node (lf 12550643867) (lf 138546787147828) (lf 9003074060844199149628) (lf 12550643867)) (node (lf 9224227824150620029098) (lf 9150666020136072118318) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 843877) (lf 972882535489667132) (lf 843877) (lf 843877)) (node (lf 8658067577) (lf 9003074034455920082956) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1089541) (lf 3227955) (lf 7305676355290286866468) (lf 1089541)) (node (lf 1351843) (lf 9298086833846011674640) (lf 1351843) (lf 1351843)) (node (lf 581701) (lf 1117010363385823316) (lf 581701) (lf 581701)) (node (lf 13429734148749317144620) (lf 8707493781512778776584) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 1155085) (lf 3260771) (lf 6936777505910978658346) (lf 1155085)) (node (lf 61026049810471) (lf 1117005965339246616) (lf 61026049810471) (lf 61026049810471)) (node (lf 7583948817) (lf 909832137485139980) (lf 7583948817) (lf 7583948817)) (node (lf 136355885498596) (lf 9002839845076273135624) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 29138736029715) (lf 85764860043292) (lf 7305793459875714990136) (lf 29138736029715)) (node (lf 93696104730989123407855638) (lf 105557411659820) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 66526426865689) (lf 860288695038050342) (lf 66526426865689) (lf 66526426865689)) (node (lf 68726792364093) (lf 6567806579146423091212) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 85835946946058649289785356) (lf 1116998271643877440) (lf 9002983993249698086980) (lf 85835946946058649289785356)) (node (lf 35738221977629) (lf 1116998268757737524) (lf 35738221977629) (lf 35738221977629)) (node (lf 1990887) (lf 990899682979577924) (lf 1990887) (lf 1990887)) (node (lf 3187075) (lf 6789167512429386874900) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074117765) (lf 3506491) (lf 7969822192339821985828) (lf 11074117765)) (node (lf 56628540137479) (lf 864776894657298456) (lf 56628540137479) (lf 56628540137479)) (node (lf 729097) (lf 105015977697340) (lf 729097) (lf 729097)) (node (lf 16175194347) (lf 9002677715489687502856) (lf 16175194347) (lf 16175194347))) (node (node (lf 702640716170477700) (lf 3277173) (lf 846770195413827626) (lf 702640716170477700)) (node (lf 1974465) (lf 837755296490553372) (lf 1974465) (lf 1974465)) (node (lf 1089988771729391762) (lf 860278798225293332) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577781975) (lf 9002893888271801679880) (lf 16577781975) (lf 16577781975))) (node (node (lf 85771907383428) (lf 100066497314860) (lf 945857083797553208) (lf 85771907383428)) (node (lf 66524279136309) (lf 1116998268757737516) (lf 66524279136309) (lf 66524279136309)) (node (lf 1126020317460381850) (lf 990885382885965866) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 139104664527037) (lf 7305739392490930634764) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 103914386137229) (lf 837748699420622864) (lf 9002984000946279481426) (lf 103914386137229)) (node (lf 1135012671898730652) (lf 7084387493895012302902) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7852564549) (lf 972888583004946506) (lf 7852564549) (lf 7852564549)) (node (lf 3293453) (lf 7305739396888977145876) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11208351879) (lf 3457353) (lf 882795693897973796) (lf 11208351879)) (node (lf 1515685) (lf 927837185984806936) (lf 1515685) (lf 1515685)) (node (lf 8634058124478159274122) (lf 860288693024784392) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1990771) (lf 8117315064743311228936) (lf 1990771) (lf 1990771))) (node (node (lf 7600842263877932630150) (lf 3506557) (lf 9003074050948594499626) (lf 7600842263877932630150)) (node (lf 1089973376620322978) (lf 1116978477548339228) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 48933972254741) (lf 105013293416468) (lf 48933972254741) (lf 48933972254741)) (node (lf 113643749955257345633878072) (lf 972852293282758664) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 48932092846101) (lf 837765199141748782) (lf 9002893916859104002108) (lf 48932092846101)) (node (lf 1531963) (lf 1117012562409111596) (lf 1531963) (lf 1531963)) (node (lf 139103053766813) (lf 97863514972210) (lf 139103053766813) (lf 139103053766813)) (node (lf 974959) (lf 882782499758440460) (lf 974959) (lf 974959))) (node (node (lf 778267) (lf 783705503087034384) (lf 778267) (lf 778267)) (node (lf 96718788228421268288241696) (lf 9298023806540972556346) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16577781959) (lf 1098993765584724050) (lf 16577781959) (lf 16577781959)) (node (lf 3391773) (lf 7748515297854340235284) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1204357) (lf 3244331) (lf 990873288862040084) (lf 1204357)) (node (lf 4362346513) (lf 819734302656217104) (lf 4362346513) (lf 4362346513)) (node (lf 125357547602052) (lf 981897974504915022) (lf 125357547602052) (lf 125357547602052)) (node (lf 16040943787) (lf 5460866824533992112136) (lf 16040943787) (lf 16040943787))) (node (node (lf 2885902347) (lf 3490135) (lf 765703203097755686) (lf 2885902347)) (node (lf 24741897609229) (lf 1135007169977434136) (lf 24741897609229) (lf 24741897609229)) (node (lf 5302214671) (lf 860268902083624972) (lf 5302214671) (lf 5302214671)) (node (lf 66528305913909) (lf 8117369107938839773192) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10134659219) (lf 1080953530431176720) (lf 972875383026942002) (lf 10134659219)) (node (lf 33538661720085) (lf 9150566931048665137180) (lf 33538661720085) (lf 33538661720085)) (node (lf 1108004270019068102) (lf 972882533879054372) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 16980599003) (lf 6567779557548658819084) (lf 16980599003) (lf 16980599003))) (node (node (lf 12550627467) (lf 1116992774085738550) (lf 891820485338775620) (lf 12550627467)) (node (lf 1548349) (lf 100061195714612) (lf 1548349) (lf 1548349)) (node (lf 942183) (lf 103361073111100) (lf 942183) (lf 942183)) (node (lf 8658034753) (lf 6936714443421567451156) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 4630585349) (lf 3391797) (lf 8707628904894762926116) (lf 4630585349)) (node (lf 1351717) (lf 1134986279256752144) (lf 1351717) (lf 1351717)) (node (lf 729159) (lf 1117024657037197396) (lf 729159) (lf 729159)) (node (lf 139104396091627) (lf 6272559592575707807752) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 80999653353768227677749252) (lf 3309929) (lf 6936804527508742930474) (lf 80999653353768227677749252)) (node (lf 11745452175) (lf 136347495596056) (lf 11745452175) (lf 11745452175)) (node (lf 50033618231379) (lf 972882532268441612) (lf 50033618231379) (lf 50033618231379)) (node (lf 8121147507) (lf 7748479262460251439112) (lf 8121147507) (lf 8121147507))) (node (node (lf 46731190542357) (lf 89620667072540) (lf 882806689014251576) (lf 46731190542357)) (node (lf 100617327796375) (lf 136347495333932) (lf 100617327796375) (lf 100617327796375)) (node (lf 1794139) (lf 105014501376038) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672121417788) (lf 7305676342096147333132) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 85837127663780156267462668) (lf 1080983764853276707) (lf 1098986069003403332) (lf 85837127663780156267462668)) (node (lf 68723839311901) (lf 1080977167783411764) (lf 68723839311901) (lf 68723839311901)) (node (lf 1925283) (lf 1062957277017636932) (lf 1925283) (lf 1925283)) (node (lf 3252619) (lf 8707628896098669903892) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221798021) (lf 3375425) (lf 9002839860469435924516) (lf 13221798021)) (node (lf 10847144912192639614982) (lf 1134992876326060056) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1663051) (lf 12818645087) (lf 1663051) (lf 1663051)) (node (lf 16040943791) (lf 6789140484234552836104) (lf 16040943791) (lf 16040943791))) (node (node (lf 3154239499) (lf 3375481) (lf 882798992432857130) (lf 3154239499)) (node (lf 32439284441139) (lf 963856087935975452) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327403610195) (lf 860290892853379092) (lf 64327403610195) (lf 64327403610195)) (node (lf 2039929) (lf 8117459179931387346952) (lf 2039929) (lf 2039929))) (node (node (lf 5838675991) (lf 105564055535660) (lf 8707836081472738623544) (lf 5838675991)) (node (lf 35737953542169) (lf 981897974504865836) (lf 35737953542169) (lf 35737953542169)) (node (lf 68725718605853) (lf 1098983323848310826) (lf 68725718605853) (lf 68725718605853)) (node (lf 9445872513900345131196) (lf 9002839847275296391180) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 6936696433977169445004) (lf 963849490866044944) (lf 9003074072938827055186) (lf 6936696433977169445004)) (node (lf 1564735) (lf 864791189650931766) (lf 1564735) (lf 1564735)) (node (lf 15906676933) (lf 111057654505546) (lf 15906676933) (lf 15906676933)) (node (lf 3457297) (lf 8117396136133673811988) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13356032135) (lf 3260747) (lf 8707755005684329529380) (lf 13356032135)) (node (lf 101166211170440) (lf 1135002771930857496) (lf 101166211170440) (lf 101166211170440)) (node (lf 15906611403) (lf 891817738707189768) (lf 15906611403) (lf 15906611403)) (node (lf 8255332435) (lf 7231889363602151653384) (lf 8255332435) (lf 8255332435))) (node (node (lf 79724190736521) (lf 3441023) (lf 828760194950823986) (lf 79724190736521)) (node (lf 33538930286643) (lf 7084387479601361141788) (lf 33538930286643) (lf 33538930286643)) (node (lf 64327672045589) (lf 1098983322371915796) (lf 64327672045589) (lf 64327672045589)) (node (lf 141303956283609) (lf 9003001974662858768392) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 84628054252196339615170568) (lf 95668451049518) (lf 909830485801779260) (lf 84628054252196339615170568)) (node (lf 94905178124558541550665770) (lf 837765192095268910) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16980353181) (lf 882810542673657912) (lf 16980353181) (lf 16980353181)) (node (lf 2105595) (lf 8707754992490189996044) (lf 2105595) (lf 2105595))) (node (node (lf 1319067) (lf 927820693310373904) (lf 1319067) (lf 1319067)) (node (lf 12953559201) (lf 1135009369000935482) (lf 12953559201) (lf 12953559201)) (node (lf 8121032807) (lf 118754235899992) (lf 8121032807) (lf 8121032807)) (node (lf 3522845) (lf 8707745989688981749780) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1204359) (lf 3457325) (lf 9003074038853966594068) (lf 1204359)) (node (lf 12953329809) (lf 837748701165731856) (lf 12953329809) (lf 12953329809)) (node (lf 98531217821735768159698950) (lf 8043744299713359953998) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9224444023324234301610) (lf 6789032397843495747592) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11476770955) (lf 3539291) (lf 8117414160427787976742) (lf 11476770955)) (node (lf 59926403964941) (lf 981890277923356696) (lf 59926403964941) (lf 59926403964941)) (node (lf 131405532684431) (lf 860280996711710732) (lf 131405532684431) (lf 131405532684431)) (node (lf 112434528969722038816768052) (lf 7231952413996934955016) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 12013723795) (lf 13086588952) (lf 7231970454783723536440) (lf 12013723795)) (node (lf 93089501971846011145191444) (lf 95661001654316) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1777753) (lf 105014367158308) (lf 1777753) (lf 1777753)) (node (lf 16846250203) (lf 7305649320498383061004) (lf 16846250203) (lf 16846250203))) (node (node (lf 1286173) (lf 102265520816186) (lf 7969939303522319876164) (lf 1286173)) (node (lf 68723839311931) (lf 1135007169977434164) (lf 68723839311931) (lf 68723839311931)) (node (lf 942115) (lf 891820491177246788) (lf 942115) (lf 942115)) (node (lf 2105597) (lf 8117306064141126238228) (lf 2105597) (lf 2105597)))) (node (node (node (lf 2483200005) (lf 3424567) (lf 7231925407792333471780) (lf 2483200005)) (node (lf 10773348927598900822020) (lf 9150666003643397701648) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 7047012361) (lf 9150566962934502342742) (lf 7047012361) (lf 7047012361)) (node (lf 16175177957) (lf 7231790284410349322248) (lf 16175177957) (lf 16175177957))) (node (node (lf 9887652997285959254020) (lf 3309933) (lf 8117396148228301717546) (lf 9887652997285959254020)) (node (lf 96218744414351) (lf 1117012562409111576) (lf 96218744414351) (lf 96218744414351)) (node (lf 102158438002440724053245970) (lf 105012756545548) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7986798679) (lf 8707709954294892953608) (lf 7986798679) (lf 7986798679))) (node (node (lf 83417800140907063963435012) (lf 927831143905607708) (lf 8117459206319666413624) (lf 83417800140907063963435012)) (node (lf 7010591510958326464662) (lf 100061195714604) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 104576584825608357357961242) (lf 860290894329774122) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139105067245789) (lf 9002776796880513089548) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 121506572230805) (lf 1135026963804553306) (lf 990900776652734534) (lf 121506572230805)) (node (lf 68723570745373) (lf 136347495596084) (lf 68723570745373) (lf 68723570745373)) (node (lf 1876069) (lf 909835982755938374) (lf 1876069) (lf 1876069)) (node (lf 3326211) (lf 7231925398996240449556) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2617319431) (lf 3506497) (lf 8117414159328276348964) (lf 2617319431)) (node (lf 12282290311) (lf 105557411594264) (lf 12282290311) (lf 12282290311)) (node (lf 12175328519691862294538) (lf 860268901815189512) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 8855513644349823500462) (lf 7453223270889304653832) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9731956871) (lf 3539321) (lf 8707755008982864412714) (lf 9731956871)) (node (lf 63225878470707) (lf 1134992876326191132) (lf 63225878470707) (lf 63225878470707)) (node (lf 51132995624981) (lf 891794096455729172) (lf 51132995624981) (lf 51132995624981)) (node (lf 66528306077753) (lf 7748542312855034740744) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14429642899) (lf 119857706909740) (lf 9003002001051137835064) (lf 14429642899)) (node (lf 11511308769138242404404) (lf 119852807913516) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 1567320846287716380) (lf 882810542271004722) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 9445872510601273245884) (lf 7969840193544191967244) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 8117414155484147122316) (lf 1134986279256260624) (lf 9003074076237361938520) (lf 8117414155484147122316)) (node (lf 516143) (lf 9298023804341949300790) (lf 516143) (lf 516143)) (node (lf 15369543845) (lf 1098989367538212938) (lf 15369543845) (lf 15369543845)) (node (lf 3326229) (lf 7231970434992514236436) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13745036271621) (lf 3178833) (lf 945846088681275428) (lf 13745036271621)) (node (lf 58827831894059) (lf 5637570584) (lf 58827831894059) (lf 58827831894059)) (node (lf 14832672909) (lf 945830694914506760) (lf 14832672909) (lf 14832672909)) (node (lf 16846332147) (lf 7969759126551875895304) (lf 16846332147) (lf 16846332147))) (node (node (lf 9731940489) (lf 10939293740) (lf 7969840214434912895026) (lf 9731940489)) (node (lf 33538661834789) (lf 9150449837458353291292) (lf 33538661834789) (lf 33538661834789)) (node (lf 65426781003799) (lf 860285396368900132) (lf 65426781003799) (lf 65426781003799)) (node (lf 1153058410315284696) (lf 6051198665889813790732) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1946378251) (lf 1116988376039227438) (lf 972880880585080892) (lf 1946378251)) (node (lf 103916399648923) (lf 1135002771930906670) (lf 103916399648923) (lf 103916399648923)) (node (lf 17248788697) (lf 990896933730746424) (lf 17248788697) (lf 17248788697)) (node (lf 2056439) (lf 9002956940865608237068) (lf 2056439) (lf 2056439))) (node (node (lf 1269911) (lf 1134986279256424464) (lf 1269911) (lf 1269911)) (node (lf 9445602264933595545760) (lf 8855365002464456196160) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1925227) (lf 1098997064119607384) (lf 1925227) (lf 1925227)) (node (lf 3473695) (lf 891794097059708948) (lf 3473695) (lf 3473695)))))) (node (node (node (node (node (lf 90119) (lf 3260709) (lf 8117513229723985657876) (lf 90119)) (node (lf 1564815) (lf 79170474770448) (lf 1564815) (lf 1564815)) (node (lf 1614019) (lf 1135012667535818816) (lf 1614019) (lf 1614019)) (node (lf 8255266891) (lf 1098999263142862940) (lf 8255266891) (lf 8255266891))) (node (node (lf 79174032212100) (lf 3227987) (lf 9002983975657512042532) (lf 79174032212100)) (node (lf 129204361715851) (lf 837769590141796376) (lf 129204361715851) (lf 129204361715851)) (node (lf 129755929673868) (lf 990866691188293640) (lf 129755929673868) (lf 129755929673868)) (node (lf 16846315731) (lf 6789203534629336137736) (lf 16846315731) (lf 16846315731))) (node (node (lf 1543675923) (lf 783715955024183312) (lf 7305793456577180106802) (lf 1543675923)) (node (lf 64324987412501) (lf 8855364982673246896156) (lf 64324987412501) (lf 64324987412501)) (node (lf 135804250415315) (lf 882795693293994020) (lf 135804250415315) (lf 135804250415315)) (node (lf 1153058410180837560) (lf 7748299120674179547148) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 6107389979) (lf 136350381572148) (lf 9003002003250161090620) (lf 6107389979)) (node (lf 138001260109995) (lf 1080959575597416494) (lf 138001260109995) (lf 138001260109995)) (node (lf 140752254075040) (lf 882808887433527356) (lf 140752254075040) (lf 140752254075040)) (node (lf 1958079) (lf 9003001976861882023948) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1597579) (lf 3506479) (lf 6789167521225479897124) (lf 1597579)) (node (lf 319523) (lf 9298023783451228373008) (lf 319523) (lf 319523)) (node (lf 1035941177349128326) (lf 9298239990318203011150) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 68726792429613) (lf 7969624018563054534664) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 13624369291) (lf 3514795) (lf 909818391173873702) (lf 13624369291)) (node (lf 11068532865973856059404) (lf 963883575726948376) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1071970524325265550) (lf 882782499154460684) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1135043461982863588) (lf 8117396129536604045320) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 7748434236364146507923) (lf 131952334995480) (lf 846777891995222072) (lf 7748434236364146507923)) (node (lf 31339772796967) (lf 1080959575597105196) (lf 31339772796967) (lf 31339772796967)) (node (lf 66526426882073) (lf 1098968476817285156) (lf 66526426882073) (lf 66526426882073)) (node (lf 68727329366109) (lf 9002749775282748817420) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 51129237020685) (lf 927847087293972544) (lf 8117540277710028996676) (lf 51129237020685)) (node (lf 68723570860077) (lf 927847081589604404) (lf 68723570860077) (lf 68723570860077)) (node (lf 1876163) (lf 945863680263340100) (lf 1876163) (lf 1876163)) (node (lf 2105585) (lf 6936723450620822208532) (lf 2105585) (lf 2105585)))) (node (node (node (lf 11074084997) (lf 3391803) (lf 6936804524210208047140) (lf 11074084997)) (node (lf 30239724199943) (lf 85765396856856) (lf 30239724199943) (lf 30239724199943)) (node (lf 5973254153) (lf 9298276037806919712880) (lf 5973254153) (lf 5973254153)) (node (lf 7584211023) (lf 8117233999950018412552) (lf 7584211023) (lf 7584211023))) (node (node (lf 9731940485) (lf 3457393) (lf 7748479281151949111338) (lf 9731940485)) (node (lf 1433745) (lf 783712100156801052) (lf 1433745) (lf 1433745)) (node (lf 133605092909203) (lf 1098955282677751820) (lf 133605092909203) (lf 133605092909203)) (node (lf 16712130743) (lf 8117450172732132589576) (lf 16712130743) (lf 16712130743))) (node (node (lf 85771907383428) (lf 95668450738220) (lf 909828286778523704) (lf 85771907383428)) (node (lf 1515577) (lf 927847081589604396) (lf 1515577) (lf 1515577)) (node (lf 1126020867820241098) (lf 945860936517435434) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 141304224719037) (lf 9002812825677532119052) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 121506840682645) (lf 79167790186512) (lf 1062960569982451786) (lf 121506840682645)) (node (lf 139101174472861) (lf 1117024657037197364) (lf 139101174472861) (lf 139101174472861)) (node (lf 7852630117) (lf 1062958370959122502) (lf 7852630117) (lf 7852630117)) (node (lf 3195149) (lf 9002812830075578630164) (lf 3195149) (lf 3195149)))) (node (node (node (lf 9597689991) (lf 3293509) (lf 7748515306650433257508) (lf 9597689991)) (node (lf 1515687) (lf 136347495268376) (lf 1515687) (lf 1515687)) (node (lf 15772377291) (lf 860280996443275272) (lf 15772377291) (lf 15772377291)) (node (lf 16175194349) (lf 8707601867903835865096) (lf 16175194349) (lf 16175194349))) (node (node (lf 11745222791) (lf 3416479) (lf 990885383489945642) (lf 11745222791)) (node (lf 102816619585683) (lf 864776894657495068) (lf 102816619585683) (lf 102816619585683)) (node (lf 64327672078421) (lf 972882532805312532) (lf 64327672078421) (lf 64327672078421)) (node (lf 113643749955258445950812216) (lf 945830695518486536) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 31337759301653) (lf 95668450787374) (lf 7969876248729490063420) (lf 31337759301653)) (node (lf 16711622839) (lf 1080981565829988396) (lf 16711622839) (lf 16711622839)) (node (lf 14832853149) (lf 972875382422962226) (lf 14832853149) (lf 14832853149)) (node (lf 1007735) (lf 7305793435686459179020) (lf 1007735) (lf 1007735))) (node (node (lf 778273) (lf 8043483056850111528976) (lf 778273) (lf 778273)) (node (lf 1581121) (lf 9150666024534118629430) (lf 1581121) (lf 1581121)) (node (lf 6912794663) (lf 115455701016658) (lf 6912794663) (lf 6912794663)) (node (lf 3490073) (lf 8707709960891962720276) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211559) (lf 8117540251321749930004) (lf 77978150488493595035746308)) (node (lf 4362346525) (lf 1134986279256490000) (lf 4362346525) (lf 4362346525)) (node (lf 1613893) (lf 9298239982621621616704) (lf 1613893) (lf 1613893)) (node (lf 15906726091) (lf 134148204068959) (lf 15906726091) (lf 15906726091))) (node (node (lf 2885787659) (lf 3359063) (lf 1098968476817358884) (lf 2885787659)) (node (lf 1053944578863022218) (lf 981884780365135896) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1695823) (lf 1062924286098661384) (lf 1695823) (lf 1695823)) (node (lf 2007157) (lf 7453286321284087955464) (lf 2007157) (lf 2007157))) (node (node (lf 3422740499) (lf 864780748316999696) (lf 891810589734125618) (lf 3422740499)) (node (lf 31339638464533) (lf 1134992876326518812) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804116164807) (lf 909817291058266148) (lf 135804116164807) (lf 135804116164807)) (node (lf 8255135803) (lf 8707529812508821061644) (lf 8255135803) (lf 8255135803))) (node (node (lf 14698127515) (lf 837769597188259894) (lf 7748524331441874059332) (lf 14698127515)) (node (lf 9224227824150620029082) (lf 9298276001523035996206) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 876645) (lf 990896933999181884) (lf 876645) (lf 876645)) (node (lf 8658067569) (lf 6272631656766815633428) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 872488965) (lf 3277107) (lf 7748398213060121411620) (lf 872488965)) (node (lf 1368227) (lf 981863889644453904) (lf 1368227) (lf 1368227)) (node (lf 5973270597) (lf 1080983764853276756) (lf 5973270597) (lf 5973270597)) (node (lf 13429788193594314407980) (lf 9002641686692668473352) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 15944059559941) (lf 3309923) (lf 801734199140040746) (lf 15944059559941)) (node (lf 11142328850567594852366) (lf 117653516222488) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 925713) (lf 909804096918732812) (lf 925713) (lf 925713)) (node (lf 138554908754148) (lf 7231970428395444469768) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 46730922074131) (lf 89620667007004) (lf 7748515317645549535288) (lf 46730922074131)) (node (lf 101717107957927) (lf 113254932578348) (lf 101717107957927) (lf 101717107957927)) (node (lf 8120901657) (lf 860290894061338662) (lf 8120901657) (lf 8120901657)) (node (lf 114852675792889672658419804) (lf 6789167508031340363788) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 85837127537679366701088780) (lf 1135012670153392192) (lf 990899677141106756) (lf 85837127537679366701088780)) (node (lf 68723839311925) (lf 1135012667535654964) (lf 68723839311925) (lf 68723839311925)) (node (lf 1892515) (lf 990899676537126980) (lf 1892515) (lf 1892515)) (node (lf 3195139) (lf 6936741465019331723284) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221601413) (lf 3522875) (lf 8117396144929766834212) (lf 13221601413)) (node (lf 10846928735012479320070) (lf 981870486713761816) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 860169) (lf 107764958093380) (lf 860169) (lf 860169)) (node (lf 16175194343) (lf 6125057697579801018376) (lf 16175194343) (lf 16175194343))) (node (node (lf 1171471) (lf 3309941) (lf 8707709972986590625834) (lf 1171471)) (node (lf 1974417) (lf 864776894657429532) (lf 1974417) (lf 1974417)) (node (lf 1089990970752647314) (lf 860280997248581652) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577781943) (lf 7453376393276635529224) (lf 16577781943) (lf 16577781943))) (node (node (lf 10470203524) (lf 100060054863916) (lf 9002956965054864048184) (lf 10470203524)) (node (lf 35737953558553) (lf 1135012667535654956) (lf 35737953558553) (lf 35737953558553)) (node (lf 1810525) (lf 105014769811498) (lf 1810525) (lf 1810525)) (node (lf 139104664395965) (lf 7969822179145682452492) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 121506572181645) (lf 864770297587499024) (lf 9003002015344788996178) (lf 121506572181645)) (node (lf 1135012671898730652) (lf 837769591886659638) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7852564517) (lf 972888576562495562) (lf 7852564517) (lf 7852564517)) (node (lf 3326221) (lf 7453313349478921994260) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13355835527) (lf 3162443) (lf 8707745998485074772004) (lf 13355835527)) (node (lf 1351817) (lf 95663149137944) (lf 1351817) (lf 1351817)) (node (lf 14832722117) (lf 860290892048072712) (lf 14832722117) (lf 14832722117)) (node (lf 7852679251) (lf 6567806576947399835656) (lf 7852679251) (lf 7852679251))) (node (node (lf 1187857) (lf 3539325) (lf 6936804531906789441586) (lf 1187857)) (node (lf 1089971177395601554) (lf 1134992876326256668) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 64327403610133) (lf 81370840555540) (lf 64327403610133) (lf 64327403610133)) (node (lf 136905775554777) (lf 8707836055084459556872) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 84626873552489231146975240) (lf 864786796906020910) (lf 7969885255928744820796) (lf 84626873552489231146975240)) (node (lf 33539064487979) (lf 1117024657037197356) (lf 33539064487979) (lf 33539064487979)) (node (lf 2072797) (lf 1062954527366152242) (lf 2072797) (lf 2072797)) (node (lf 974943) (lf 8707745985290935238668) (lf 974943) (lf 974943))) (node (node (lf 188431) (lf 79168327221264) (lf 188431) (lf 188431)) (node (lf 11806492703664705601568) (lf 927843783457488954) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16577781927) (lf 990910678095855704) (lf 16577781927) (lf 16577781927)) (node (lf 3440925) (lf 7969876226739257507860) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1335429) (lf 3309867) (lf 9003001981259928535060) (lf 1335429)) (node (lf 10805813393) (lf 8043600150440423374864) (lf 10805813393) (lf 10805813393)) (node (lf 1630279) (lf 1080977167783460942) (lf 1630279) (lf 1630279)) (node (lf 16846250187) (lf 6051162634893771505672) (lf 16846250187) (lf 16846250187))) (node (node (lf 5033517067) (lf 3391835) (lf 6936777503711955402790) (lf 5033517067)) (node (lf 59926403964965) (lf 102260219002904) (lf 59926403964965) (lf 59926403964965)) (node (lf 100949364644899552838074382) (lf 666609717040283660) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 68727329169461) (lf 801715507442368520) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10403094675) (lf 1134996725959720976) (lf 9002983983354093436978) (lf 10403094675)) (node (lf 64325524299813) (lf 9298140883638609985564) (lf 64325524299813) (lf 64325524299813)) (node (lf 1108004270019068054) (lf 972867685841567780) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 16980598971) (lf 6789140486433576091660) (lf 16980598971) (lf 16980598971))) (node (node (lf 14698111115) (lf 1135007172595253302) (lf 8707755023276515573828) (lf 14698111115)) (node (lf 35738222026805) (lf 981884780365135924) (lf 35738222026805) (lf 35738222026805)) (node (lf 942187) (lf 1062954528037240892) (lf 942187) (lf 942187)) (node (lf 8657969217) (lf 7231862348601457147924) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1409392645) (lf 3424565) (lf 9002776810074652622884) (lf 1409392645)) (node (lf 10773132750418740527108) (lf 8043744265628499492880) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 860231) (lf 1135039055815114836) (lf 860231) (lf 860231)) (node (lf 16175177963) (lf 6567707497755597504520) (lf 16175177963) (lf 16175177963))) (node (node (lf 9887580933094851559428) (lf 3178861) (lf 7231952432688632627242) (lf 9887580933094851559428)) (node (lf 16040452267) (lf 981902372551442456) (lf 16040452267) (lf 16040452267)) (node (lf 50033618214931) (lf 972854491702034444) (lf 50033618214931) (lf 50033618214931)) (node (lf 8121147495) (lf 7969840191345168711688) (lf 8121147495) (lf 8121147495))) (node (node (lf 46732801155093) (lf 819744752848519196) (lf 8707746009480191049784) (lf 46732801155093)) (node (lf 135801968418983) (lf 138546787024940) (lf 135801968418983) (lf 135801968418983)) (node (lf 51133398278219) (lf 1062954526560845862) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852565098911132447113276) (lf 7969759128750899150860) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 85837127663781805736230924) (lf 1080983768276009050) (lf 9003074065242245660740) (lf 85837127663781805736230924)) (node (lf 33538661785629) (lf 1117005965339246644) (lf 33538661785629) (lf 33538661785629)) (node (lf 1990851) (lf 1062957271447494724) (lf 1990851) (lf 1990851)) (node (lf 3285391) (lf 9002776801278559600660) (lf 3285391) (lf 3285391)))) (node (node (node (lf 7231862348606289805445) (lf 3408193) (lf 7231970443788607258660) (lf 7231862348606289805445)) (node (lf 12282355879) (lf 95660598984728) (lf 12282355879) (lf 12282355879)) (node (lf 12175328519692063694914) (lf 134153237332063) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16040911055) (lf 6936714436824497684488) (lf 16040911055) (lf 16040911055))) (node (node (lf 3154239495) (lf 3424633) (lf 8707746001783609655338) (lf 3154239495)) (node (lf 30240126951443) (lf 981870486713892892) (lf 30240126951443) (lf 30240126951443)) (node (lf 48933972369429) (lf 882810540257738772) (lf 48933972369429) (lf 48933972369429)) (node (lf 66528440393785) (lf 891787499989942280) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 3691175955) (lf 105557613084716) (lf 9002983986652628320312) (lf 3691175955)) (node (lf 66524816023605) (lf 1080977167783411756) (lf 66524816023605) (lf 66524816023605)) (node (lf 68725718556701) (lf 1098971775352168490) (lf 68725718556701) (lf 68725718556701)) (node (lf 9445872513900345000124) (lf 7231970430594467725324) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 8117288054694580748428) (lf 981863889643962384) (lf 9003002018643323879512) (lf 8117288054694580748428)) (node (lf 532543) (lf 8043645207327418089526) (lf 532543) (lf 532543)) (node (lf 15906676901) (lf 1062960575552520266) (lf 15906676901) (lf 15906676901)) (node (lf 3178773) (lf 828743702276407316) (lf 3178773) (lf 3178773)))) (node (node (node (lf 7305658333200028598407) (lf 3293515) (lf 9002902910864219226148) (lf 7305658333200028598407)) (node (lf 1400875) (lf 100059182432280) (lf 1400875) (lf 1400875)) (node (lf 14832722061) (lf 891787499385962504) (lf 14832722061) (lf 14832722061)) (node (lf 8255332403) (lf 7305676339897124077576) (lf 8255332403) (lf 8255332403))) (node (node (lf 9731956877) (lf 3473791) (lf 8707691962986127622194) (lf 9731956877)) (node (lf 31339638579237) (lf 837755298235498524) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327135043605) (lf 1098959680724262932) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303956283577) (lf 1062924286098735112) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 84628054252200188107210760) (lf 963865988708352046) (lf 9002920938456868274236) (lf 84628054252200188107210760)) (node (lf 94905178124558541550665754) (lf 864786790262145070) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 778331) (lf 882806688410271800) (lf 778331) (lf 778331)) (node (lf 2105591) (lf 909804097522712588) (lf 2105591) (lf 2105591))) (node (node (lf 1319063) (lf 79170474704912) (lf 1319063) (lf 1319063)) (node (lf 17248559293) (lf 927847081992372288) (lf 17248559293) (lf 17248559293)) (node (lf 8121032805) (lf 1062968272133914712) (lf 8121032805) (lf 8121032805)) (node (lf 3359007) (lf 9002893894868871446548) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1335431) (lf 3359023) (lf 6936723459416915230756) (lf 1335431)) (node (lf 1319057) (lf 7600923328666862616592) (lf 1319057) (lf 1319057)) (node (lf 127008023109831) (lf 8855419053356566134862) (lf 127008023109831) (lf 127008023109831)) (node (lf 1941613) (lf 6936606350433440595976) (lf 1941613) (lf 1941613))) (node (node (lf 13624254603) (lf 3244381) (lf 846767996390572070) (lf 13624254603)) (node (lf 33538124849165) (lf 1080969471201902616) (lf 33538124849165) (lf 33538124849165)) (node (lf 130855776895174) (lf 860285394758287372) (lf 130855776895174) (lf 130855776895174)) (node (lf 112434676543674628493180980) (lf 7305739390291907379208) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 14161207443) (lf 95668450738200) (lf 7453331383668640809016) (lf 14161207443)) (node (lf 93091568025198314593337380) (lf 819750793317302316) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5973401685) (lf 90166933577764) (lf 5973401685) (lf 5973401685)) (node (lf 16846119099) (lf 7748371178268217606156) (lf 16846119099) (lf 16846119099))) (node (node (lf 15944730714125) (lf 981886984287633466) (lf 8117513256112264724548) (lf 15944730714125)) (node (lf 33539064504365) (lf 864793387331960884) (lf 33539064504365) (lf 33539064504365)) (node (lf 106994141370981130044981282) (lf 891820484734795844) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249050817) (lf 738671709728833556) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 4630683653) (lf 3522871) (lf 7969795170742057713700) (lf 4630683653)) (node (lf 88255274414894044026257412) (lf 9298239956233342550032) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 729157) (lf 9298140915524447191126) (lf 729157) (lf 729157)) (node (lf 16980517101) (lf 7305577260705321746440) (lf 16980517101) (lf 16980517101))) (node (node (lf 9887652997286160605188) (lf 3342701) (lf 828755796904312874) (lf 9887652997286160605188)) (node (lf 131403384971431) (lf 1135026961187029016) (lf 131403384971431) (lf 131403384971431)) (node (lf 102158438020455122562727954) (lf 76972794044428) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7986667575) (lf 9002857859474782650376) (lf 7986667575) (lf 7986667575))) (node (node (lf 83418980732527781374738436) (lf 981874339434151964) (lf 891813888269008952) (lf 83418980732527781374738436)) (node (lf 9076653869361651925158) (lf 1080963973643681836) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 104576584825608357357895706) (lf 846770194809847850) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139105067245757) (lf 6789203536828359393292) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 103914386186381) (lf 1117024659922944112) (lf 1062958370959196230) (lf 103914386186381)) (node (lf 95509714816837451367415836) (lf 138546787287092) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 7315726437) (lf 945864779774967878) (lf 7315726437) (lf 7315726437)) (node (lf 3178761) (lf 7305712375291212873748) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4764852231) (lf 3522881) (lf 846766896878944292) (lf 4764852231)) (node (lf 15503646887) (lf 113254932512792) (lf 15503646887) (lf 15503646887)) (node (lf 99740291233317385788735498) (lf 666607518017028104) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1974385) (lf 7748371176069194350600) (lf 1974385) (lf 1974385))) (node (node (lf 11745239183) (lf 3187075) (lf 909820590197129258) (lf 11745239183)) (node (lf 92484965266054652776169490) (lf 783712100559470620) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 64327135158341) (lf 909832138022010900) (lf 64327135158341) (lf 64327135158341)) (node (lf 66528305946681) (lf 8117477194329896861704) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 12282159239) (lf 131948912074796) (lf 1062950674377801784) (lf 12282159239)) (node (lf 11511308765289750364184) (lf 131948912214060) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 12839492372788973043740) (lf 882803389875388466) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 1056891) (lf 8117414146134136815628) (lf 1056891) (lf 1056891))) (node (node (lf 8117414157133615890572) (lf 702640709660016656) (lf 1062970465587101788) (lf 8117414157133615890572)) (node (lf 1581247) (lf 9150512902146787754038) (lf 1581247) (lf 1581247)) (node (lf 1099008066820014244) (lf 972892981051457618) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3375385) (lf 7305757411287486660628) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1677860873) (lf 3211601) (lf 8707809048879858073636) (lf 1677860873)) (node (lf 90068884478223274941366282) (lf 117653515960344) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15906414733) (lf 972882532000006152) (lf 15906414733) (lf 15906414733)) (node (lf 16443662547) (lf 8117333079141820743688) (lf 16443662547) (lf 16443662547))) (node (node (lf 10805715085) (lf 138549404860483) (lf 8117414167024857743410) (lf 10805715085)) (node (lf 33538661834773) (lf 9298023790048298139676) (lf 33538661834773) (lf 33538661834773)) (node (lf 103366625961301253300994070) (lf 860288694903832612) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1153058410315284664) (lf 6272559594774731063308) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 3959660571) (lf 1135002774548742190) (lf 8707836083671761879100) (lf 3959660571)) (node (lf 138001394393267) (lf 819750795330633774) (lf 138001394393267) (lf 138001394393267)) (node (lf 14832836769) (lf 105015709335608) (lf 14832836769) (lf 14832836769)) (node (lf 2056431) (lf 972854492306014220) (lf 2056431) (lf 2056431))) (node (node (lf 1269903) (lf 783705505637187600) (lf 1269903) (lf 1269903)) (node (lf 565315) (lf 9150512907644345892928) (lf 565315) (lf 565315)) (node (lf 7449976939) (lf 120959097700444) (lf 7449976939) (lf 7449976939)) (node (lf 3490079) (lf 9002902902068126203924) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 155655) (lf 3309861) (lf 945837292588253204) (lf 155655)) (node (lf 855771900466610318) (lf 981863889644191760) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 1630403) (lf 8043744292016778559552) (lf 1630403) (lf 1630403)) (node (lf 7181262891) (lf 129755190755432) (lf 7181262891) (lf 7181262891))) (node (node (lf 1138699) (lf 3277139) (lf 990882084955062308) (lf 1138699)) (node (lf 837765199679471754) (lf 864791188308672536) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 129757137682572) (lf 105012488110088) (lf 129757137682572) (lf 129757137682572)) (node (lf 16846315699) (lf 6936777487219280986120) (lf 16846315699) (lf 16846315699))) (node (node (lf 1812111379) (lf 89619861766160) (lf 7969876243231931924530) (lf 1812111379)) (node (lf 33538930286629) (lf 981870486714220572) (lf 33538930286629) (lf 33538930286629)) (node (lf 119311441748119) (lf 891817740586237988) (lf 119311441748119) (lf 119311441748119)) (node (lf 2056315) (lf 7969660049559096819724) (lf 2056315) (lf 2056315))) (node (node (lf 10537361555) (lf 136352529055796) (lf 1062952873401057340) (lf 10537361555)) (node (lf 138001260109979) (lf 1116988373153251374) (lf 138001260109979) (lf 138001260109979)) (node (lf 17181671584) (lf 909832140706365500) (lf 17181671584) (lf 17181671584)) (node (lf 1153058960071049406) (lf 1062926485121990668) (lf 1153058960071049406) (lf 1153058960071049406)))) (node (node (node (lf 1335443) (lf 3162419) (lf 6936741473815424745508) (lf 1335443)) (node (lf 352291) (lf 927820693713305616) (lf 352291) (lf 352291)) (node (lf 1035945575395639430) (lf 981902372551442516) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13429788193594314408036) (lf 8117197971152999383048) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 13624500363) (lf 3162467) (lf 1062940778773151782) (lf 13624500363)) (node (lf 1433647) (lf 981897974504865816) (lf 1433647) (lf 1433647)) (node (lf 925775) (lf 891817738975625228) (lf 925775) (lf 925775)) (node (lf 1135043461982863588) (lf 828737105206640648) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1220629) (lf 136350381572120) (lf 8707709980683172020280) (lf 1220629)) (node (lf 30239992635415) (lf 100059182432300) (lf 30239992635415) (lf 30239992635415)) (node (lf 8120901717) (lf 860280998456541222) (lf 8120901717) (lf 8120901717)) (node (lf 68727329366077) (lf 6936723446222775697420) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 51131384569877) (lf 981890282822516800) (lf 972885278631592004) (lf 51131384569877)) (node (lf 68723570860061) (lf 105558753935412) (lf 68723570860061) (lf 68723570860061)) (node (lf 1876131) (lf 972885284470063172) (lf 1876131) (lf 1876131)) (node (lf 2105537) (lf 7231871355800711905300) (lf 2105537) (lf 2105537)))) (node (node (node (lf 13221568645) (lf 3440955) (lf 7231952429390097743908) (lf 13221568645)) (node (lf 56628540203047) (lf 819740897712504856) (lf 56628540203047) (lf 56628540203047)) (node (lf 7046995977) (lf 105015306608690) (lf 7046995977) (lf 7046995977)) (node (lf 7584210991) (lf 666607518621007880) (lf 7584210991) (lf 7584210991))) (node (node (lf 10537279629) (lf 3482023) (lf 7969840210036866383914) (lf 10537279629)) (node (lf 1974447) (lf 85765396987932) (lf 1974447) (lf 1974447)) (node (lf 1089990970954113218) (lf 860277698713649172) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577880279) (lf 882780300735184904) (lf 16577880279) (lf 16577880279))) (node (node (lf 10470203538) (lf 10939170860) (lf 7969939296925250109496) (lf 10470203538)) (node (lf 35737953558581) (lf 105558753935404) (lf 35737953558581) (lf 35737953558581)) (node (lf 1126020867820241050) (lf 972882534281707562) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 141304224653501) (lf 6936804511016068513804) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 103914654638221) (lf 79168327057424) (lf 9003074068540780544074) (lf 103914654638221)) (node (lf 105565801365660) (lf 1135039055815114804) (lf 105565801365660) (lf 105565801365660)) (node (lf 7315693637) (lf 1098987168514957382) (lf 7315693637) (lf 7315693637)) (node (lf 3244301) (lf 6936804515414115024916) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10134560903) (lf 3342661) (lf 7969876235535350530084) (lf 10134560903)) (node (lf 1368201) (lf 138546786959384) (lf 1368201) (lf 1368201)) (node (lf 14698504331) (lf 860285394489851912) (lf 14698504331) (lf 14698504331)) (node (lf 17248952557) (lf 9002749773083725561864) (lf 17248952557) (lf 17248952557))) (node (node (lf 13892706439) (lf 3441021) (lf 1062942977796407338) (lf 13892706439)) (node (lf 133603213631667) (lf 85767544537116) (lf 133603213631667) (lf 133603213631667)) (node (lf 51133264076821) (lf 972858889748545556) (lf 51133264076821) (lf 51133264076821)) (node (lf 113643491687329514818043960) (lf 8707809033486695284744) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 18143619751945) (lf 95662008336430) (lf 882808888037507132) (lf 18143619751945)) (node (lf 16711688377) (lf 1117010363385823276) (lf 16711688377) (lf 16711688377)) (node (lf 16980353243) (lf 990896933328093234) (lf 16980353243) (lf 16980353243)) (node (lf 1007727) (lf 7748515293456293724172) (lf 1007727) (lf 1007727))) (node (node (lf 221207) (lf 8855139796094808195088) (lf 221207) (lf 221207)) (node (lf 11806208975238779568160) (lf 9298276005921082507318) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16040911047) (lf 1062964973599031378) (lf 16040911047) (lf 16040911047)) (node (lf 3522841) (lf 9002857866071852417044) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1106053) (lf 3162411) (lf 972858890352525332) (lf 1106053)) (node (lf 2214797329) (lf 7084369458605781860368) (lf 2214797329) (lf 2214797329)) (node (lf 11953940565910645915652) (lf 9298276011418640646208) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15906726059) (lf 1099008064269221996) (lf 15906726059) (lf 15906726059))) (node (node (lf 5033271307) (lf 3408215) (lf 9003074047650059616292) (lf 5033271307)) (node (lf 8633913991695749628042) (lf 1080963973643681816) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5302214727) (lf 1098983321566609416) (lf 5302214727) (lf 5302214727)) (node (lf 68727597867093) (lf 7748434226463977652232) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 3422773267) (lf 89619862028304) (lf 9002902918560800620594) (lf 3422773267)) (node (lf 64325255864357) (lf 8043744272225569259548) (lf 64325255864357) (lf 64325255864357)) (node (lf 118211661586583) (lf 945860936114782244) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980599027) (lf 9002677717688710758412) (lf 16980599027) (lf 16980599027))) (node (node (lf 12550627475) (lf 864791194952532022) (lf 7969885260326791331908) (lf 12550627475)) (node (lf 9224227824150619963546) (lf 837769590141796404) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 942181) (lf 103361072848956) (lf 942181) (lf 942181)) (node (lf 8658067521) (lf 6567779561946705330196) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1409359877) (lf 3326259) (lf 7969759141945038684196) (lf 1409359877)) (node (lf 1400995) (lf 1080943082922999824) (lf 1400995) (lf 1400995)) (node (lf 7047012421) (lf 1117012562409111636) (lf 7047012421) (lf 7047012421)) (node (lf 13429788191944845590572) (lf 6051198663690790535176) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 24740957921293) (lf 3342691) (lf 8707664936990316838954) (lf 24740957921293)) (node (lf 11142328850567594819598) (lf 119852807913496) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 184725470298128) (lf 945860934504169484) (lf 184725470298128) (lf 184725470298128)) (node (lf 138555110105316) (lf 7305757404690416893960) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 46731190509587) (lf 85766403620892) (lf 7969876246530466807864) (lf 46731190509587)) (node (lf 101717107957911) (lf 5637570604) (lf 101717107957911) (lf 101717107957911)) (node (lf 16711885015) (lf 882810541465698342) (lf 16711885015) (lf 16711885015)) (node (lf 114852675792889672658419772) (lf 6936741460621285212172) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 85837127663781805736280084) (lf 131948912214051) (lf 9003002007648207601732) (lf 85837127663781805736280084)) (node (lf 35738221912093) (lf 113255335444532) (lf 35738221912093) (lf 35738221912093)) (node (lf 1990891) (lf 107764958167108) (lf 1990891) (lf 1990891)) (node (lf 3219847) (lf 7231889370199221420052) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11074183301) (lf 3277117) (lf 828752498369429540) (lf 11074183301)) (node (lf 10847144912193109418018) (lf 1080949679992307736) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 7047159817) (lf 115461539487826) (lf 7047159817) (lf 7047159817)) (node (lf 16175194319) (lf 6272631650169745866760) (lf 16175194319) (lf 16175194319))) (node (node (lf 3154255887) (lf 3342709) (lf 9002857878166480322602) (lf 3154255887)) (node (lf 131954281660560) (lf 927827290380140572) (lf 131954281660560) (lf 131954281660560)) (node (lf 51133264076883) (lf 860285395295158292) (lf 51133264076883) (lf 51133264076883)) (node (lf 16577650871) (lf 7748524298456525225992) (lf 16577650871) (lf 16577650871))) (node (node (lf 1677910023) (lf 102265520603180) (lf 8117540271112959230008) (lf 1677910023)) (node (lf 66524816023607) (lf 113255335444524) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725718605909) (lf 93465468461098) (lf 68725718605909) (lf 68725718605909)) (node (lf 139104127525053) (lf 828739304229896204) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 121508719730837) (lf 927820693310210064) (lf 1062964968028962898) (lf 121508719730837)) (node (lf 138551150198940) (lf 9297996782744185028662) (lf 138551150198940) (lf 138551150198940)) (node (lf 6778560549) (lf 990902975072010314) (lf 6778560549) (lf 6778560549)) (node (lf 3408145) (lf 7748461254658811691028) (lf 3408145) (lf 3408145)))) (node (node (node (lf 11208417415) (lf 3195211) (lf 9002893903664964468772) (lf 11208417415)) (node (lf 12416491657) (lf 981880382318559256) (lf 12416491657) (lf 12416491657)) (node (lf 15906463941) (lf 882810539452432392) (lf 15906463941) (lf 15906463941)) (node (lf 7852679219) (lf 6789167505832317108232) (lf 7852679219) (lf 7852679219))) (node (node (lf 1140957193) (lf 3359103) (lf 7231952437086679138354) (lf 1140957193)) (node (lf 1089973376418857106) (lf 7084369465202851627036) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 64327672045637) (lf 1062954525352886292) (lf 64327672045637) (lf 64327672045637)) (node (lf 136905775554745) (lf 9002983960264349253640) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 84628054144109948558278664) (lf 927837191689322542) (lf 891816087292264508) (lf 84628054144109948558278664)) (node (lf 32439015923739) (lf 1135039055815114796) (lf 32439015923739) (lf 32439015923739)) (node (lf 1810589) (lf 1098983324385181746) (lf 1810589) (lf 1810589)) (node (lf 909407) (lf 9002893890470824935436) (lf 909407) (lf 909407))) (node (node (lf 778263) (lf 819734300642869264) (lf 778263) (lf 778263)) (node (lf 11806492703664705568800) (lf 981886979388637242) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15503777959) (lf 990910671653404760) (lf 15503777959) (lf 15503777959)) (node (lf 3473693) (lf 8117450179329202356244) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1597573) (lf 3375405) (lf 1062930883168501780) (lf 1597573)) (node (lf 12953329821) (lf 8855256889685120040976) (lf 12953329821) (lf 12953329821)) (node (lf 5839118407) (lf 1117005965339295822) (lf 5839118407) (lf 5839118407)) (node (lf 16846250155) (lf 6272523563778688778248) (lf 16846250155) (lf 16846250155))) (node (node (lf 9597722763) (lf 3440987) (lf 6936804525309719674918) (lf 9597722763)) (node (lf 33538124898317) (lf 927847081589604376) (lf 33538124898317) (lf 33538124898317)) (node (lf 131405532717255) (lf 860277698176778252) (lf 131405532717255) (lf 131405532717255)) (node (lf 112434676557187077582389300) (lf 9002812823478508863496) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 12013707411) (lf 89620666875928) (lf 1062947375842918450) (lf 12013707411)) (node (lf 64325524299797) (lf 9150666010240467468316) (lf 64325524299797) (lf 64325524299797)) (node (lf 1108004270018969750) (lf 990896932388569124) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 16846315739) (lf 6936714439023520940044) (lf 16846315739) (lf 16846315739))) (node (node (lf 14698373275) (lf 864793393975787578) (lf 9002902928456405270596) (lf 14698373275)) (node (lf 35738222026797) (lf 1080963973643681844) (lf 35738222026797) (lf 35738222026797)) (node (lf 876611) (lf 1098983325056270396) (lf 876611) (lf 876611)) (node (lf 17249050873) (lf 7748371182666264117268) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 2483134469) (lf 3359031) (lf 6789203550022498926628) (lf 2483134469)) (node (lf 10773348927599370608674) (lf 9150566924451595370512) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 581641) (lf 1135043453861691476) (lf 581641) (lf 581641)) (node (lf 16980484331) (lf 6789068426640514777096) (lf 16980484331) (lf 16980484331))) (node (node (lf 9887652990688889487364) (lf 3244397) (lf 7305739408983605051434) (lf 9887652990688889487364)) (node (lf 11745419407) (lf 1117010363385823256) (lf 11745419407) (lf 11745419407)) (node (lf 102158438020456222141603906) (lf 990896930777956364) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8121147479) (lf 8117414143935113560072) (lf 8121147479) (lf 8121147479))) (node (node (lf 46731190509573) (lf 837759151358033948) (lf 9002893914660080746552) (lf 46731190509573)) (node (lf 135801968418967) (lf 837769590141796396) (lf 135801968418967) (lf 135801968418967)) (node (lf 67626072694859) (lf 1098983323579875366) (lf 67626072694859) (lf 67626072694859)) (node (lf 114852675792886373586534460) (lf 765688909446594572) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 86322065875085) (lf 1080983764853276739) (lf 945864780378947654) (lf 86322065875085)) (node (lf 68723570810925) (lf 119852807913524) (lf 68723570810925) (lf 68723570810925)) (node (lf 1990819) (lf 1098986074036666436) (lf 1990819) (lf 1990819)) (node (lf 3293443) (lf 6789203541226405904404) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1105927) (lf 3440961) (lf 7305757420083579682852) (lf 1105927)) (node (lf 11745419399) (lf 3490021400) (lf 11745419399) (lf 11745419399)) (node (lf 12175256455500754599946) (lf 860264503768612872) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040911023) (lf 7231862342004387381256) (lf 16040911023) (lf 16040911023))) (node (node (lf 5301985295) (lf 3449251) (lf 9002893906963499352106) (lf 5301985295)) (node (lf 32439150206995) (lf 1080949679992438812) (lf 32439150206995) (lf 32439150206995)) (node (lf 51132995625029) (lf 882786897200971796) (lf 51132995625029) (lf 51132995625029)) (node (lf 70926621122617) (lf 8707754990291166740488) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 5838659591) (lf 10939433004) (lf 990893080071340088) (lf 5838659591)) (node (lf 66524279119897) (lf 1135020364117164076) (lf 66524279119897) (lf 66524279119897)) (node (lf 1567320846287716436) (lf 860290894866645042) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 9445872513899808129212) (lf 7305757406889440149516) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 8117414157133615939732) (lf 1080943082922508304) (lf 1062968266563846232) (lf 8117414157133615939732)) (node (lf 516155) (lf 8855301946572114755638) (lf 516155) (lf 516155)) (node (lf 16443547845) (lf 1062960569982378058) (lf 16443547845) (lf 16443547845)) (node (lf 3277077) (lf 8707691946493453205524) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1122313) (lf 3342667) (lf 909817291662245924) (lf 1122313)) (node (lf 32438747504683) (lf 102258474123288) (lf 32438747504683) (lf 32438747504683)) (node (lf 15906463885) (lf 909832137216704520) (lf 15906463885) (lf 15906463885)) (node (lf 7718199347) (lf 7453250292487068925960) (lf 7718199347) (lf 7718199347))) (node (node (lf 9731956873) (lf 3506559) (lf 9002839868166017318962) (lf 9731956873)) (node (lf 31339638579221) (lf 9297996768450533867548) (lf 31339638579221) (lf 31339638579221)) (node (lf 102762974726248130400632852) (lf 860278799299035172) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136905641107641) (lf 1098953083654569992) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 84628054252200188107194376) (lf 981880387217866798) (lf 8117513251714218213436) (lf 84628054252200188107194376)) (node (lf 94905178124558541550600218) (lf 95663149187118) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 778327) (lf 909832140437930040) (lf 778327) (lf 778327)) (node (lf 2105583) (lf 8117513225325939146764) (lf 2105583) (lf 2105583))) (node (node (lf 1319055) (lf 981863889644126224) (lf 1319055) (lf 1319055)) (node (lf 12953526433) (lf 7896134310629814681664) (lf 12953526433) (lf 12953526433)) (node (lf 8121098345) (lf 1062968266563772504) (lf 8121098345) (lf 8121098345)) (node (lf 3408159) (lf 7748524305053594992660) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1597575) (lf 3408175) (lf 747687705076613156) (lf 1597575)) (node (lf 1581217) (lf 864770298930003984) (lf 1581217) (lf 1581217)) (node (lf 118211393151111) (lf 9150566958536455831630) (lf 118211393151111) (lf 118211393151111)) (node (lf 68727060930667) (lf 7231754255613330292744) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 11476787339) (lf 3277149) (lf 8707709970787567370278) (lf 11476787339)) (node (lf 59927477723173) (lf 1116998268757737496) (lf 59927477723173) (lf 59927477723173)) (node (lf 113813011087502) (lf 860288693293219852) (lf 113813011087502) (lf 113813011087502)) (node (lf 112434676557187076642734132) (lf 7453313342881852227592) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 12013756563) (lf 10939170840) (lf 7748479288848530505784) (lf 12013756563)) (node (lf 93091568025198314593337364) (lf 837765192095219756) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48934106603545) (lf 1062954526426628132) (lf 48934106603545) (lf 48934106603545)) (node (lf 9298289549712696230074) (lf 7969732107153134878732) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 18143888187405) (lf 1080966176089964602) (lf 945863680867319876) (lf 18143888187405)) (node (lf 33539064504349) (lf 102260219002932) (lf 33539064504349) (lf 33539064504349)) (node (lf 1892581) (lf 909834889686761540) (lf 1892581) (lf 1892581)) (node (lf 17249018097) (lf 8707601874500905631764) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 4630814725) (lf 3211577) (lf 801730900605157412) (lf 4630814725)) (node (lf 15369281669) (lf 9298275985030361579536) (lf 15369281669) (lf 15369281669)) (node (lf 860229) (lf 9150666044325327929434) (lf 860229) (lf 860229)) (node (lf 16980484325) (lf 7453151213295266594824) (lf 16980484325) (lf 16980484325))) (node (node (lf 86321394720907) (lf 3285391) (lf 8707691958588081111082) (lf 86321394720907)) (node (lf 131403384971407) (lf 1117024657037197336) (lf 131403384971407) (lf 131403384971407)) (node (lf 102158438020456222074355730) (lf 1062954524816015372) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16712130803) (lf 7305793433487435923464) (lf 16712130803) (lf 16712130803))) (node (node (lf 83418980840614172431630340) (lf 1080953531236483100) (lf 8707755016679445807160) (lf 83418980840614172431630340)) (node (lf 9076653869361651925142) (lf 1116992771199516716) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 121510733439179) (lf 882810541734133802) (lf 121510733439179) (lf 121510733439179)) (node (lf 139105067180221) (lf 6936777489418304241676) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 121508719730843) (lf 1135039058432458864) (lf 1098987168515031110) (lf 121508719730843)) (node (lf 106115557187741) (lf 981902372551442484) (lf 106115557187741) (lf 106115557187741)) (node (lf 7852597349) (lf 990900776048754758) (lf 7852597349) (lf 7852597349)) (node (lf 3211529) (lf 7969795161945964691476) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2617434119) (lf 3547567) (lf 8707709969688055742500) (lf 2617434119)) (node (lf 8486322024707295297670) (lf 5637505048) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14698537163) (lf 860277697908342792) (lf 14698537163) (lf 14698537163)) (node (lf 62129856946281) (lf 7969732104954111623176) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13892722831) (lf 3219847) (lf 972870984980430890) (lf 13892722831)) (node (lf 92487031319406406334308386) (lf 783712102706954268) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 46734814781461) (lf 909808494965243924) (lf 46734814781461) (lf 46734814781461)) (node (lf 66527500640313) (lf 909801898499457032) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14429642887) (lf 136350381572140) (lf 1098979471933636664) (lf 14429642887)) (node (lf 11511308769138242387992) (lf 136347495596076) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 1567320846287667228) (lf 909832140035276850) (lf 1567320846287667228) (lf 1567320846287667228)) (node (lf 1056887) (lf 846753702739410956) (lf 1056887) (lf 1056887))) (node (node (lf 270363) (lf 702640710196887568) (lf 1098999263142936668) (lf 270363)) (node (lf 1564859) (lf 1080963973643927606) (lf 1564859) (lf 1564859)) (node (lf 7047274535) (lf 972892974609006674) (lf 7047274535) (lf 7047274535)) (node (lf 3408153) (lf 7969840197942238478356) (lf 3408153) (lf 3408153)))) (node (node (node (lf 9739988966106397196292) (lf 3293521) (lf 9002956954059747770404) (lf 9739988966106397196292)) (node (lf 90068884532266470469812234) (lf 119852807651352) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 15906611341) (lf 972852292678778888) (lf 15906611341) (lf 15906611341)) (node (lf 16443662515) (lf 765686710423339016) (lf 16443662515) (lf 16443662515))) (node (node (lf 10805715081) (lf 734172510832263184) (lf 846774593460338738) (lf 10805715081)) (node (lf 64325524299827) (lf 927827290783072284) (lf 64325524299827) (lf 64325524299827)) (node (lf 103367511432038939215151126) (lf 860290893927120932) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9445854497302812229816) (lf 6789068428839538032652) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 6107144219) (lf 102265520603188) (lf 9002983988851651575868) (lf 6107144219)) (node (lf 103916399583387) (lf 864786791604420654) (lf 103916399583387) (lf 103916399583387)) (node (lf 17248755873) (lf 1062954527768805432) (lf 17248755873) (lf 17248755873)) (node (lf 2056383) (lf 8707836057283482812428) (lf 2056383) (lf 2056383))) (node (node (lf 1564827) (lf 819734300642934800) (lf 1564827) (lf 1564827)) (node (lf 581699) (lf 981890277923520576) (lf 581699) (lf 581699)) (node (lf 7315742795) (lf 120953259155548) (lf 7315742795) (lf 7315742795)) (node (lf 3178789) (lf 909808495569223700) (lf 3178789) (lf 3178789)))))))
set_option maxRecDepth 524288 in
private def p33304 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2e665cc92908ca7195c32985b8a523089c046827ea51f1e942c4528da51a469c21d918ea51b111c21891b8a5172dac58980af146d2e6690b87c294eb2a1c53a928b17220d645cc528b869a0d445d54a75950e2a0c53a834f14f14a263bd87730e054a1e3c68730a50b00e49405283844e025413f527d845649f2940c5c7081d21964518864a4ff042c01d831909c248b4914813e8fb3228c3ec527d8096090293dc5d10e961a9a93cc74d0d511f6e42887daa4ef15bc2c352759dc63bcc26e8ec4a4e749cc27984db1dd149ce77184e11de549c62d085a30e3d49be09c81aea4db037c250526b87ba1e9c10f83faa4d31e9c2c352678c8e0f6c06782ac9183238c47288c0a4cb1e3c1f5525d811a03ca928c5c50e4e18ba922c70f0f2e1e1a91dc7a7247548fe04a827c904f2374413523b843e162291ac0df02010cae1ec832a903b23c440e515383f2081408047eb91ca1faa387c7110e1e16e28a3c7130ad61d5a3adc0e90eb5450e024921b005144e6386818506e944be3258786a1730f7c38e8786a1331a2409182ec83bb19e42dc86c10d55076e0ed81f303b91ed62ce87b50c5d203e18284f502120502405c5c304751efe40087ab91be1efa382c315053e08f2012c02522a11c0602481cb0285177638287750e010096012844d1d45166e8f8862d0b33495440140f3805a03bc05b4025a48a45542d385a50b46167c6bc80f30032008404380250b2616542cd866d0cde451c8789237225e176c2e9904b22a648d42cc9143014e027485c8f4d006e48fc3ff87ab1016203c13f826706d64264178832304a6018c89c84270a1e14341a0459981e648dc89785d322a6176c8259235248a4554012866d228e16642ca8087004216ec2d285a3099a14cc330845b242618aa012c02522a6174c92142398e9e0f32012c0252476412a012c61d01e6491411985dd004a08e28a7c59d0f6b22d446e88a6804b17fc0124239a2864994079809d1e9a00dc05390b90c0248d411180190b7616942cf85df23e21ffc3d588a70b3a0ffc89c8463084903ce92291550b76169c2d2925104da412c111925d087e44bc2e9804722a600a40798fd10076499c13390990bbe08e43ff88050f561ed445388cb0f66453c93484010bfe1672933c66d0cde451c09190f08f671c94279869c81e749442d385a5248a4554136904b24ba10fc89780470052040c2e99153044616ec2d0811721e219bc07987ff0f56209c171836b24ce42e414787b3056242623d9d24522aa4944136904b24ba169c2d2843f225e011c014811721e2088c33785bb0ba6454c07987ff0f5604648a387b309b2453c45384030bbe16742ff926988da450a933c26d2096088c922915524a2169c2d2925d087e44bc0238029022e43c433785bb0ba6454c07987ff0f5604648a388a7080618042ce85df24cb099c84c40f3844635e445b8f4d046e0a7c0799120916f088c01b82a104791ece40188050f661ed445b88cb0d3a1c948a7847b08da3d348a1926385424986330925f8bfe18aa92ec5a70b4a0c641818fd121e2010c08b8028a4b7088c18a829104794966300829b0c5503ce92981cb243603cc065525786fe081a92ac8d1116d494e0e380f90195492e0e381bd040d08e6112924522aa16ec2d385a10bb6174c8259153047208ec14a829f0606492c85c525180d210d489c524f8e4e1a72926c19b0289492e146912106f243c2924c8b50c551ee643287b9248f201c8f852458bae490e91b912ea4831ed4465869ca47f16ec8f8523d8d9e058419f523b8bb610fc89752398cc218aa91bc43f22a100962e991530bb6412c91a91510b76167c04384010cc20094315921308b148d614a82a12172026c7a64025804a0064246848f084a44e2919c5cb007a13d420752318d0e1c74177522f89c2042c0a0522d8b9a0c6411e522b8d9e058428a5229900a1f5e45f87d690db21b446e87c2a44f05d4912c6e924471f9445288d8829b1c4c2a34147829a004c0a346318136032a316c6310b1a18b2910d21b0285487e2ff862ea43b026c158828aa437045408982068eb7196425044a58cb212923acc7590ee61d6a8fdc23123f54846908880ea433237443648698f5621a290bc8dd101d22c6010814a910f1ed444347af8f5e22c2416c7b51059485643888d1110920a62028412901b203446f8828a42721b4908c8dd1169483e46f880ca41b045c0a548758f7221d2408c80d11be2042905c8dd101520ae415881391a2204a904c22b0481481e08c814a8fa7231c3e9520582b6057c014520382ba056401452018e2647fe0c68546a3fb117c2504bd9908623c447043ed87aa0fb2548c11705d91abe0408083005103c605780f08d531abc2d186a8950f2a445ec835706962a1a5ecca9117b20d2454f4a9186aa0d1c1a98a90857708b415d8286a3f7045c33f82ec838b06ec0e28206a3f307dc0fe81d8a3eb47d48b291f78892459a8fac441087e3ae28f8c223047147be11685ab05ce097a8f6d1ef23e247b28f9cf3f1e2e0c0c7b151f1a3e2418417a9102a3df47bc18582f3060e410a8f8c2f9061e40e28f6d1ed23df47bc17f8315206d47be82982fb21ed47b682290ed060644a28f5d1250cc2449a8f4c06b00de081a8f3c049029547968f291e7005a00c477d51e7a3ca38bc01b8e12a3cb00bc01a803b1c29) (ReplayFast.packedGroup 6 0x4c6e3d487ff04794bf61d992fca63305f498bc70b06ed4c563d28586a627183c14453098bae20a24c2c98526124c463d29276a6071e3c5ddc3ed0e66261e4658854930b4c2410c8bc5130e26142b785870eee1de43cd87a71776282c06383c90316075498184a717694c0e93680df246a118c90d86ae97774c242b782190b0e1e9c5d5879b17921dcc3c48bc5072612ac1098bb525b621545dd88cb16660f24311930317861c242a787328ae31e6c2b85309a6222f1498482cd14161e6c31e912f09522ed2988d309095a282c987c79b0ada4b9a986c3eb250205d2985d20306814c261e8930785920b2c50584ad1789152e38e854aa60b114c243530388be065c2a447f78fd61fda980c7f311d91c360c2870d06ed3cd679a82a121c14bfe0a98174a5fb1e3c1f64571843215c42c35277843249da97dc54d0ac22f0c5dd817f0e1214ec0d784e10e614be60c68548a5ef17bc21352f583fa0402979c17f0aa64bc6384853ca5df214447552ed8b924bae15088b725d3166431752e7843a161a972c46301514b8e22f92e1832e1c742a452df826606ba3f3c16f0fce226a96ec20d25b71e541f652b58c860ab2959c0df23f94a763f587dea5031f9442d527f896614ea932c5551775497632482aea4b71c2429d5253818e075291fc06500ce081a916c54d0b0d48760f888aea25f193c33448f982461a2417748f7801e006c0a548f58e62171439948f3a5864aca3d9c5c50f6503c610580f091e31c4489748e5845a4ad2471c3db2539237e1ea926491bb088c93f48d787fa4a02468c607247d231e14d925c914b00ec91648a38b9a496a405c223101522660209252901f00f4407485f845e487216ec22905b908d6111823487df0f541f742ad87b60ab213fc22704fd09f6113827c88bb100422e4253844a094a127c225049d09461128250849b089412642af87b60aba22cc40108b10dce1eb83728477088c11d4237844608da11ec22304790b8e11482e285bf08a416f43eb87aa0faa1f4c3d507d10f9e1ea83e6881f0ff420744bb880612ea20dc3ff083512de20184b6897f100c25f44b9880612e229ec5750a7914e62ba853890bb217c42e484d90be213241ec85f10791f9e42f87e683e322940f847f1914a1fc243cc8a510f1214645288988fcb22943f2400d90a20032404c85110111f3642887cc905f214441747b791461eda450c8a3114121fe451887e8f97228c3e548c5918e2312435c8c710d5208e46388229037231c40d488b91ae222a41ac8d71069224646b889091972394471489591ca2252422c8e5108920ce47288329033239440c48ab91e222aa3ddc8f10f752236478888c908723c4421483791e220da45fc8bf1195227e45f889e909f22fc4274841917e210244ec8d1113921c646888708f8f23443e3487d91be21f241fc8df107d229e46e88a68f5323743d4488191ba22023b8c8f50ee123be47c8770915f23dc3b848ad91e61dc2455c8ef0ee11676455859c915322a42ce48a7914e16723fec8af0b391fee456859c83e31ff40f847f98ff607c23fac7f903e11eee3fa81f0801b1eec00647b78f6e00323d8c7b100191eb63d6800c8f531ea4006470584461714382437587ae0dd21bbc3d706ed14ee2ba853a89ff15dc27f44fd8aee13f2280c5770a0112562bc849488af100422b445b8802116a22ac40108a912f620184bca59f08bc967507987be41e2209c40508254a861ee92a0a55b08bc95652a387be4a8a94dc0c725354aa620592a8a507181c941523387fa48ca45bc5c9116d48c61189230a2730f5c89c52018ad64802160c3e305810a1e1178286851708bc1454289845e0a22235c40908d52a461188a90867b0f8419e434187c20d021a1c3e10685131e20584c687230f7c1c8438b87be0e2a1c4c3df0711097e116825e851b08bc14642bb813e0aea174c23105d10bb611882ec8993102c2644427880e109a19dc3e106750cfe1f0833e85e308c417842eb84620baa177c23105dd0a3e117828e8853101c2144425880e1092210c4070841108e2038422899b102c26643fb87ba0fea8fec64f23f94b1e20392c6a52b08bc94a50998462426291ec3e124794b660998bbaa5af073c0a347e191ae1f823fbc7f703e14b562d586a691272294449483b91ae20ea969c06b040d4b460c581d2a59f0acc04f828aa59b1f6446652cb8bda1bf2964c6330c7216e2963c0730bde10a2962c0e501c200a2961d2c309a613b42748feaa5874b0c27084dd1fd94b0e80184f523354b06389856b0ea9132e20584caa57f08341cc817d035d4af6270919ca33f13d4270919e8fe7217c3f952bb835e0a8c0d650798e2a0e2a834d07920ca3e5426d90688827011c20952b98c9a192c2dc48d591ae235295bd2b72572069c0d48e12a57339140d18e26a56f38e470e81a51d6d4ad61588288a5673fd48d584d523454ac680a91af09be4732957c7750ef61d42265c6890246132a956c4090c3216e2955c0490c610e361ef838ca553046426652a78bda17a43c342e184520b82952c40b0232132a951c715071941e683c8f9709ae3e6a83cc4f109be41e2897c799225d4a863ce83faa53f102c265529d819e0aba94dc215078615cc94b438f87be0e3a94cc3df0e2a0e3a94bc18b03b14a5630c80a705194a4e3c586910e61090611585d90481)) (q (ReplayFast.packedGroup 6 0x224e44988aea8431804453541f8fb20502a0ec60708b1506e018802f198d50663d487ff0475505e2e69415860608ea3dfc7bf23e1504e2bc80d703e150464e4834f1399503e2e68e0a8f6f1edc403540d87c20f8ca05c5ef00e6097aa04c5a90032097aa03c5c9047a166490f5405901208eaa01c62b117a202411b54018ffe201c40192190f96495422c80b7095618aa9ffc08f27fb201c3e580baa7f7140c9fcc069084d4fde04780f2a7eb0e641d98bf2a7e71d3c9f8c1d107994fbe0e883df07ba4fb63a683cc8d2f201445f8696a7d719f435253e987be0f849f3c1230d120bc29e6c35115414b3611a8d37a7ae02da415c001000609fc41582e297af302c1a88bd69a6b0f7c1f193c49a5f014c696c5db105134ae5a5834d167d34a61ef83e32625349e1a7834d19ef04fc966869a9997072c1e34c998bb649f2631cd27199632646968d291a5e33dc1ef83dd04da09ac6318d2b02d229e453b839714ad32666938c991a5e33dc1ef877903f207fc1f0878307ba4f1c69a826b1a560f1c53a81d50e9a1bf269ac77f07be1de41ee927d078e17640e8875099330f7c1ee8d35079234d46978cf727be326466583df03f207fc1ee8d2d03a6068c9e48d2987be0f846944d35999634bc67b83df07c24f346968d351a530c5c17e8d371a524f9633f82ea9a6b34bc67b93df1932332c9e68d2d034607e40ff81d307ba34d457253cda7be0f7c0fc81ff07ba4f3269acd2f19ee4f7c1ef81f903fe34b469a81d315c60e5c56353df8baa49f269ac3df07320ebc5944d279a5e33dc0278d27268e34d2693cd2727be34dc1f083df1eba34a43bf877907ba18749f28d2d0ea60bfc3938bad15da0e645d153e59a4e4f861ef83dd078d349e9ef83e107be3d746948d2f19ee013c3bf877907c60f7490485a10baa0a2469a8d2727c2073c3a883c8a7c74cb405d53e18c3a34dc3bf83df0ef234b43a982ff0e4e0db45d153df9a5e33dc9eec04f04814f6e04680baa7b30db43009290a7af1f1c40153d587c20f749e9c6f706d14f460e691e6a79f19f43a486aca79b1d3c0ea83c6a797074c0d193c995ca2b8c1cd8aeca78f0f7c1ee83c8a78b026c1434d338da60da2697cd2f1a6609c46314d33889a34ca9e1d22904754f069dc8272a77f19a49dec3e307ba0b3a952c50325494eee02193b782320522697d3b7046634cc139843f1a5e4ee62eb8412a76f0f841ee8d2b14ea4ed63bc87830df94ece11e869b117e20129d8c74b07914ebe33e92a8a75b0eb446f53ab87ae1c2c45544c5898a1462993c687264d4ea63858732a74f00ec11a53a58f4a4b9a9d1c6b70a421b82050c0a1012e12129d0c0c7042a07629cfc1970e3a151a9cec7a10dfd4e6e3d09392a6831e6c9a0539982fa1c2c1ba5397843e49a29cac6cd06854e4e10c8584a72308742c45319877609dc98c538f9076211a9c6c8090ff94e2e3929180a287026c1179142a7134e248ae86dd23c54e2636c86df22c14e1e0b085188243048408e8206a70b486c9c1c04302894e0610883ad0f1e0d4c1f5537f87be062c103537d83160e3a514ca29095212b46114a299476129c514537b8036007400f8019042a031c35780db02014de603e9334a6ef09541605345851619449a253758cb203a425152e581c64b92386c39704ee1c329b9c0c308c6120a9b8c1c324354dbe7ae91eca6db01440a4536b86ee0fb49b4c84510a94a6604d88598c1e0a2a40dc3c32531205e13b8397054a205c40d881d10b20ab43b083eca6cf19fc355526f82fe1544937536583fa4b3c1c753638082032a9b0c5d10d4d4d7e02d8252a6bb01f40ba535b8c2e0a329acc131041206ba9abc7090e654d5617792310d12151a9a9c77b0d921b3c9528546a69b010c042530782b20cea94ec2d32271499616983749ebb045c1744bc982c2145a5d5c27724ce2eac1bb446788ce06542a44bc388be2f0a5e2d29d03552f0e3b987770a9207f42504bb5a60206c25d5c845103d2e863f087f496f34c043984a838092032a4c2ca8316f22614505c219262926165e284ad14162a0c10a8b79130a4b9c063877903b647e490d934d02012de62b78a829667010c91f802895d745fc7ef84f522c92a0e575930717563d74541821d0b0e1e6c5e483b30f4a2f143c4820d24ca0b145998b790c462eec5759307175608347ae8a83043a161c3cd8bc925fa214c40e8773130a1c2c3848ba117864b8c0cb8bb5071e035c13a9324a6a31f8442b83ee9ebb15b47ae53458c32128297dc5eb084d3d7657593071756083497d8bc895072a0c7ae8a0b130a12b45e292d98f3218f49a24f5d8ada2a0e5e4935115d64c1c5d5820d25fa216c3f883b3150649947ae80ab25b206d27aeca0b130a3d740578b32a6a32bac9838bab041a4bee97e88551196216c3f888510f1e0ecc97d534f8c7a19a29a6c04302914d2e0c6856503b14d262d085af0d554d1e2ea9208a68b1d5c9a1c77d0cd14d062b68586a67f1e9c10f933d88fe161a29cc4b30a714cee1f681b126731fc442d4187830e0624357531782fa4c5a99bc187031200a298bc3a7262d4cd60a88174a66706340ec529983164a62998c5d70d554cbe05d862f265b1f3445e532b8f361c543ab53298d8e1e1a993c6830f0d4c9632482aca647085c94b5321809e482298fc8750ff54c7638985630ead) (ReplayFast.packedGroup 6 0xfc1fe8225048a506259dc3df07c20f8c5e68b7d04ee2cea6a1c3df07ba4ec46b64b919722173c01f8d5f19ba0c040848d431baa0a544074d438b9e00fc1ef83dd0e96350a5c8cc4b08ee33bc6b685cf007e0c0411d83fd1721350e1e6819b19f34f0c0a0435d82220d72669c5cf007e47c2625c2950f712e466bf87fe8f73173c01f87b9081d23460e893ec901f51d411e435d8cee12f20b2cbcb16b6203c6ab8d8319a6328401f85cf060208ec40388651a86365446b81651a6a34ea0b2ccd31a86365401f85cf1aae0c0411d880324aa0a54300862f0e42180414a84f51b2e13ac6c5803f0b9e0c0411d880324aa201442087ff2432485c40483fd1896318c11283d307c20f7435486d30dee33e46c88d711b0e177c192809511a24a0c90f87fd17220d74155836f06e211643c7867104220594a0988ae9a8700fc2e78d5719a60c0411d87ff07fa517469d8d7f09be13c427a8d891b1a350c6cb4de78e9237662e886ac9aff318c11283df07c20f8c5c98b9f16ee0b6ca344cf989e211d46c6480f97962d6c0fc81ff19f2328c64e8c9303a600fc2e782fb19f608f43ff880710121f644074d619966110c65d4d4598c608941ef83e31a89203e08483fd18c6507c1928c9f101e35fc1b68d61193535fe1ef8b9f026629da6b0cc63044a0f7c1f183dd05b60e645ba8d45848e09143fe87a90bf6021c147480f87c20f74573880f09d6330c9e98cb29a470f7c1ee8b2916560e645634cfb85220a7c64d8d29197d33e65e58b5b19f633e41488d2299f32d6c6ad82fb07be34d467c8d3e9a4734d469f4d0b887e35a267ecd35087e353267dc3df19f6342c66782fb173e0db467e4d0b87be0f741898b9f174e0e5c5974cfb99f6333c27a8d6f09be358433e84f11ace0c4c2e7803f0476200c40092550f5e342c1488d230e421d246b68d398c0218ba691cc630d521ab436985d11ad235b4687c5df0cc217e2685cd351a7133ee63183df07c20f7417d8cfb19fa137c27a84f109d6342c1928d229a1735142e7803f07be0f746878d0b053e17fc11e880324aa18bc5948d7787362caa6a2d45d1aa635146a48d438ba24f3a685ce0f1afe379c6fa8d510cfa1bdc685942a9a1f343ca12942b1bb2372c6bb85a10b5e1bdc3554d0f9a9211d46a14d0b8b421aaa683c6f70d5133f669a8ccc99f70bec1ef829119f30db459448db90ba236a5e5cb5b1a062f2c67e8d1b04e2111c62f47b598c608943bf877907c20f8c34687270ea62dec3da82471735331e29a8bb6979f066c1e34bcb992e341c5e58d0f07be0f745e78cc709e2342a5e7c3df07ba072c1e64bcb9a1e33ec631832507be0f841ee8cff1a6a33e41b68bcb179e0ec459b4d0f99f6343c67f82f318c60c941ef83e107ba348e5c78b91072e2c9a68bc049240d343e6918d0f07be0f749f88d1703a20f1a9f8c4f1198e01249f84d2389ba135c691874d1a2d52161ef83dd079951f62d09432a83f0f7c1f083dd171e2e441cc8ae0a7e3072c9034d1f82324f42542c36d1509341e67d8c63064a325c68385c70b96347c691945d19f20f7c1ee93f106da4ec467f53f187be0f845e64d0799f6318c1928c9707c2341c6638b9307be0f741798ccb19fd341e67d8c97021200f417b941f1a0e04fc3eb8863081d341e64b816918be01049f880691a0d5186127859305c12d6ea30947d290a2d6c64b541f81f6110462f53f182d2021462f5201874e2fa2685d3f11a2d2d6e9f483df07c20f8c1ee82e91eba0bac08180210b5e19fc1478cf9283e0f246878d03198e137c3bf83df0ef20f8c1ee83c703a2480468b875108ee342c29a8bef170609dc5ad541f9a46343c6818cc703f207fc67f8317290e507c68f847f1a2e075c39481a715d9521e3bf87790ea611fc3aa548587be0f8417482eb0026168c904541f89ea00f41ef83dd062e1c9c9278ba3175a23341cc941ea907482c12854819b22111c636547f8882321aa3ed47d0b7e172c6d7547da8fe1704a3e547f85a250b2a30c233288651bca33946119d651f418c803f0476201c4329232a8fb51c4705547b8c0218aaa3cc03f061a51de11d9475900e2194207547386a20d645e9547187be0f849f2546fa8c236baa36c05b02d201faa35c3192859493e270866d249d51a6123827b114d519e1f083df1eb95016a0288cea8570f7c1f1942aa8cb1b6c34d546398c6090c03b8272a8c310fc651844d18de010407d84351b36517e0348084a8bb0f7c1f1860f2855516e404880aa8b30a848f854558a6a116aa13c5990c5531ce31594271179318ea2a843528aa318c133940d089a31caa2bcca3052634faa2acc6304ce321c631940d086e3702a29c6010bfe3534a128dd0a77f1e143bc93bea8a3326ca128caaa89f4f6440a87cb27b5506e01d941b18b5513633e929ea80f1caca03544b869a27baa24c5af051d367e046808f1a7e50946cf5447861e08eaa22c35106b22ce2a04c28928120a1aa21d4430b86170468154439b5e173c68d47f590761fd2a20c1cf079950fe0e78144a87b1ebc2fc543b82221ea2a1cd22302e150de2e887490d4950d636d8984a86716bc3534d079a0e346aa18c00f00360522683c42f1a0d50be17582e90b56006c12f542d87be0f846db93e51ab550ae04d828ea853023405b5427901247c2a12c3df07c6508e30c80a7051d))) (q (q (ReplayFast.packedGroup 6 0x72c1e8549f85da0e42a4ec353293705c494083eaa9330b343205497804200440a25495852e524e0d480baa9231a4c61a548f8cc230d2a46c62d0b3222daa45c2cf04ca0b02a44c5d10e964c92a43d219195551de33b832505c151a62ed9320a8c7183c14644b5891e115a20cc4b508321ea2a30c60f0c81517601b91f0a8b7170ca2ac0370479514629a835ca85719fc08b82ee96eb173c5ba541f808a4822456c6e111aa22b23d8c7b110e232aa02ec05d0f5150662ff8885110e21c4431845b0002235aa09c5ff0a6a1152a00c5ab05d94fce053861908d54fc633f82eea7df006406553ed930e1cba9e7c5d924f94f0e1bc83c8a7630064235538786f20f1a99dc11702914c9633f86aca5ef035c99252f58f2a0fa2923c9870e61483e18c823aa3fb17549904e0f80d2108a701c6b702a61e4c1ac83ef10ae1f8444888d502ea3756280843b0dd136ae38e8197071d2eee3c78709177519d633a870b05c5369e03992f69b371e7c3814d9782424a7a6c6c1f325e936263d092e69b0f0dac1464d7f80c609426bdc08f28a935be15088a49adb21141ba4d6785263a026b0cd6106060c147174d619c6a0c647284d5f8b2a12f23ebc08f0bfe50023e4c7d70f91355e1778d538b5e0a326a4c7cb248d350e1bc92949a1722043ea459b8e4a166a67ec7810cd133ee1f883c899d30c5414e823c99c3170c8f84cdd8f4a19a2666c3191015331e21a8ed885b70b6c17140b380f202ca661c0ef017932de04780b6995f0de41774cab811e17fc22c4ca7a8b6222264fc60105364a4264ec5df26bd1eb690787ac992710dc8384bcd8cda042c11182a1063222943ff8805110222fc5e5c4bb0d3613e4369853096fb1b3c9c34b75807e08f259dc0370062387a416c11105f60b8c16d823c905720ac2c782370ffe485c4138b3a90570b7c415882d100a08d24b3cc9d12ce0bd45ba8c9e92cf259c6508b91196e173c01f8c63179651445e68caf0cfa2df42718cb327aa4a9464f8ca7064a1794031823b04a6483c4004b7d87be0f845c98b9f05b22df25e6c4d702222df25e5ccb70efe07fc2298549275e32bc26b8cc697230f7c1ee81cf27d9259e4b38b75a7aa35824b3ccfb007e173c11e87ff242e209c4b38b7528a248649058c63193e0c945c882e10b2a164c335867704a632bc00292a90a66116a5c8cc63000e094c2ef8cba96eb318c1b6928319562cec1928c9f27aa32cc27184d1196e32bc5b9c67d0a7e4aa259dc2df05ba1654005827e92cf00fc2e78cfb101d255601f85cf081d23462e7803f047520363c983eb04f3236c372416b87be0f749f9416587be0f749d8405797962d6c0b2816b1ab6328c66a803b060204244688da704f2015c3ff94430475015e631820507c60f74905882705c2164c335867704a6368c02b805b00c631bc6858d9a8c531734337823b05c20b6e41387fe849f0b6c3ff823b0b1e162c170880d049d0b6e905882728c109e65e58b3b1b4e328c69a8d3f16b6356c180803b189a318c11283df07a60f8c1ee8325065235cc13c86291b6e1bdc4b38b7316ea1aa44c2837105b61d2c3c98db30dca172430088d3047622ac3ff85e1114d18a669a8d3f09e636ac0e884f31b560f7c1f183dd079a1d3c6d98295158a04cc52a427996b6356c63183251ae6328c69a8d3f02122f2c180803b072608941ef83dd048a4f546db85cd0cde13cc11d8dab0ffe200c0e8882724aa0f3417187210e9e0dbc13c827704f636cc3d48629125e33344aa4b3b96b6356c1808ca316762d6c6ad830107c62dda468cca316b6356c66a830107c623445bb8b3b9a6a34fc1ef8bcd173d234666a83df07ba13b42738db711a236aa0b5c16517962d6c63183e1007e173c59d8c9d19260c040848b911936330c64f832504761ffc905882705c2164c335867704a632bc02b8063194e337465984eb02d62a2a66ec3df07c6140c213929f0b5200841474cc399ba13c427584f5196e32cc6678cc299bb2d6c64e8b911936042418085cf007e0ff41ef83e107c62e4c5cf8b7705b608ec3ff88091a892e46084830117222df266cd2fd19a31eec4294b7d98c60f7c1f083e317262e7c5be8b769723042418085cf007e137c27884eb09ea32bc65b8cb3198619f45c88c9f199f1bdc93c4b9198c60c9411d87ff2416209c90c82e105ba16542c9824f04a609e402b8063194e140c21184c7091a14cc29f845d19552cee1ef83dd16762e4466784f109ea359c4688d6e97232cec5c88cd119b213c46754cd996762e446688ceb1bfa13d49f78e0a99a3318c2ef8cfd19a233a466c93ef19e533662e7803f07fa318c112866f060608ec3ff88a70c0e11d466e4cd198c6177c2e7803f040a0f8c1ee84ef09ae138c6798ce119ca19f49ea8cd1064a0bd411d87ff2416094ca31805700c6316c66c8d0b81f6140c21182cf23fa131a67ec5cf007e0f841ee830109e213ac27a823b0ffe482c9f081d11c0637b49e98c630bbe35eca3183251906094c020805701f60212677c20d26753336106879526752e4669a83df07ba333427884f51a9223446a94b3b99fa342c59d8b911897173c01f947696fb09e45be4b9186060c046794b3b8b9e00fc1ef83dd17222cec20788671012334c14a83c90e9633ba5e6c277165d2cee04a8c6307c6312c6a1830102122cec5bb8b7d8b9e) (ReplayFast.packedGroup 6 0xa2a13cc35927021a4413c530182fe4c049ab55bb8c121902adcc22d04620cf2aa7c613294d05c6aa78170a9a71954a6955b795ae0ecc5b74a618f161a3c3724a5f94be147453055b58ade4b9aad9c785244156c61a99444a4470ee45664b5fa4465362293c52714ca14a45af45278a5a149c52f544584225112a4dc1350d26566aa22c1310756526a0afc5150a26057c2124d2ba88a34aa205c23108161a242dc491b9232246c2dc496192be25842dc55af862e4212ad6c305207956ae838843120d556a605c8a5714be04e452046eb8cfa1aaa373c6eb0ebe1b9aad3c68f0e61539e28b94e70a25569604f828a95bb04d40998adca6034c040d755a38d2a2612ac7c8d511961a44ac755a190760caaacfd59f06b20d5452b559f94b60d5c59554e5a9ca46cc21a9196ab3b06342b48548a5f315ac97c559ba8721b92accc3790511565e0b08342ab2b087c9a055938e9e4e5aac5d5932b162ba2ac9c13102662ee2ac5c135161102e6ac580b9158d562e0988133165d55e61b186fcaa6f2b840998b92a9c35384abc958b211935866b09536ab23406421f8ff4ab1f1cbc3b286e4ab1b01a424f558b860a0c6481f5589885641aaac3c3c105dd56160988b0aab0707cc2a344ff896613faac0c52d0a5230ca5f2c359069a2f92a73c15b09993fe67f68ff9085e403a0c4c0210312539aabfc1fb068555f60a894fa978b04c45e2557b8d6e1402abcd4e11f392f161048bc502e155de2b18548a0c7111c21d9062aaeb486c0b14ba1974205c2ab9c11f040d55be06f956eaae30d4c1a68b26aadf026404e94db2a62127aab6c72b0e4e456aab5c44d219555a60ba92230dc9559e0b08340aacb14bc381556388823bd2a41d4830ffd558600d8084aabf00c401b8e2aaabb149c34786ea976728242548bb2aab73bd48d88431237935fe2f28d7eaab307d42c449f3895a129c4f95113a01e0c04889552f823e54baaabc89510a9555601b8d492851554e01b8d4900012ed60bf8bb526ad0b6e33782da82db04c40b64d618466358472583011d2d05de0bb8e46836706cc0ef81b4aaa300ec8f8417786023a520b9c17703c205caaa7c1e7035d553618c84f5101d552e0c786aeaa9307441e855478f264c325cbd547130a2e5c1a88a80aa8f551c1ab834b151d551e5f28349157d302e54e8357181555168458e65088e41b2556c5210a4e2ab2aa1d15d1d52111c89a530d84224c32aa0c3051f19549604c9524aa7f0744240553d8ace1d42a9dd53b089610f472b553b9cbe11048335539832e0e42912c6b9244a4de2a9bcd611ccd54d61f5953391b61ba2a48c69129213b6676c8ef7085e3b2aa98c0710a16109aa97c37b05dd54ae3be87772a5554b67f894df203154ae2b68750aa531e2c34886e4aa4f1ae40a8921ca7df003c9f75525837a032aa8cc0112a31548e1a78a58aa4300bc72b4417882e14028cac43b088e4652a8fc6db23b554765978b610d222d7aa8dc021019502f612a8340817304d45684001817a000405c42bd857a196a5a1d51b075a0e545a1551b96820e845a65519803202125b8c6950d262dc2a8bc32f2a2b046c176551380d21092a88c66f2a1f0424171550d8282002c05d550b81460a2a3dfc0310f7d500e2e49402905b19dc416544f8546513aa32c5bf28c9259e5ad89668abb135c2ae52638b92498aa4ac08d2929380e2908e02a49f0c5c9274629860618a2661c02d198548e62de9238a6f3083c9bc480f8b9e203aa84c0fb26c5516601b9458a97300eca5c54b58ba252d26b7c2231add541e01c840ea4c316f493053d985324f6213ec29b04f953a60ae94e8a83700c46704b3b807e2cea262c6c709894e661d39398a69708cca0d52fd841a4bf2942c219269549a61fe92848437086c93448a584462292a82c435087e418aa81c231045e54061e483d103160e42a7fc5cf09e2203a13ec08d0c0209f2059c401011e02cc3d454fd809e50fa5e4c6cf179153ee35c832aa9f308642c154f7861a0c4473351b7a36e113421a8ecea36f46dc21b8ee4a9eb01c4211528da51a3b442158ec2a9e707ec0fa81d4a9e3184423554ef8ad21332a76c5e7084953ae0368206a9d3096c1a0449581ae192424a54e782920752a6fc4ef09ea404a76ad4df29ce3b5421a8ec6a9cf539ca6fc44129bd539e76a8ebea9cb10ac21f91bea9c7042467c54e1a9c2446418c8fc0a9c30c0c1809018a9bf113421b91929dab10fc2158ed49057318c6be8d4d1ad20a441b6832510551efe3df807e92cf259c65154dda64e0bbaa6dc0df040d53661088170a8a3083410982111385157629a94510aba535e44e88849617294409a8b0a94f3535c53c8ba702622a6253cc139026629e2a6bca4b15ca04d457c54d585a60c7aa69c6510b7153462b0845f299f2f0c2c381f303ee15243be84a0a99b087c3d38584901f00fc40754cb81360a32a64c7970df5531e10a80c72469531610b83faa98719bc17054c18cfe1a9a67cc03b19f152fe0e592aaa97b0de4a1554bb8ba2183ca5a54b9861a08ea93dc5d124f61d2c2d78640a96f0de41e74d5f8a6a357c6bd54b58e961902a59c1cb150552c601d920ea95f138434d4d87904e08a445382e30bf6361aa56c1cb028d52ae92a8626a95301240a454a781360a2aa52c60f10bd528e0268828a843089c2de9420a943)) (q (ReplayFast.packedGroup 6 0x129c50156938eb65a4694a82c080db01b4211568f87420eb45f4568da72e0b3ab45c21307d93ebe7f982951f5d48a601d823b245204eaa19c5d128661902b3fd67f09395a2633e84c6a3a347448d956878ade53e2ae4c5ad2b915a162cf85a90c815a0e14c905cad031084b3fc42700da12826bbcb291aee2cd2a99d53307dd584610583bb015e2ed26b6c60b0c8107860f081df1ad94dae42b88531076210cb08832a83d309941a141e3872e09dc3ca86472cfe0ab40f181e926d559fe40f881d108a214c1bb81df25b559f63d08588acf7088c02d96798f6e08d2b3bc4072ced58b6b169133085644f2a36c02f28d9493e2e2924e857b184c15e45c18b9e1702b02c20f2c0955de3899576aafb0d44abe55678062202aa2cc5c928b14be638992f8898b1b3cab3415b82b613123dac5c50f6902ce01680b2979b13845e64d27868e349a20cc3ff083159de2f385b8a04b0a8481252cd806e4b327b0cf111ec13cc679882a1053640a2798cf31052a3c62788cf112ced590e84596431f0d3c461518299053e3c42b3bd6671e2e0a5479756678542599ab3ad17b087e4592b39c06929d959c647992c309d61344805566fa0ba3d7c14990caacdb010cad9566b885610fc8b756658ba6104ab30d28107cd3d9e2708f66a0ff41fcb3051d1a3a2137c80c507f85220a747984f979f2e41fc7d04f9789ba13d47cb4f35834a050400580b496b33cd4b3242bd8bd20af252fca5f0a4614a45ac5669a1a60a5483550bfa0a23d4414990beaccf0a6c1519026ac8b599cb224f359e6a40bc14d8f1eaccf0a6c1508e4eaccb43847bf8293210545462269150acc738842178e28abe7111c21891be9c070844701541d812a507226ac4d509ce4732802c4ed09ca134c8024815abe62052b30d029052e3c62b2fc2911c2d597627784d71dd1596e14b8e4eacb302340d280b4acaf3f247ec84dd1f9d595623d8756aca7170c8f1565189be33e22e0c5c70b82422ab27c5c30b92173c8d8514dac9e13d426f914cac9f44dc270912ca833506471d8e4109ba392aa0cd41909ea137c77454199d961384760507f89be41fa1aed41906b95936336869ca0cb41947ca84e120dd1efe02d87beac630e64b18564b9fe211047235621ac4239cc21f8e7eac431134b105649ac923ae421f8eacac931134b23c44122cd591670b82951c292a261a78a88ac870a4c8734d679c56359c7324f35852a3cd2b20d1d7089a3bb2b1fd06d21aa0a448b4563d852245f2969c23125a558063449600a59b023414992ccac7700ec71d56398b9208eab1bc5cf2aa958d675d9187088e45a2b19ce6f052a394a695cd2b14b558c60be8cee97a30d445e855239a56548c532562fa2ba0a84827562d887e10d4895562b9ebe0a8482e4f619ec24334149905eac1b1e4cb0683eeac530874080415f8f02179c0af95e69fdf401426e8feeac4f170caaa56258f2a0fbab11c4311ee1588622090d2a46b087491a561daa760a74b0e492186b20d3c490561f918a198aaaac2932aa956f683c95bd254558767be961b889a3892b0cc1f504020402b0bc70902fe154c29d4be795860d345f356158ba253026b6cd6d29f521361eb86b906960b4c477883d109a584ea7d961183ce0dd29c0c6912c1a4e02b07c56d0915583646d86e6ac17236ca945609944a0ee4500406380c6094a96fc55525bd511629294449adb35b441c55d1aba24c5ab03c39f07422bf20dac13103695816108820913c1580e7e390ed06024112af8c4250a314b4eaf880289da31e1476892d304bd13de09a869509ed580609184ccabff57fcb008a2306ae2732b00c35306aa2762affc98514020d644e354118082021250cca1928220d641a88a0e9433288c4ec834d143157f6afe83ad0766277aafec9e907562832afdc1f30b0d57e610c8588abef1cac1de553795e254daafac545033157ce3e580b69e0f3e6401b8f06abe31e14ab9c11b2ae5552e0c9954a84d30cfc1348342abdf1e4c1f555ed8d561d42af5cf9f060a4102ac2c67f05d954d606f849e96175614585511386063f0a5f2c7932a6909e635b8278951f2a3c1a78a9c97af2f945eb4ed180de575a615cc2b089a10d47684c2b9dd610dc8dc4ab7a2264202556c3b9181d147628e85230a5a14a4615451d955a2acc28e8ab6abd300841774c0b98162ea2af3c5e7084101d600e8019001e096c9018074ab0b561409c8ab295ef0e541d583ad15ed51160a99444ab8f56144c241b58756571c99c81b496330eac1d68b18abaf1e143be87772bad57968dd84312359578e04c8097040d578602680caabbf047c1bd82e8abbb01b421255db8c260a2aaecc0a3040d575e953825eabab111c71255d386a257126eac3591ba905c61ac8170aba32f649d441718a5605c2a95c63d2a5550e6309828894fb50e437445218a4229f2ae7c06702c557163c595c495e304c409a8af0a93714aca4d55c5841214ac099868f2b89573602586308acf13042b38546ab970eac9374b3986922ce2ae4c01d0849571e10683ab07d54c362d585af0cb537560a986b70a5a08443c983b311be4c3442b889111aa37520b8c13304220ecc2aa88df10ae216c3f087f102e157160a886b92b35570e1a98984ab8307d428a4acb95962b1c1cc8b2895970eac1ca8acaab7f1a9c8f6550b8716542c1c655bd8326) (q (ReplayFast.packedGroup 6 0x50fc676455b8bb616ec2ba8577086a113422486610ab61ecc33684110aae229463c8dcf1a1a36ec6e6806908f632b41508037179a324466f8887097e021408180ed028a066caa948a58cda15d42bb88b1197221dc43987271012221c22a84bf09c21a5400181032c723464680943f19911ece33085db0b4216ec2cf87b3114a336c4588cb924321c9445a8c6924c611ec6548c59196b4fec65a4cdb98f237349fd8dba997317fc45892130c4d31a66428dbf1bde4fe2452c6611b9236f42ff88b119b648643ad88b524c649843138cb1052a1c9423d94a71a95156e224844d086a11c465c859f0bb61ecc2d185bb08da156a3d9cc611a1234549fd8d108ab719844528cdb08be1ecc3378c6927f237bc2ad8ddf2c023592634cc7b2c0231a266dc4212a2631fc2818c7a914b32a463a8dbf1b7a0a843928cdb29191ece3d98c7f192a31ea3d9d3f91bde156c65a8ddf054200dc9548c9119ce22fc18c87b28ab71c9433085750a0632c415080370c5a324445e889f1012156c452819b028e338a6f7cde10a0637ba65cc471089a10d42ed85a70b4a16ec2cf85750aee19b4208855708da32e468c8c851b7e0a8401b80692a26324423188871bf600a2666c03b199938363cf86689c0b1b0c37d4dfb820612fa6f5cd6f240e33b26edc05124191c1601b8d6f0e0a33b40e78d929b730a7c9284d0b81de09b46384cc58c024ba2653c4d909e636949528cd681f303e425c4c958a06131a441c5790aea220a611ccb1192a32a49528cb490f719bc18182de896f15d466244558aea15dc33684b681f3169c2d285bb0b3e15d42bb8455088210fc21e842b1912314c6f98dc32a2654c403493f90a06379426e866d096e221c431887b01be103c919802b007233b465e80f9184521ee042802b081d11562cf85750aee36c421a844d089236746388da900d24fe42818da50cda1154042802b0086011466b8d0509c20c6465384b688ab36c421a8d9d089a31c42248da908aa167c9fc85031b4a544c034953101be21ec07f8ca5189a09b468280371b7213846854db98cda31342ba8577096e22244048ccd1a174e1466b487b8cda31342d385a50aea15dc0cd8215040e4cdc0158043008a335c68284e1063212dc685922e88ab167c9fc85031b4a544c43d8dad0aee19b42ba84d9096e221443885a10af2155c6da84771b421d6ca5384550c0e350243dc0410b3e4fe42818da50cda01a42bc847f1b6a19846dc887b095e371e07694108aaf15d42bb866d09b2155ca6b84b68aaf15d439284d90aad36e62d385a50aea15dc90c8881116212fc6d081031b3302740144d55808619b42ba8577054200dca2c87ff100e22043e584bf0016040c92680ba81f3578c07c94109a4b026c0144cf580364a7a66dc3192776336a662c7250aad308e01480f9243522c62bc85750bfe1152441c08f08ad12e625c96cf1b7112e6b6888b119ea15e402396951c2234946628c231bf620a42cf8e0d086a19846e3806927f2140c6f584b9110621f4696c4af01da021225cc4b909b611ec7024d25916233d402396951c2215e42ba8577006a20a46968e0d0b3e16ec692843508920a846e38dfb27f2140c6f5810b1922221c25c84bf09b61654702923908da22d4a438dda992320148f844b98aea15dc08584b8916338346aa8e110cc222c46484d55ad9e36e42e98c91ad9e36e462ac051105122c64588ddb2d9e36e42bc85750bb6174c6928e110bfe1154437921910fa22d4257926124c603b414a829f198a3554a5f8d9891635b3c6dc846d11612c1608c802891635b4c458845f1609308e2248e0c960b384470296cf1b720144706866118aa146c9cb81270eda15e40f281ef0ec62c14505927717f62aa43d08c2306b2566a582d207028a04542a3814d0ee61df43348b05182a15546124c558b0253e42c18773240e560a458d6cf1b7211c4b698e1100a215e42ba8e0d0cc2315460e931111625a6262ad6d31c22383433085750aee118c62a96d518713156b678db91c1a01442028c5510525b342d38c912db2126420f8029010a03fc90d56d9886a371ab6bc7a50b015b563d2912eada75b3c2378db8ada35b3464856cf887e3832b66c44d1c195b2e90b809304fe06043d456c989ae203ab63c5ff08b55b1635086a329a55b0e1f086c50f0d48962969224ad7f01ccb5f56c18d861bf2b5ec7a50c9e161c0fb84a2ab5747a412f503ba0760c641818fba9ce74344869843b1ce5418eb5e90632b555afe2f78424ad7b398c72b842f1cb15aee36585168a4314b4290535b87024d6a81dcf95060a40eab5cd32705d54ece2e693b2ab471a3cad156b78d0a1a043c356b5863233e2095c07f02564e9a5eccbd906ed5ace33d86790f0d5ac610583bb015e06c2b57c715072149761d883ec824b0e34092871d0e32131a06bc0d724b935e66bc8206ad5b1fac42a83e6ad571b0435f85b8a6f3084c1a6935126f15aa630794caad4f1e7c96486bf0d421bf2436ccb710da32aaabdc1530a4a55eab49c2cf01d21964b49535d841e4d72940d2812c495a963cb8750aa833bec1828f12a047550481156a38e9e0752b50c50f00e2109ab4fc60d08d55a7621095e72d3717ac3c355ed8b4216bcaf65699ad2e11ac2d0860d1052122ab4bc48709065a562e98828abdb1c44af64bb3845a0b02501cbb3095a) (ReplayFast.packedGroup 6 0x23342ba877724ee1dbc2be856104c6193c3748c3f15762c4c2568133146e33b406f95b32cda012408046e9808a12e42ba868f157a310437484ad18120b2451c42638af215d413148cd8ada1dba45cc5632bf655da43ec87d0aea22e42b082c90596231651684ad18591c5e38b871b0b7122e643e852f008a158444f487d8a5e01142bc9397113e21f4a688c1690fb011428d852f272e115444f92e10eda15e40f294d117ea2a8c5f6835910fa2f9403e839b144e4c3c60c47e38c9e128225bc5cd09b21ca418a964c88ab12dc0228005097215e42bb87e308be11542abc76f1821115622a87e308be12dc0228005097215e4297876f182d11563f1845f096e146c0228005097215e46ff93970ede2fd455184550aad22ce3b681e503de1d8c53e489f8a361db42ba81e50ec630bc5578bff06b254ca3f1c4b708a24e5c3f1851b008a001425c85751bfe1dbc6178455155e2ffc2abcde506b2140c43e84371b85115602284b90aae1154704888708de11dc4318db1197a172ca8346e98eda07943b183590dd2236cb12486b81be128a3f1c4b70a5e11423b7cdff09de13cc6d88c5519d9114628d8045097215e42ba81e503de15dc60d876f18724e9450596bd0c9e1e9451a8b0f082a161c0fc8ab5184e01f4099816f0fc621ac22884dd09de378444ed6b7098d1dbe2bb8575272e301c28d804509721dbc61d8c270aea15dc3b681ef0ec61a3c61e8571156a2c3c099835916be1ba23b7c5750aee36242568a34896f146c02284b90ede15e42ba81eb03ca07bc3b185770a9a12dc23a84730ac2306c2bd856f0ada309c5878c3d156a04cc44e8c39095a28d491a807702de1f7c3f187eb118a06bc3938662913b15d42bb8579225e306a43fd26b180d165e6e1842b1b6112de25b80450856370c281859690fb1db40f281ef0ec6489a437c781092e14622cbc7050b2d21a62858499040d1c162b781468d3b15e42ba8c128b2f011425c8de519da137422a888710c648ca2adc441191112de022846d1b6112be00a80270289098e60f868f184103e62bd8786808b1a7425b855b008a10fc07c8ca504c611d46d04263887e19842bc88b110de113443e8c71095e01a46e340f98d3a011421f86610af203e46d088b110de486443e88b5095e498c6858d0481f31a742ad80f90972011421f86610b7e15e42268c710b2e341413782631aea1b6c2fc88b310fe342c2574597887e1134638859719ae35543824597887e1134638859700d219842bc8d6f100e21fc6964597854210fc33085bf0022010c66b83191ade1ffc4019255247251ec31685910b2a165c6a087271b0a4a541bc8d5d0212361a34ec4b7008a12e42df8005082611ec414846d005601440298c59089a31e462e8c6105421f5c6b744b7913a12dc002841318d112de2268005097212dc2798413192112de25c85bf008a19843928cb90aae156c20a80f90a36001425b889f114222e4466862d0c4e165434e8d2f082631e4630847106320a84434489d8ab603e425c8045087e19842df8dad0aae1c946d28cb91b42113463893fb0b56329c65648738f3619a22adc43f000a10d42268d9d082631d207cc449087e36a40028c7e808b21cc022843f1b69011643984b9186203e423f843f1b5a10d42268d9d18e22274382844d18e210d46ce80450ab5227626c87058e0a369243bc04b019503e643984b9113a10fc6528da1110621dc404844d18e209b407c4ca9886a367244ec43f097221cc6188ca9194a10d46ce889d19631134638489d88e636b42ba8cad1b4a11544448885101222742ac81a519ae47f407cc0f91a0932b62ba85770a06383c22f8c26995311cc21f8dad09e6136466b8da5086a11346ce8c71254a16ac9fd4c3190e6112421f8da890e730c423e847908de21ca63fc44d082631fa439c00510e6104c25c8c6909e61134648cc5518b931a62268c8490e7001425c841310e61154442887118d23162439c41310e631662268c5890e7104c4398c699106113463c4873882621cc44f844d18f6321420985750ab2066c0d28c5d00a2481a618c005082611346464c238f421602306c60d0b712296332878690d332c46118ca918b216ac65a40958af215d404a860708b91ece327926c8e0b01a462693fb0a0616ac70784c7253e0644009811d010a0874a6d42638bbe098c698455b84da3412022c04508aa22244048069010a03e407d8ca481f316fc01b944704e235d2022c45511122024021804519ae333468240058972167c07c85d3000a382421a844d089237146468df727f637a42ed85d31a4238242dd855b1c0211ec2368cc11bae00dc44188771012511c1388d808ab715d426c845511122214404889d0ab233340cd814719e100162e985db0b4616842dd859f0aea156c68e80051be6112c2198c891b86011ca89870508da117c6ff872509ca30c420dc79b0b0100162ed855b1a3a174c2d185a10b7615e42bb84110e0a11c42368cbd1bfe0a8401b85570e4a37943d987ff100e200c43487cb1142495425b862f0c5a13cc2c884ad19da02dc95280050836370a3d9cd6f276e33b2382cdd30bfe22c443b887324322024443889f116a36e46c987b31bca1c146ff84870e4a12dc90f84f3052a33b46a792a925c2532a382c47b197a1c146f547b38aea15dc336855708aa12fc6ff84e10206))))) (q (q (q (ReplayFast.packedGroup 6 0x107e002868d0eda07943b18661083d06ee10e858283231cc44c395ee812b02543d0879b0d5d025638b81bb012a00142ba819101da11a429794d10ada23143ef83dd0ca111a6a6881bb032216240fa80ed012a00142ba88c50c9e15b42a584990ab61a920c8c095000a15d43f28589272207d40fb81f9145a11a40c847e5812a15d4a688a2d05921f7e2ba852f185e2abc28d80050d1a1db40f281ef0ec62ffc44f8359089a55a20ddc0950aea4b9c0dd94d1145906ee38b85810a5e146c9cb8095000a1a343b6857503ca07bc3b194d117fe2abc617807d03751c5e04a85750aee534461341bb86b255a204ac7170376025400287df068a20bc2b1874d24d61f92417c09503761b4c29885808fcb15d42bb8c0706b22ad23efd4d1037602543b6857503ca07bc3b18577177e526c55a476fad661aaa38bc1bb0da61abe3548004828b04cc0a2959b07260d1493546518c9e5acc24c86a48beb23b442e83ec836b0d4c0da41bba9a206ea2dac1f90b0d165e1d98144837702542ba857718762ad42cb9391037628d22cbc575012a15dc55a80050d1a1da40f581e50ec61bdc0dd8a3524ee4c3c5878c3d028a0e4c1d9887e88c311cc25041bb812a001434687690aea07ac0f287630aee12b461c92770c9e19a4587863d187a05141dd8b62812b00142ba809503ee081406f8461037616242978587146e12b461f864f2d6650dc334455b8d86001428a84cd00264c240d644998ba219a20ddc6d3012a07dc0028587037612642eb846d0ada4fac25c449982b606ee04a81f70b12161c36980e701be0814002849b09321424b598787286e1cec35285d7090a50440dd855b1b61118604a81f7000a162429785870ac61aa220fc3ef11b61b8a0ddc43f196105162aa8b7925bd0256a6881750e2e00142ba8095028a128424f86510c9e101c281841f0a5e11840dd89b9157630fcb3b84ad0ba228dc2409277090a15b410e80c52b662c4c6218b6b0266188c67844618bae20a400a85b8837715d4230843f089a17dc6d28c71157206ec93b966d162204cc66b44619b62379422084df09ae32246768dff008615f493b95b2828b02540ba8717000a11840a2850302b50516002809502ea11840a241758caa10742514145828a125c0adc597087e32a20a2c7170946056c1f081751b623794220814482eb1c5c251850907c21e1c20f852f000a10fc2268da518e206ec2c3873b0d51056e251841f0e2e14bc0ad843f089a36946388175037715f410e8dad010a136c0218cd682eb1c5c2518509087e31343c386150a16025400285750b0e21a4a1b873b0cd236d438f866126fe0e1c55c8c3f16222f8c62085f52b89056e6d88717094611046298de5028b322426f84d719da37fc021857d10d2486c0dd8144812b1c5c04a852f000a05d40ad876f2d65056e2ba80050cfa16dc2da864f092e21bc61f815b03ea12b42c38a3708c611d4357923482eb1d8c0f781e50aea1db4002867d0cfe146c34681750ede5acc327849710de2df40fa85870bea566c55c85f708da165a2fac5f506b20d445ea8be3059212b450a476f8cfa19fc33585750aee0f741f08c63189e311c08884bf27aa2224624882f150e51da0bac0050cfe146c0ba857524ee293409c8a7e8beb0d1491e8a8d069e2a6c16482cb13aa12b455c41758aea04cc09a8175068a0d4491e8b9482eb0014346876d0aea07940f787630dca23643f2817526ba01dc93b89e525ce11d491a40958e2e1d6c250864f000a1dbc335857510fa26cc4db852f187e10fc22685f50be6025444187df1b41220e33593b918f21f7e2ff931f11610256002876f089a10fc04a87de8edf001433e867f0cd61dba04ac0050cfa19fc2d7866b087e113404a487d800a19f433f85af0cd61dbc330843f089a1f7c04ac8831aba025443e48838cfa168c9dc882908f231ec0288c8509b6317243ec5750aee36846d28ca5022212fc90a8882812b15d42bb94a708fa36846d28d41022212fc90a80948fbf36d49dc8c8c8edf15d42bb8dd31ad6379408884bf110a21c44588095110638246a7929919791c5e00294d10e2e1e043b7867d2ab214523b7c7810ca20014a7381ad0bae20a400a96768e2f001425084a30a9610740d684618812175c414801508c1183620485d10c19152eb59867d0cf2080c28a44698bae06b60d68da9089236c20d6c43f087a37ca0c8c911121e06440d6878129a6130428a41ad8e2e1e1c25086c708d216e20c8c5ab0b5a10743ef4045832200a2002c1ad008a00146f9854b08961dba3efd4d3093a128c23482012d7616e23b7c41319111ba61a892248aaf59f436195c08a9706b40228df3087a36c2230c4610b7112e624e849f0f02080428c44518fae22da131c1970a9506b62bc8577035a114413194d11821098e02280050972098c2be876e84c7114413187a10ac2161a228c1ad097215d42bb8c2708a215b461e8695177d11563cd88b884c706b425c82630ac215d42bb8c3b0ada309c3478c3c84c706b42288455299e06b40228005097215e42bb8556835b011400284b910fa1dbc53e84b9000a011428d84550a5e21f446685750a9a15842b7826324da06b434786e9157a2c5409988b306b20b2c60441ad8aea07ac0f281ef15762c4c51b813300fa05bc3ef87eb251606b253ec4b9000a011428d852f10fa) (ReplayFast.packedGroup 6 0x246fc861d081a34d408794850e9a1222087c0091bf20f8c1ef94231a6a043c0fc81ff07ba07543a683c8821f372c0048df90efe07fc5c885491bda4ebc6ee853509ae0d72004c3df07c604fc26e84f509de37746728ded27d204646b18249081e344c0048d47284634d46e58451196500262078d13007e04fc27a8ce509de37b426e8ddd02324fa46b182490cde171c1fe8c63044a31441e98601052a08f43ff88071006485c41388a70f9649542f08247298621ec08783711a3e32cc9ed80090c5d091e631824704fa1062207c13f09ba377427a8ce5023213bc6f6840f08334f44659440f827e13d467284ef1bda13746ee811929fa362c39393e91ac6171c151840f1b9650946a38d3924224f62207c13f09ea33942778ded09ba377408c94fd1b160a8c30e93e91ac6092433783fd0bfe1ed2124c30305fe103c689413f8b8e0ff41ef83e107c609246a394231b9617fc69a8cb3007249a4047886110ce218c90c87db117e116c655894919ca04fc18283171ac6362c17585af2b3104fe44085ff18c6089462883d30496358c9f48ddd0cda042c25d964d0a6e1064453869b027e1adcabd87230bc2224a125c827044a19bc08488a70f52092ca61494998c60894a338d630cde2532207d4fd1b1509264a48d130492358c33785c712a2103c019826d18f9254630085c707fa318c1128861129b229c2ef8df0849318042e3840d07fa318c112946727d22d6c6728ddd00720234934810b0cda21843d49217114e092413e494987be0f8414a880f06320c0c6728f5d1ac5244616990ec921f4c9c17848ed82c21b3c12a834291bf19b40858cf691b7486c0a448cd8b9a33a2459c4d71165231610e809d24da1ddc3c286552ade4e4245ccbd7157d22ce2e795069163010c58248858f1e05fc2a98cee90ff221443f489f8eca0dd2442c2c9095a2742441c59f0b561ab209ec3a1027921fe1658ab08ad7063497c856b228e11dc0ec487d850e21be04f95d890d30d8c42ec6c50e0511462e48450909b4534b2b4837ac022df2418c27104ce13120b9c173105f08449a847e5a2ce10d48b147df92ce325a3e4d575040d1db679182911e711da6241969f09151d9e2a78bba8ec70a8c78a45678ace34aa38bc2332076442c1808ff48d3b173c2e1913288a300dc15084508bc708bc5d9431f8d220c7a2c9c6c5067d043699b81d280bf3cc486a906d05263db2004c037046a1ffc90b827d055218042e4880324aa209c9058809044a5554a3d820b0f1a0434129800900be1a743fe410d8b26178c17088af021a07c2357c4e11a664eca16ac6af1a060f8416a871728de367c01b876d19aa1d9c6ad942d06321d8c593476798c60f8418087670ed22c9a3b6c6af1a0651bc01b8d9f0e2e0b54631822507be0f847ae8d5b0ece1da44a68b2705ae0bd46b982711b5e31bc02d87ad19391da611282d905a609144a496788ecf0f841f18b1b05a62c7238bc6af1a061de40fc87170ece360c6518d351a7e0a546d9816b0b0d1d8e1f083df27ce368c20186af1a06318c5ad80371b3e042cb3d8c6f044a0f8c1ee82350ffe1ea41228b2104e235cc1a68a5485ab1abc16a80570ece335468183df16520c04a3542d58ec61abc6818c63044a0f7c1f083e30ed22c7c4a882450eda367c01b8f5d1652356c16a87a90ffe510c8f8476d87be1da43578d0319462d6c6ad876d1b060bec594476d87be0f74665476987be0f7438b87671b06332c65147638d5e0f7c1f08b370ece2d6c02b87631ab51d9e3578d0301560a84a2b8d291b651d8e1f083df166e1c5c6c186af1a060f745c783c70606072c6db8ca302ca0a846d947178d5e340c14f82911b6634a469f46af9b5e09b42268c6e8d3b19c490e465f85fa068c5714651806a068c05d45978b92509ca2c457987be0f84174456787ca548a2a5c0fb2821107e113808d0f510dce3e4813e863b03bcaaa41ef8b9a5014b2641e58f1e0d5446f88572b1e21520f0c10b09c2065633684bc8303520c8f8413d86960b4c35c870b0f161a440ca883111a62384a6a831d2a521b8c398872f09ce16f40f0884727320dd41b98181052a00ec8f888070fb214b409e41e18d221c2c3c582d306960654470872f0e62153435c88d30dc654a428d936b03c2237c41d957d29f607bc426865f299a5b5c54e41e186960b4c0f04195906e210cb09415b8e5e1d9c331414587824a8a04ac3e30cae1e1a002c5770ec607bc0f281eb0aea15e43b4876d000a1a3404a81950a36056c60d869d0a5e2a9c60f841f1606152c1a2835917f24e5c0a2926b0e9a308220fc57902b602542ba81950aee306c29781ad0009056e20f815b032a14bc357415b832a107c29780050e264d040f98567029a140c35585d702b5160e2568c14883f15849cb81950a3602542bc81ef0ec615dc5fb85310f4249dc5528b012b622ec20d6c5710d51065600281ad083e158432885d70b0616040f987a127d6065220fc005083e1d8c0f281eb0aea15e43b48095182648ec5fc868d0ada15bc6108b030b2e2a9a20fc579012a15d491d8bf9000a1a343b481e50ec653e42c08aa716061e843d2879b183e307420f8c208ca31e6c2b18580832b151c3b98580829b158c0a64045832a01122adc0411b31152e099852b2b3512662fa872e883f0d641d9841f27da57ba234d6012455)) (q (ReplayFast.packedGroup 6 0x11aa50ac5eb0d864fe24dcc64f2ce51ade81d86b6936f0874b3e49b38c12182c3c3498ba0223e641818fbe92cf0c3c183917e92a3562c5278139150125360e694f88247048c91549498f4257e2460c7810eee1c0a2e0d64f0b8241b42de906a914f1a8435185b89147420436d90849127547c8eb48698f4621a243dcaeb10f63f6c2748fe690f713ac276916a90c7185c1c6484f8bd61b0c214482d845e01a420380411a491fd67ce82fd207d1f6e82786d920a51ed63cd856d0b011dfe43f8a988e5b23e491e47278f4214bc9c847238e5a198e46086628e2f1b3cacb46b78e2e41ba357c53f2c01197e2f78265247a097a2f0c0a70c320a2a2a4d6b7099910662eb86ac881f19f429f84cc87fb0c0c18a83191f710f4e1e983010626440a1e9cfe705f63f121b8c1510fea55f2123c553176904fe2d085af0d5904661a6933480130f4c09f8df51a2600246c58247196634d46a382950b9204641ef83dd078e0f240e5872119ca00ec1aed2e923e1091e09f8df507a6344c123803705420d746a3808d27fa0f4c689813f28b237d21aec13f1bea0f4c68982a1006e172408c82470012362c1ef83e307ba508c6e583c9011e1c84997413f8012362c1ae813f1bd9091e0048d8b07be0f745e7411987be0f8c30085ff1a8e508c6e5400980120b540fc81ff072604646728371048e068c0d38cb308f637b21b8c1d708f6074a123c24707be0f745718ae5072e348a123c2470232339417e94711ac509fe9e48af72c0e2bca123c11919ca0f7c1f083e31bf20c5c1e98d13007617341fe823b0ffe201440488bf048e37d4393924f1746262c5cd8b7b1bba4fa46b181090cde0db41b84247823233946fc831707fa09fc12343fd8efe0e4c3bc87530eaa002423c82d487a7002469782d4848f0464672839307be07e40ff83dd279632ca08cc00905aa04646978d1282330f7c1f08f5d1ac6002416a811906ba37b423c847b08da37d46598dcb0b9200dc123435d8ef207e42a6858482330f7c1f08f5d1ac60bec1c9877f0ef20f746fc81191bda1d54394824997462eb41cb8b348233002416a835d1bba04646fc85cd07be0f847ae8d630cde0bec1c9877f0ef20f8c23c93d11bea1d4c6598727174600dc466824913162e6c5bd82d90ffe20241b8cd451a8d0d766fc83df07c23d746b182fb0726002416a877f0ef20f741ae8ded08f237d43a98727053e2cd21aec5cd0726153439484b70eaa2eb44678ba310120e5c11b427f801211f416a416b811e524a087c3e107ba159a004c10f19ca05ac05580091bea10340fc81ff06ba362c0e9827f0346358ca3893e91bf24b0c18b8ae684ff00246fa816b0156043c1ae8d8b1a52351c1b6827e86bb0f7c0fc81ff07ba0f1cb5183c884ff043c672816b01560f7c0fc81ff1b16074c32f410f801237d48fe810e82d700246fa810f27be32ca087c0091bea043c0b2816a821f05ac689810f1ac600fc2e780091bea362c1b8835d07a60bec14e823d0ffe209c90b808d06da09fc41692830b2a37746e582e30cfa14fc08184cc86e30dc4689810f1ac6362c0048df502d6174401f85cf07c632cc94c8d4706da0a444168ddd077b19f435643719a26043c6b18d8b05f605ac01f85cf001237d420683e30e421d241ae8cb300ae4a6411d8d47100a0db4148884f105a0ef46ee819b1a2d0d766f68d13021e358c17d816b007e173c3bf81ff053a08f4b6494ff100e377467287cb275e52542a494251a8d05ae6898df902d60dc46c580091bea0d741e9cd291a8d0d762e7803f119a201c432835d1bda1ffc90b829d021e358c0048df506da4a0c2398dca86e3043c6b18df9060600fc2e780091bea0f7c1ee8d291a8e0a4c11e880710ca0d746f6874f06e213d4a208ce486e300246fa8df9021e358c1818d291a8e0a4c407435d89de541a0b5cd13021e358c181803f0b9e00246fa8cb306ba362c0b58ded11a213bca3a435d801237d41f192991a8e043c6b1803f0522228c1b687ff242e4a0c23b8dca827f1d3c9e3410f87be0f84a388df9021e0c647ae8ce4821f4fa46ee94711bf219b426e840d16b600fc2e7820307be08140fc81ff07c20f8c1ee8f5d05d60ba467285af020600845c98ba7051e349c6a38d7905261aba004c3df07c200246fc810f27ca358a087c0091bf204fc1e98371242e1ffc0878d470b8e00fc14a835d04790dc609f80091bf20dc41e9d3cf1a250dc609f80ab021e351c2e3840d046600fc14a805706ba08f4402884f06e2066c0e581cd1b1637b41b695f686e3043c6a382950b8e00fc1ae823d1006495409f80ab081a08cc02b80091bf234e414a8721290a362c1b6872b105a4a0c6f68ddd16e6372a1aec13f015610341198057021e351c14a803f0b8e0f7c1ee82fb1b16072c1e58721198a47c2124d3d905f6485c3ff88b6827f32cc01c810f1a8e171c09f819b27c2362c0d1814719c904fe14d83df07ba4f6ca2787cd1b1622f469c87210791043e08780391a6a32ca087c10f1b160f8c1ef94231b9600246fc85c7027e34d4659824727ba344a123c08f054617fc17d88b725d61ffc40392190f96116c05d8533074e4ebc4168ddc827f043c6c583e307be508c6e58ce502120bf469a85c707fa318c1128cb30546023c0d180bb0f861f2c3d4880700b608f463e826d1a25043e1f183df2846) (q (ReplayFast.packedGroup 6 0x9f45dd885b10aa0a6c15087f1119640b40d784e106c5091e41987e9029620e444f8247180e0f3244fc01500462e6c41cc571018e24144198247262253444bc84ab12dd20ce0a5896d04222472123c97d12ee052c4b680ab0ad62514123862312f24c444428930848f052c4b6878f015615ac1238931102b031c40a47eda62219023f4c14b12da1fb4498820d0fd218742b5894510660b3c48280af0c7a25f43c7824712ee12a4a68896e9067052c4b687ed126208343f4861d0ad6169c2d98c27261e25f43208bbb274a15844bb47ed8fd2169c2d987ed0ae252623f6c14b10291fa60a587e90fda205698882ce8fdb1fa42b5822b045e25140638f608fd308bc115856b128a3d840558023002a24c4065827d10291cd616680ca84fb15ac0a5896d0f1e221413e46b1a62225e213ec977180e09f44b54645a622032a2b5c945029625b41d4896487af08c4115918520b60c0c87e43c58e261d521b1c5530e61052e4a2896506c60f5c4b4891d0c8a25ec1a887e902961cd44b582d3027a55f44be8839078a20cc498813129a90d8e1eb8969123a19144bd83510fd21cd44b58231045608bc4b282d3027a43b481c90ab12fa0d8c149879d12ee3cfc1fb82c9004600542b580ca8c8b0f5c4b487e90462008c11680150f460d9c16489050c8a531449880cb015e3c9c7a383251e7d19161eb8969123a19141a489648c8b0b2411582cb06ce0f5c4b4873512d608c44b282d30fda40da1ebc361123a08c4116871712ea054c3f4873512d6009c115822f002a2ca419e833b12f61ac43c082010a4a0f5c4be8abd1262050c4b2894502fa04c41ab8f91178a0a4c7d543d792f61fa40a5873512d61c2c3c582cb12f20f5c44f894487af24742bb873512d60f5c47388e1112222acabd8645082a128c4b7489f8f1a188c39747ed92f225140a582310b4e008c2d9822f002a1fb41868c2f113e1904a5a8abd2162032c1498f44985f25141188023045e0a5431182a11f5225f47958abd1505227e1188023045e3f0c857829329663d0a3f6c2310b6608bc87b90a9296a0a5487a414b82961fa639a896b12ca0e744a2414b92ca052c4be869112f60d9c4b2814b12fa1a444bd873512d608c411585a70b6608b4594896905a6251416589790c82188c87a830f2081052e4b2814b12621a343ce83c5157a4b044bb83638e6a25ac1b3836112f624744b482d3253a4e3cabe414b92ca24740a5897b0336009c115801506ae04c40a183630fd20fc47c947e984620fc41fe4363846208ac7db83031f21052e4b2814b026224720a5c973002a066c013868d0296259439a896b02fa08c411585a7123a0d8c10481af09de20a435b43638fd2210c3f6883b12ca1cd44b5817d0336009c00a891d028630bc1a2836312d20544169832b913e0caa617c231045a2ca44b4896506920b4c0988fb695cf1e345734735846208bc5c789310b6e169c4b2873520f20e244be81f303fa0ee46178c310d5a0f4e118822b07a64182618c3dd002a4882617c93112ca0ee411880270456005448e814302620ff47c9473592ca08c41178b8f1262301c4bb817f004e00541c983c112fa25142a98709123a050c9ac81310fe223ac4be89650b6e08c411585a7045e25cc356869517223e8414a8734980f065c6034815a61e25f213ec20d07320fb4429884310b61fc40be80ed261e25f43859317184e33bc98192bf053609f404680351029309e987897d0aaa25ca39bc7370eba1cd2610c015003a021260fc2e5072130762818da698370e341c48c178c2e529a609c6ed0de61e1a581c4f109be4522580c7810eee1bea479d2c311e62c045814c118f1e491c1f44c09a51a10f422584331d7d134e27484d32339138e27284e3099e468a603c231045e1c741c84bff841a082c4864bf9a8a20f9a5fbcbf71d5a10ec8b34bf7886210bc75c4bed9b1a074a5f2c211250253625f1c43b22552dae1388ed48b633d3c2178f4a8b4b10c4223913c881358cc754440788563a7200bc017080d10163cf86fc802f005c2d285b1080a102407d82cd261e2daa5ecd6451acd20fe41f880097ab1df43aa401f888e436200bc01f002e0214203c405080e3b525e7c3d502fe33625dfc6c506811fde06787f72d612ed636286fc8dcb1ae41a786e49767077c5ec4bb183e61dcc2c346e98f2217dc3744ba3842258925cdd30f01952e567628ed3085e3bc25c8cf8d1f520c0c7da4b8f877e2c825bed5872541211ead0884696f70ecc4424b798892464a5b9c20d02fe06ba398c7090f1e1cc25b5c64109092d8e0578cee96bf0a8482c4b298d8a0cf2590c18b07112c7e8b6842f22f502462158090963b042c9144091887e46e202ec09100b92c6e8c78435234d2c561118037011e4c6a589c2230b9217fc9c6823c96230c541899010961f43c41819154960b00c42e48c728bcb48ec16740638bca018a581d01109be472a580c51b2ce12bde1fe83d295d705441ec87f726b12b9e31193a8957b085c1e292a0956b3874b2f8e14955f07ec0fa81d6954f47248d284dd23a92a9621d91909537193c24e44a581d2129254cc2c305152a36163828a94ff0c5481e46858d0a131a53ecfe520be0c648c545498a920c541e945498a923e8417f8f8e8a930bf418b90428a871e1c2a18548949b17ac36793f8946f0e6c9d44a35814a) (ReplayFast.packedGroup 6 0x4b9a0f5c231045e0e240c5824501560aa40f581830f1e05e41c58707180e088467782ab059a2212155d3030422245a122c2450553091c0f581830f1e08c4117838903e60e2c3b98707031608841158023002a032c2928f1110aa232c916873283d708c4117838902f2062c1b78c070442060c123813d02960f6c011822d002a269c4c789390aea154c0f5890d01962ffc05787f71e4e0c9c79f41eb827a08c41178389031624e40c18c07134e154c2ba836f131e0e2c3838221048e08ac1168245055207ac1108183048e04f411782ab219a188c16689a8855704f40a582210306091c1ed823105560b344d4878d0c461ccc880832911c10aa6118822f071207cc1c587732679091611082470456169c2d9822f29323d82110c183048e04f4118822f07620eec3f48b211271060e123813d046208bc4d68183072e0ebc4d18b211285060e123814b0b6e08c411585a7045e26240c189a304ee42ac81382d30606265486787710d4d060e4c48221068a060c48a8247027a26b4118822b0b4e16cc1178389031605e44a1820d07ce216c3f882452156409c16683010c8206ac0558f60848b08841a2813d135a08c411783890316250c10683e710b6301c4dd857506de26540bc813d135a250c106898902960f6c013822d002a24a40a18151026207c41548fa48443091c0a5813d135a08c4117822104ee268c603838906de062c4dd8179132a250c2ba820d13120d1c41e885b07cd088609e89ad046208b41179091215642cc19289950ee227041ac89288307052c123813d045e26b447789a3072e09dc0c189950ee208ac8138231215616dc2d386a713120c0c86741838296091c09e822f135a23bc4d1839704ee34f41159027046242ac11690910426033c47e83db04420c94122832705a60b641f390b310b609c40f88e71219624a40c1807b0f6e559a477c13d135a084c0a580cf01da091c1ed8231004608b41178015180e0e241b7818b137605e44ca80cb128615d41d780af1e4e3cfc192832719a20f9a41ec14b07b608c4116822f068e43b484b90b3064e0aa40f845258f1e5a2c97e88fe87d30d341a7892684f708642b782798f42161a123c947027a254c4b1824704f624b413c92fd10aa232c118822b045a47b441e868d16520d8c4a5895b1222301c4a74279a5fa214c421885b0fe20834138894704f2253c603895b24de255a13dc13d12c6091c4a9878f11de253c489834504e20fa44298843128e09e6385878f11f608c4116827b12961c5c3b8895912be2464292827884f7052c118822b044208b411782d3215640e484a90ff06ea3a1c13d8245283600c4b6587fe922723bc4a7813d12c6091c4a98231045a251c41e89111652252a488c347122123be118822f1641091e4a98231045e091c1d98389031624b2194c329115520f62db82310456169cadf4771846208b41b28b28848f091c4a946638f1a198a1e9c55513350e8601c93da86df08c4116822f07160e243bd957e83d7424480e8295213d04f6164814b0462169c2d9822f07f625bc09e82cb132207ac5c7898d0c82252c31183a504ee43320f5c96f027a0fec16589350456169c01185b3045e005432080cb12960eec7b0413da4d625bc0a583db06ce244c323878d027a241c4c2891f019e1ae410783a107a625fc385892503d61dc44778823107a499c1b7957c924b052c32380cf041e0f4c4bf8bab128d0f4e0a583db046208bc603838b071225d44c043a192de0e8449983bb128d0e86118822f074104f61b385a70b6e1a9c1188027045608bc00a813d0a92050c1d0cb8f074104f64b783670b4e16dc35389130cba08c42d9822f07a62e3c492813d0d2219044a78623231524960a58231045e268416990ab07fb09dc4af43d38462009c115801502860f4c34883fd1282249c0988f92922725cc1658925122525ce1658982924b052c0678231045e0b2c49289bd041e04f44cf8c07171e0e244da893f02f215d42a983b915d525be48a83fb132a0b2c4b789be87f708c41168361067a0cec3ba81f507f525be494820f12de27040a580cf12ee268c4b9896292ef1e440a5864707b608c41178c0707160e244dd89758e0e05e42ba952692e724a44b789c1029609dc9338821107655f4169898892df08c4013822d045e00541b387a3298a0fec59489291312250c0a181f3132a04c41c4834907423f1a331c66326ad25b610b933292d724dc057890a92d315849cb496592ca25a44a783b5126d25a61ce839f125925964a3897f074624ca1d0c3a1128e25fc1d28988874325941d083b7129d25964b1839d134525167cf82f7208124c6013801502912476b5783c6920b1e649a7489f921a242c1cc88fe848f0e6c4a7414b82960b141234885913e24fc4df88851369227e3ca889f128626ec0bf8cee913f188c496888512b520e6109962490671c5c29847e992a626b41d289968d6315bc8fc4247848e052a2f1c56108d5091e123856bab92308476a80150b4e20a213ec2010581091e07486590bc5052e13e814b261e0b3c13e82470b4e005431e88292c1d09f613e8977180e052c1e487e884fb25f413e854f12e509f64be814b12da15ac419827d128a2eec31186b084fb25f43f4814b12620f346038945029625b42b5878f12ee05fc2a98b63120a20cc2db8027045608bc4b984cd25fa)))) (q (q (ReplayFast.packedGroup 6 0x199c4524927abd60c6488949259e1a0c6479149219f160a4c875491f8c6a18ec2dc491b8c6e18fc40a4919838e18c246fc31102d2237a131c1970e3a36ac1c685e12132098a2b5c4271da900562b593110029245e2b883c88ad7009c00a82cb07a21e642b5863d225d245678a8f5306063cf2489c3191f6d2436389953c8dff1b0c37f401d8536423a00ac913003a08ac11680151219244e013814b054e24461f882ce921b0214139490b8f42128424e81f70b1214bc213490985960f42483c7a724ed23362b4818d1199240603894ea91ff154cb0848fd8f1a1a441aa872f130e4bd23b8c77103a923ee40c81d491df1dcc9a148cd842a494a458d061060a40e2453c0e70051227e08584bc910b1e043bb86fc90970c1c11b484980a24eda41ec5e72d3520ee1aa960b2759005e00b88a6904b005c458455b802e156a022c0170089043600b810c9033005c99b4817802e5a9a40ac0172d551fde00b930a8fdb005cb6247e9802e4b4a3ddc0172a95061e00b818680eb005c03a47b7802e534a3d9c0172285194e00b86528ee3005c5994761802e4b2239bc01725711cd600b924483bb005c0ee470f802e1c3a370c0172405197e00b92048053005c01445b9802e16e2312c5f7274516de4c387368aaf1dac370432b90ae214c41d884306551526aa08f248a7b1c94316421b8ac2086a292cc931cc504f609e848489cb151c3b444d583fe1e1a269c21307dd0d8e1d98362895f1394269446181be11821fec3930a910fee039865e85531e4c15443e9aa06009a1f3c18f183d0f5e01b88cc87a7170ca5c436f8a5e155a194c09b26b50c9e00b82a702964b1216cc0351e690aae2e68bcc85530d64a2242a584124b7a0dac211036909de3c5955c848f0d64aa3422189da13520f5c5e91da1078e31e960e830b0834ae5413d891615a42354027804e15c409e418392420fa44c94027804e08c4499822f027a41e449b81eb095e06140c1814a830b08c4115822f21560614813418384ee24b2013c027046208bc09e907902960a9c1158023002a060c0f18901113e032c7b0863d059d078e987813c83070f941648027046208bc09e90790296008c00a89011216032c0c1402782960f6c2db82310b4e008c2d985ad002a03b4067820b03d6078c1f2926b004e05f4065822107f60d9c4a5894712c2246c1698d5906e108860c1814a804f07ac0768231045e04f483c80270456008c00a80cb129e02bc79f8f17028625fc1808f0083c707ac0768231045e04f483c822b004600540f180cb0442253c31e8f6084430aac11081eb054a05fc2ba814b0416033c118822f027a41e41ed82a90f7607c41238853104a212c4a5968b07ce44e43b0832511c50aa6118822d064e252c38b82a88557078c16c82aa864f054448c42ab827a08c411790790556267216cc221054a078c09e895b055718f412242a581da008c00a80cb05490aa64ac815312310a96105814b019e08ac11780af1e22205a123c14b019e0f6c118822d0f7607c442988252d160f9c3b08793068a0ab459483fd134109163cd931c83c7052c07681e2844303b4118822f027a41e44cb814b004600540658953030709dc0c141eb827a08c4117907912c9078e15382ce830b0c047d64183846208bc1d190ab1e5e02bc48683fb12120b4c483413d827a091c12280150046078c06582210306052c117818504ee3cbc0f58939015e24320f5c14b04ee1494429881d10864bdc3869319127a534449d418583c606140f582a5030509160f181850a9a07ac0c1824702964e941228277054b0f4c49b42458b4e16cc123864103c607ac1108183027a08bc8668623133e24fc4d4931726d24bf20f1c5a70b661fb4123814b027a0884153822b045e20547b0418583d6060c123818503c609143119311133d09160c282210b4e16cc2b787ed2305078e0c28221048e052c11782772192078c8668479218610fc86541e3845e08ac110814b048e09dc81382312156066c0c185b7004e3c4431281cd1f5a0424180847b29de430cb2890c4830b07ac1108183048e04f40a5822b004608bc00a8185127224dc13b870b03c624fc12287351e210916385878f146e2ecc9814185830a07ac1108183048e04f40a58245132e09dc0be93191096212442187f110462384b588ae7121a26a495982a8848b06141108183048e052c11592fd10a6215440e884310324c6412282a5052a158482d42a5848e052c0c192fd10a621544219319119607ac11082310456008c00a87370d1a0aac15280cb12d647cc4bf42ab8442060c39b868d03d60f5c4bf42a58442091c11585a70b6608bc16686411ec203ec23d9634848b06140f58221048e052c2d385b3045e432497b8999048a43341528641256625aa122c1eb0306091c1158023045e00543118f11133e032c23a87b2830b04f41238183044207ac122814b127224f449b870904ee1c340c281e310962124421893f10a2208c429853d25ee149422987b3127509160f582210306091c09e814b045608bc12289a7133a1e3c13b95d12c620a84813424583d608840c18247027a052c384817f048a265c13b93191096212442187f110a2208c47096b10a7a2b9c486845313521ecc154d2f7134909160bf82210306091c115822f0f1e08346779667177507ae1548231045e0e2c3b981eb0a9a) (ReplayFast.packedGroup 6 0xa54b104d3f9a7e113422091329a47348c7404d419a8211346984d41852a0a7cab54cfd8eea33f269fce9b087e3a9a69ec29505423cda69ad3b90df934ce6998e4f05323952699c295053e39c2698d68320611db67b0876d052e0a7481949a99e3e26a47ad499d933a0f32696c2a11e9534ae2cf92d49a4f113472c4d25886a10dc73148df91be46f42268ed691bf10d421b8ef4805f00bc46f4d2385223aea690d63d21c1347e26285309a3b396414a8e749a3310ac02f49a7a2fa269c8414d179c36394c1508ea89a2b0a747a84d13853e0a847a34d11854244d2686c2a12101342e790829b20612cce4808b33040d34265fe96c12d393416653801f0536310a681ce5f05423892680d0bf1a020a6c8124d019e2a0a54796427f84fe0ebc1dd83a317d52bf61d483b5076e2bf267bc2e5079133c6364833e99df0144b4a4ceda8321104a0c8437232e3fa4270918c99d3122c673c56127e533961bc82eb0b5e532a671c6c906852b76051828c94d32b74521813914d1048e091923c8e331c641c84cdfa4ae21f266dc9b30c81336696586fd0d8a097a1c0c6170701335e08d88a899ab1c74a9c4cd1aa0a56248384ccd8c7e18dc3644761831e081c08d83908b6716cc2d386408d8f20f421386c70ec10e061c0828899975adc94f4cc9ab162544558472d8e5a48aa662cf7d0db63e024bbc7a312ed33064808426997b50042124cb9842a075265ad2a72b5532ce364878699631dec1be833e995f414c81b83051f21329e6539663088e588a656c5ab253d1bd682886f51fad32a677691a9088e475a653cf651ed610ec70f4ca589e225fa651c97f09ea4ac264bc60b0e3216e24d2d3290d9616e24c5c98b134a56b48424c0f9402271c1a689fe97b72f6c6074c95802e2212649c6231419224e9c488929923137c27a8f7a991b5adc6cb4c899e063c3c26e8f048db33d3436c8f4e990b0dfc0de83cc98ff31fc27884f3226d31fe89884f522b531f62778fd298f720f42124c7998f23fc472384311ff531e663c8447085e38f263cce3b08763fa263acfd322b613848a446c98d9a1b242dc4c739dea39fc14a8e628c2b18543c346f5860243d2377c6ef0dea1e1a638d047209e10bc82446b78d6e358422394e098df1d3c1e846d18f0e0e4499386d098d34dc40e181b91789318639f87470f0d317637886f90f0d2a861dd8aa08a2301c42884c31986231748c486dd22f5317636d86df22fd316621f911a98a331448b3843922c53146216844322dd313ea4082d48fcb59ac3f24c4d8a16081a624d0b5087e42f2623c0df2bb9310eaad91951d9210bc76b401f9ce6310c00f8e74988710bc2188e7e988319f464a4c3d988230f475c4c41987a10dc8b74c3d886a11347574bf7902a1bf25d5cbf71756458a61dcf7d2baa3da261cc4a12d7e3b52618d129224a1b648904c2f8eaa1dec2f8870e942f285c1a68a209837026c60d828697b74f345ed4c2797321902610c24318c64c9c19a89b30b71307e1218c63040e1b84ad54c079cca11348454bff83fa07dc0eb4bfd8ef61dcc37e4bdd97ba395c226906a97bb10fc5ebc4411cc52f365e683b1075e2c325e6cc0507762be25e2c163040d2ece08596b4975745bc2238eae973744a418c8fc69733205439a4b8f8e825aca599c50b08452bde188906095d7366c2ee85d110292b9e08b8028957b03f407a820693570194ac643bd8bae0ef24c7c98f1356271c09c89c2935704cc09a89de931f2744502813113c5248e5cc94288a8f08540c581d4808b01142a34183830626ac4918351131d2a3e01a87d90f96543251bd3fd046922e65eb8a8f117127265fe834d17b927062e694b0937f1f5ca2c49bd88da3f3229ed4590b3214f24ddc0371a9226b24dac60f2b3126b601b8cb693430a842ff8596883f50a420f87c2924b24947c54937863245fa454d32705d9221e4d088871ee60a4c86d4887852a0a8479948718c2a11aa3eac72b0c5919de2ff84010b8a19b48a7925e8283042c0d28035126e1f540a0459d811e19da0cac5c50bfe100429a866d11521674438888703290dce01a8373196d26a614f89a7853a3dfa4d2c98b06320c0488a49a386020c3487849a19e3641cc14d902a933f0a54824499d8326063c01445118a224bea4cdc21526fd22c657b88b11f252666956860f0909265e9ab92ef24b526563cd856d0b09264e2aa896e93230c9c160498d856217824c4c0ff040d261e37b859f0d55260e26284ca930306dc103497f92fe260480584ef1fd5260626b84d91fe925fe7f7901492fb1c541e0875492f7502c1b2923c92f3193c250875b2b4925de362957882db08341a9816c92eb085c0c583bf03a525ce1038819244122962e88dd9027e19e433d88a50c8108de2e4823692df1e2cad34185841a0eacb56818492d71d6c9a249658016000c05b4963845a1ce43a08637254e16e24b0c7a10a5e38124afc037006a3e424adc02f01de59620cec107033a0502340c68104d12566307828912af178497049538cfe32ba4a7cd3728b519de45b80371a6d0b8e33b82e29297529c2d0927c928f19b4a1049438b561aaa4a0c087051524fe08b943e927b0084146493b93920d1c4e6493985da004c9044937a43222046af4935852a34e2499c5cf28f10656b63800b032924b60088021029124a61ab9380914b)) (q (ReplayFast.packedGroup 6 0x2f8c71484431c3d2f8e222844f1ed518465f187a5090a44bc67e8d471e66184400c85e2909f108c427956497c71e941668d471e660064139931110ed16964f18a2d0aa628ca203cbe30b4a101a7b0c56d25b13d6e79c8c648b1314c42c4454397c20d3460145058a0a150a7a8c01b01d655ca7a6cc43003e0a548314c4f83fe07e41ef8c4f03a609fe13f8d769e7f3cfc4e24729aada4584394915889331e3c24c4f478bc2120a7a1c3b114a51c7e1c2871e9e7f512c4f84d239a66348a79ec5032bcd3ce63008f2686972964532834b14ad3cd672184f51ddd31feafe960913c131f663f8fc918fa3f625f1d13317c63a6a799c8ef1daa44bc63d4f31a6220f42054c20101513cbe38a83c69e5b0b1c2f04f2b809e4cea793c5c9284e08f2791ceab063238da78fcf1f061e0be47284f1f9d2e0bd47334f1da1de411c18191368b3717242cd483f8c022c121afc35f107e08ea78dc79b0e9e160238fc6170e3d3c5eb178f4e9daf5afc76b4e11aae60bb24b3c9671c213c5630085969e2340b478e829b20f90a1614282c09e07196425280e92d213bae36483409daf131421094f50bd60d0268ac6591a293b4608482dc9ce739cc775843f1d8539ce2268441234d144619e8511067534867398d21053e0a548634e739ce6420a702c44d1cbd345607482c09a273154242401d9e4a007481a4c378c462b0a4c1c98327cd1d8e8f39497022a044c55e8a828d3f1a7c7028d1520a10ce63118c3685770fd41f98381281250e415d87870672337a34fce051a261d8a34cc09d0901163e34f858f0d3123fe311878d11fd1b6636c8f529d8b36cc6ec4ebf81363ad615a95da9ce740bc14c90589cb31edc9364d9b8d86366a712cea50e4a3aa24b3c96720b20c2c8424b9b97364112708d04b22420c548aa4e09aae60bba702cf47208a0a848934e018f6e12726ffcdff1fd9378618090f897232e446f08301063242c26ffd0670602441a6fdc29d1f0d34367be8d0d23ad37e6b1591868a83122c242854110e137de224843d1be33dac83582a1236136d67b2829321a1356e21a842b1ab536ce2d78db296bf37c46da9201180926a6b3a843d23ed269e4d38b5f135137d60d28a8e99d333a42424df38082099c4c84df1a7ea36d26f7cf9720c92f36311935696bf0a8c5af476d9e221db2458d1e305423e221fec3fd11612d865e68b61168e0ecc5684ded9b264172571c1fb15c537ae3d08de988f6161a652c2ef261a53722f8c91f0c9a17c2651d15f060643ca4bfcca312fe13cc6524de58f421e6c354485d8f4221726f0d0232069377e7ea904f060243ca320c5d113661ce43204dddab0a19fc6a7c11f0236353c1754dd78f2e1bf26e4c5611b1136bea968dc91b5d185698696b28c23184430a4dd388563fea6e7ce0f27f219549364dcd86b2570a5d6c3bb075e2eb26e5c6170c261bba6dfc03f1b7d3726a9694df09e2477a6e3c79717ed32ce1f08cb29b8b0e0ca2482f0933316a42d085af1331370e29f96889abb00e46ae4dbf806e00ec7814125804e029c09292949b7b1e043be868b0f6d36eea1184849b6f178424245e38bc6122a26bc4d72395049609280289b6b2bd4586839b15f136ce2d186409b6318342414dafa36613cc8d64d939b260c4c17d8fc09b2743fc1808fe299af3c1c01a8f1e969b41dc88883011ffd2b8e0fa81d292c700c4a0a43ff8c7e258a017c4e1005d01761ff805c87b308341ec410d804e0432565cae315952bf657e8b4c95c70ea457146898406335a0cec03503391a063448680926b172449a46e58f261b92312c7910c4925f63438d928f3b1e744be491f923e0b3400a4dad8b4613326bcc3790b461684af4828c979f090c6bc47238f1a1c8a58ac40116290f662ba8bce86e30f641b8418f84225272092c18f02492d8e1d78b628b2f0a842cb4da986260c547ec45e38bc612126d2c33f2b721b82678ccf1045a0cea556caad15f5329626d8ca5234506463c581908fef56e43fb4da386ae300a6d0c35506a62aca549c359069e2a4a62ccc59224932de65b932d24bd367e0108193293d367699c81b2851f1eec051828e99474ac465192bd12fd3666acf8a652b862d2a6c5c42f22ad26964d287869b072cd46c58b2a9aef2d0c6bb4b4d9b06488c5a641e5875a07926c9c37d05d5299e5338a5a93370f444cd83c89b170ecc5634d878efa1d5a533ca6707662902080c215018e04026c2d3a1018e36326c1c3ad07562b6a4ceceb5089a45ea48ec91d07a1253e01b894e903320644ce4d81a73e132c66a4d7998c64a9a589c401162535d62a383c89ae719a489794f09adf363424385e1072135ae01381d903b6010c40c4d67852639c20a0c4db028102a60fd80a90dc12bb657e8ae507622bb2650cd2919410e8e1d18ae49acb59245ee82912c412b8e1cb83af15c5358e1c7818f11520e2a3efc7df00ad34ee50a86fc99ff17443524ca199fe32841498d3a9abf031c65ccd8d197131d67b8829321b12f162798c7496f306349384b1ba47e2f12352d6b30d4902465bc809116352de621e843316f1357601e8efa9ab7434c1498f6a9ab310f491b46cb8d9617c26aad0b51e920a4c8234d4f87be081a3a9c027002e1d4a6a5d64905325882698cd31053e34c414a90ca9a931e64334877d2ca9348e6918e649a8f1de43c286689a8b) (q (ReplayFast.packedGroup 6 0xe745a083a287cf0f9c1b445078a0e365a38fd3270e3e1e1a129c5df04a5243648688710ea145ee3b286e295bb2b741604863ab4a218c43e516d907a109a8b5c5c920bd45965ae84a7169d20de41b923ca2c7568c5b88b34a2b3558c8d844dda23e44a426e911aa17708b40398028a09b42ec826829522b1421e843829521c935066a0844d230d456e2eb8c54992f009c64b5131a2622c0c7e95155854639528a6cbd900be111c68549438b3e250a8a4c0a30706354c70451478bae4d9a8a1cf7d0a313ea67d482fb062a3a5a576cafd15d937866f09054a26b46c42268ec89b07431ca304aed95da360a6f6c2c907a1364e5ec805f0862221a653c3112869007e831801f0526329a3facd930fea37b25a0cb41073e2b32896cda705823454af346418ef61dcc320439d873a0e8a895cd0b22432f6421d8886a187369c139492585260a54492505f8b7e422c2e2908c8b7f170c2df85bd211d1c6e9cf9295051a1c6c2a24d3d85463c82685d6431a1634f4b214beb840e55cc5f5459da2e6461c82e859d1ebd3cee14a8f3a83231d940c84f1b852a430a5d6cf1b24765a1c1e84aed975a2bb2454d05f115144560dc8142a227025c0755103a0fe4152880c6cd01292a5ea288a4a95132a2454b50fb89b644b287cc017102a025286acbcf04bd27962a789e4a16742cc4c250c982924edc86a4405902a1012848d091219247b41ef932697a3042c26d8cf8815302a45df4aa395462ac425589d0942f285c4eb49c997a22722848d36f15ed3716252909097d7028c6e249638b9a258a2cec2a10b392d0e5f58b428d970efc99146138caa1b2a308c7a10c210a163c7925c81c3038414242bf8c260afa573c23115cd26c600a82cd13611b461ef86d08d8f1dd4363424b860a092a684d3b51a11307e1168c1e832b13640ca4c218462308247ec3ad11f91d4e3cb875291270d1444950f5a6261e74a3050f1a1860a4c7aa50c995ee2a448f64bd186b22f427bbc6c921913c267848f8509c23dda877d65b1ca928de01b8a3695e70964160439d876a2b2c1ce8af2a1c3099468a82cea1b73ad43c34beb87520e741db8bea9273175449c50d98a06213286ac1130a3143460898cf0a19b15bc0ed50c981520cfa863c60f2b7a4c4a49ec93d0f0d431607482cea17f0da447682ce9c23183c98995a51c2256f285ac26b24d52a663078a989fcf095416743a395962e741d18b2a878b1e6c2b183c4857f0afcad24b9b84aa131257bcb9b1fce42d457b8f92a16b0c2c1848fa097372e6c6d4cda920a60c5c7c84f7d8eea3df264bcc97071d3f9e1868307061e3f9a553caa724e942ce572835914892c465d48359150124de49b8b112b5e3e62857c4ad095201f455450ab9fc22672556caad130942a65608a4f07662a72813c49d093e1ddc8134205840a1e14250509fa312113475e4fe18892112c75c4fdf9fc2416c18c9184926f3f7c49b9058a12f128424f8655084d26ae4d5808492fb25f4aef8cb4a12b28bc2538a26a123127424f806b2bad4036a70844d1ac1314680691d509c2472258fcc51163e4592841c83306d141f62398c22a0f3070c0dc923e9ba710fc6e9507380265582836c8a70945419e7ed831922d5419635c81512ad1417e1ef82e8a0833fc41809108a07b179c9fc50338f364b9a817c90109ad40b618c8c78a05710bc7454fed9fda10fc2208ef6a04f07dc2c34e73992e39cc1738390a04b271c4ff89df141a574c50242ffa07e417417f908c90f7051c43d4033806600f47175023838a23da80ecda72456502a5f4cba717d20e7c57c4ff58a06132a7f7d47d19c60da27dcc1fd03ee074a739c1fb06f60d0a58cc92d02921b8408b834289ab3ee47394387865e0cc41c384d5040d2ab658c8aac9fdb3b2c22691b2914f038c4534feb8f6e1b2a5eac77717a93f66ab9890e8d97107436545159efa14527e2c08d0ca13ee6225843d08923b1a7dbc71724561584b004fad887e110476f4faba83211347b341818bbe06027c1c70f0ea93dce7ae8a910d0e4df21c3c207070e382257fcb0913c612ac57f4ec18dc20d0a44ec50311391a163898684980b2c2425689e29763068c7c1438b87162ec41c444d78a5e108a257c4d7095d2a9eb2e8ec109b23b2a277d23123fd138eb478c05072a2fca26bc4e309ae13bc7b944d789c6135c8d544d18eea3eaa257caa7095e46bc26891cc9f571dec3c089a49f53399c17f8e509f4b3e7418b908c9f2f131c986889c9eff3dfc53fcf9705fe29fa7cbd11505f642127bfd17f21f60c0c82c4f7d8ef61e043c189a49a9f353c1764f7389b2466a1a5c34b06920d5c59f4f7186223b627b3d1d1233e401c26e8ff09db33b64af99197087646ca49ec617070a24f44874c918bfe3c9a644cc8919223d9c7b74f6d8dba1b7c7c44f69858e529a7adcf5b19153d9662791e6846f18b42cc82369e8752ac4014c4f8026546a5fbd5a519bd184636195648b13162430887a5059a0054988863d0c7618d45fb8f6507a218442c482cd002a18ec31a87a517ee3d9431e827327ba4f7c62788a495432a847a18a4a95430ebc5504f658c7a3cce1ee88a48b13184413985d5059634fc3d282cd002a18d453a84c50d920d040fa8588805f1b6c2df802e9a8f2acc3bf835514f530ee3d288c10cd124ee49d8c0e84fb09f45df4be39876) (ReplayFast.packedGroup 6 0x23440987c724aa327c05d83a71a71187e30f8ef71d96110c777461f8c3e111422391d88c3f46cc22791aa83bb1e1c609934903b915de6a385771b42368a2bbc98506b22e9a29cd0b7133e44fa291c7590eae250c2ec870e84af095c1674507859e140615b827289fb141c10341e983d20da227bc03727fe5172269c5cd061e1a5c11d445f8dee4d9a20bc79f09f910569fc90c287df0a4c85e43878fb61b7c36e908c84ef38445a090c682e73c0c16741078eee07f40c58adc81a72bb461840b9870e353a049c403128d01ee0bf927e80f3290403d89dd059201e203dc079095a359a03cc17315a6054c0698acd0172277427b807907de4d743ee87e1111a215c280841709a61054567878f09462b6c0fb934080f313dc22f8ac502e62b4c05c89dd019e08441ed81530aee24bc495875f0ed61aec35e84d310ae216c42987e103e2207447182ad012609dc108815329b24bfc083807900f61eb49af40b9859a2b5c0b98ad30a4605cc5698153158e02e41a98be489fb1bf433486bf0d82247a22fc2c3159a117c27bc353158d117e0b98ad30a460b144ee82c3159a054c9ae87e110ae20e41638ad687df05cc56982778a3e2b420b9c17315b209dc39389dc84ef09dc2568ad684ef05cc56c80d30a5e1b0c3d0967d0b020dbc0fc96b70f0e23bc6f386fa82e709dc56d817315a109de13b8ad7095a4c3c4ee427781a624120b9c45f159a1e4c108835907de215c46a852d04ee113405c817288bf0b2c56b84ad1ab9034e22f8ad90f0a1ddc321892f1256001429c8acf0c9e196456b8ac5095a1e442fb83db13ba08749c892e7261e14c42b0851b15a2153456d8ad50d1e1c2445687230d6a1ae4359861f0c422b243fd816110ea536c0bc84f711b2234c428881d25e2507422c80d3256913de22f8ad90eee14e4567864f15ae12b44ee8ad1261e2b6c34793910a3617dc52086e706b213da22fc7850eee290429c8acf0c9e195456b84ad13ba08749c8872725ce037c9878dc908be146c5698ad10a9a2b6c56a849f02a612cc20a8cc109fa05e4447889524b514e625484a710f913de1648acc88bf1964327877708be4e5c97382ce88bf15b456d845f15aa11b42a68ad1148214a424b85390122225c297888b15a612cc27b8ac68a732b44236856d01222b6c2978ad308a6117c56a87090a71359e1658ad69abb0b244ee487d95ae0b344ee43e997c647d443e829d052e0fa42279030832f065c3c34d5385d20bac0108d529a23411c6888f489a8356e419e867f0b7134669ad90da97db3bf478682951df52dc66df8d5c910f346444347338f1e1cca55ac1a5146d29f63bb8d86881f13c462541218242103a486c5652725227e3c383312d7114de130858888bb181429b889f242a1172182c3052a2123e603280ea90fb58748fa481b8f3615b431f8f8288d32ad41f4d0ef053a359a080c8f7084903e626b83e906ca0b2407c91fd10fa0b1423481011b0a036423c857310b23dcc59088f889af11a448684d7103524361f480f908d2073c26b8a7d0f2e531c080848701b2243253ec0f908d2073c26b82c907920b14a63810126f6122c24380d910920144573939f10e235ba4cec571028d21f607c8469039e06ec07c8469039e0fa437c92e687d3135c1f4846910371ac408043e9859203e4162826509ae0fa40a392d70372051c0809619125a2164a638369059a33bc3b493530686045c9aa881b2d0a577476a4863818e1d8a1f4c2c909ae03e41328369028e4c3c2b7927709161dd43b9805107d22c6226bc0c70ec603e2234c14701f1065e30b828a81f34c3c1358a7d032e0b2413282c510c60ff407c89b7037624dc1b4856108d2147207cca7d032e0b24b1480db246a2fb457682cd1a8209ac53e819705920994162962901b648d45f68aed09ae218c1fe9629043a2fb4576961906d20cc44ce876d0bc221f415f8487070a03e24ced235059a45945b8909e90c72fb45768863136e06ec4ce83691f6e1472431d62901b648d45f68aed059a218c6a0d685084a30f2431d2352c5208746c69619059a32e43b688630bc221f415f8487070a15ec62e878706620da265ccb31094e2cb226bc4d7187929f60cb82c907a215bc65c48f9ac9235946bb48339836062c9e24197818e065a2a2c47d08f61d62290d06720a9065e98782c91bda065c07e8aed1bd659220cbcded0a4209ac1b4832f157a03d407e914915da1514b2480c115da02ac166847d08e211ec53e92e71fbe1dcc3bb926d1066065c84f8d410e4a40b42538b6e9067047c47c95f48a8b45245768545032e592405582cd08fa11c423d92e70eee49b45768d411662129c8164545823e030447c82ef03321a1c2b0854508e25922290c2c904d637b41fe883304ca2bb44ce89b706d2261438b8520906746441b28265106546466f6919105922bb4b24519188f60b246c48368992f5a14a308c969a8335046914bed842a2fb28c7c7470e7e18dc4d24e05ac82586c1508e04a31b25bc8c1c76514c145fe5ec844d1a1545f68be844d086a3b4a8bed1bb086e3bc2663d17d089a331a8bed1bf086e3bda843d08723b940b65ab8b45159e2dec5a945178a2e1474615416380e2058a6cbc50b0a613356685844f17b12b8e571887d15c64dfa5a0c32f2292081a565d02d1db1255e4ab8cd4874756dc5a4439d9596)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28a5c7c049019626060e08a3513012c66a608fee9543168c73946c78f061b1a498c931163114162828cca8edf0f7c6b1428f8bae1dba117c22f051d1d8e51a876294cf2a845334017802e5a924acced7179109de437828a81cb0cdc69480a30c1e08bc31f92cf17ca52ec39c8b8f01ca256410f926b058609da072c79b0dee43e40724959866e028c16782b50a621e6c31f8d290c1e08bc4ac89a498430824105820d13992f962b6863f066e34a4307822f12b22f946e38c2118b92f9619b863f0c1e08bc5f28f7d0a6114962928d251a4d311e623913d086e3a9a623c435089a3a72610c2b50c1e4a646104be5814615b49cb879b12b20b3c69482b50f0d25662b68958973b3c245ce84bf09b63dea5cec4d909e63c1252bc4d91c81256638a8461ad524a545f29462866f1ed4a3081bb8ba61352051c0a3261e5a149c881bb08f21ddc230851281470b14307833728c2174cad2968525322564b14860f0516028c69482c90d7254c41e88aed0fc91d3e8f785b904ba0bb219bd0332532183cad28b9d14ae0a2c3a790c7014658a41f086b904e2058419b8dd70a61295e307828b00421d3c8638b9d045e0bb42d5881a92b30b14623969512b221642b7937314ad25662b28958988f004442c4bf78c1e34a45fb4c21851617845f2c0112d2d2e3e6948b8f0cfe0ad48634b9d858a52ec2e89461173a4d9c6c14b9d8e9208bc2e887970c1e1ce487c8017179e2e746c1828b00220084904958506ca09ca5ced29927723d1a595d59324d52c863cb90f91b8d2b7656e9103087e196a56ecadd20fe0a4414e843f1e6d2b76b37843f21e1196e7909031052e59ba304c6090cb50fbe1f7904e82db08441d5966102d92b6e1c981db16c12b66723843f1c75261e2d5898695af17fc655886d243212b49244ad5889611247534ad39fb6195621f8fe2840b167c32a849d094207dc138841d0bd608142d587a10f0e1bf42c3873b0d592b4614a90c0959b0a547d845e5863246ca20ec65524da12843ad81f7083a4a3c2f2441d8caa127420e853088ff2ffc23f8fb895930884628461ba512230430d488d911a413a25fc4bf2b2113e615889b4897f12fc7878ad1159a392a25fcac901da2b4472584f9203612fc80c826d1f42170c67995551f6a03dc07f822f0c1e10d42248ffd2022373c162828f18992b265688ac91c9513e625f900115a2392c1368fa1006e40642e182a10fae338225fc46f203612fc2369014897f40643308ad11c9609b47d082a1008e516421a85970ffe200c7fe85950c02220492a80691f6a18b4224822f014e404401481030826167c9fc93fb09f2402c25f854f09752b462269018959f282c1e84acd81f62b2680c86bb086a3ff2563c2f50c412b168748f890526423252bd3f30136120a4bdc1fd03ee0752394d23d184213122aec5d100e617bc2138509084a503411686f3136616e433d867f265219644bd44dd828e15c4683406d9b4e3454036912c845308a4a1d433da58e0cf2072d26b059d01d699085a100ea57340e08a3529524b3c90d40759eca072c85a826b27ba34bc9ef93210b463d9413682610b120b3c5628d15039a072c3ac81c1036e066c2d08a3500924edc26e801b120203944c880750efa2214548838923fe29d4124846b0e52157226ec049276e4f7469793df26423d9413682610b120b3c5628d15039a072c3ac85a1002a00a457393071642092426e8a7517fa295a26ec7590e521374892948f224d1576891911f223643b42ae911c958b070451a8049012e236a52bd1ff08d61202520c7750ef61e040ee45b58ef216d251ac77903f2051c0e6858693df514c70347298e5244a48918725224d27764ee89ef018e085420985a70b3e28d403495132a62061c6b594db08da081251ac0c70826168402196950ade56d494293a1090e1ddc4358a3493df2774209859f039e085402192e71b121dd43bc853111b6311c86449dda0e64db21d2cb2d095227b2124cb4304921c846bb83a507622e724d6d25f011e4f8a1c4c18b1ee60e224cfc49d057e127a4c4c2b104e5251e1398d2f0b1124bea9f8484925746848da84e11fe5238e0fd81ff19bd045608a911491b33aac1818e8481734c9c05c427784ee5182469c601229e51ea456c661209d225e01b82a11a6e516244ad4b715ed223e57b8984911b10d482440e18b72194c070488b965e1a3c59a487d8cda52ba3f3c1530412154403d81330fcd21d62e48293006e0c1c1d38803047905ae14e8037091e023c0b587c30f96486440384590b1a08f2289c0912a261352268c4d10a2520e6010801105022642409c5d729451fee0d180788fbb17446b695bb0dde50ca361c2cf07e209ca310d1190c421b0a3edd0f5059d1eb60e693968c43188488c843f086a442c88786bb808e517a310d1190c4210d488746218d76188488546bb887e4462310d119089a3a5c07686bb01f609c416282c91e8a43dc310879194ea1af6526833c8c431af482191190b86221431085e12aaa42c2095c4010076088c04789ad0f861f143e587a90f56201c0954723965655c452b46bb84ce1aea1fdc5ef00e60fec21346fb93da27141a489ee8a6f09b429b46c3889a3a5a29bc26b0a6d1af613686bb9d2e113488c46b981ee262234bd4590b2e20042c8943c8c4301a402384130b3e10949368084874f) (ReplayFast.packedGroup 6 0x2f3a1d3c0090fb90e1e27484eb097d0dce1b5950e86db0beca2a4363a6ea17844cf42f39fc60bcc2268e3885e719547ed82f3086a1aec7ee434f852a51ea179c2f3069e38e2179cad306c63f9407d8fe31e0216f4330826d27723e4c13884bf05e61a5a1b1c34f1c725994569434f889a3f8a179c6db1f8d0b7e394940a81f3002407c42dd85ba0b7c83082a123150b7e14e82a3211d0b767928f8b053e3d8a13bc00904ed055e18382f306123e3a068d2fd10aa232c42d88510fe2214c3c7820d07aa15d45dd870916e64bccb0b836311ea00d4200808f24be19b40858cb7116a48644408cab097603441ec84fb02ae22ac3d4864912e10b5ea95890485ab066c1a981311b3a2fe215fc4a90b050a5e2a9870902fe083442d88550fe221444658b7303624bc429d87332526042c3118372846b19b4270810b179507fe626872e832f0e1c451904a827704eca398a8b069e1dfa09dc543156502ce00482bf032d00266318243016604ec13980090b6a02cc3c187791a6a08d41ef83e107ba15b40ff42358ade16d2101c3d3100a22fc18686db09e61c942c741f98db612fa0b2c805117e21f209dcd2f001102ce135800903f202cc9dc82d6816702cc0fc94710012456c2eb93b91052528c643934b18b6319c0088c570b860c0411d88070f96059462b800922b6316c1ef83e3050e04ec1e58c6482cb00441ef83e305aa0a1c10140b3801207e42eb83df07c620a4a51801101660b541438203197e326c0b282911941080e1498cf302ca3542059c1f928e202ca09dc00908f2080a059c0090bae528c226803118c600248ad822507be0f8c6758d6919760c0408482350ffe201c3ec87cb052e37f40d293db027602cc6a694231ba10a5e004847908da381c2288dd083f307e414b8271191d0a5e2268e0a83f30b7416f81f904e2321c01882971c0e27bc1d3836d23e10e9e1ef83e305420a5465d93c51a990db616f880324aa201c3e580090c5e1c946fe847b08da32ec9fb8dd0852f0024694847d052e3534aaa8cba852f002423e80ef197507e613882dd052e07e42268c57074e316c18c89c1100e1f2c2bc836d191515e601b80091a52319423c829307974f6c0d28c82874f0024a338c6706060db4b4a8c8a86db00dc1ef83e30c3a198415084511eb6508c63b42e1905e53620fcc0090ef207e46f442dd84e20b5a14bc009008e0a5c16bcc5f089a346a14bc29700121e143bc866908de0024023805105ba1de43c286691a520b5a16ecceb089a316a16bc2df0012011c0158c63044a0b5c16e8301021208ec40482e10bbe11346478c7718ca19bc20086070ff90b860048047009a318c65d8c871ba2353402d829316290b7e2e1940e85bb319c2268d6885af004c2bc42d58012013400883df07c60a8414a828719350a5e0048047009a454c9de41ff879607fa127c401011e1ec211cc9c915122aaa101d153277d07fe53a827f1ae1074e6109605152d043e034934c816f173c01c91f110064954670955480af248c16b841e801307fc3ef8c8704da002402b8a35197500260ff87df190e09b468d8c63001233aca3382711ad235f419282f5016e381c15083e1164d02de0ff87df190e318c0048ceb04e235f408794671ad20c9413682d51a360bd446887ff2416018c6e08069100e1f2c01c820303f20f8c5fb8d4d011a0a4c05b80ed269900263ef810f03fe321c1368d1b05aa080c1ef81f907c60f740048bf703a63534186808d052653fc51b8dfd033608e2004c2d500721f7c08781ff190e09b468d8c530726318c70389ef0542553470594711ad20c040848b7518963c9ca7f92ed0ffe00246fe878d104e333c33a8d7d250e0c94470824f05c20b7432386712755043e08781ff88820b52087c3a71a52043c3ef81d3990e09c46be410f852e0d14a2183a705aa0f7c0fc81ff07ba1f7c6c88d4d1a360a4401f91f10ffe201c413886505be4fa46f18b5b116602ac0878dfd276a50ac3a48ceb03a6137c5af42df860e35341a28c631ad220ac192836d0b2a0b7a3efc43f05a90a5e16a826d052e10fc643429785aa09ac14b84471af90a5e16a83a71a5209ac13687df088e36446a6829716b632ec51a8c6307be0f846c88a851a991f7e6948c6307be0f841ee87df088e36446a68d7d0ace4ed49ee9471150b33ac6b48169064a2a123efcc6307be0f841ee8c6d18d631942b393b528e2319c192836d166d0e9e16a843f05aa0f7c1f18d911c0e27bc2e38d271a3600fc14f91f1100649546dc8e0b0fbe02ac1d38dbb1a99349e16a826d28fd1f7e3ef8a3500ad3496084813a99e708cc14e8ca11b293386256925899971744575873718253306281944c85330a6414f82911f650a667cf82991f192496492963e9763229c24f4b9197224612564cac9034e06947af4ac997624602110cac9044213cc26d91ca9723069c0d18f8480130b54275800895c711f423c81db256e01e256cc4411ed528e6b25844d15b115462d289e90aa228e2493cfb915c52496492829f1e352496814829920a915265c88925003a152414d8926993f38548aa8e6498bb191c1574c4d8eba45ea201d2af29910386209859f27f5000e001823c8047008c0704229880608a2471c1fd11c501ee2a8807a8ec30f7c3b04be5843a37aa3d9ca350f652dc62068b709793183c96740a3859a)) (q (ReplayFast.packedGroup 6 0x19fc9068573083112de03280671391000e18a85cd0cda12dc29a88c9119e22044048003097931461f18f9b06224222617c0c9018630ba626c06b222530be1ea8028984f309c22284431de9309e8d8844f1d9130869dc85dc982738ac70a829f1c392fe6a8c8b83269a01945c748dd8b9227043928f4290fb20142ca924089b700c4b1d44bb807612ec46e41e1807607820f7c4d909b612fa0f0c9c1100e1f643ff8881063207bc0f08553245d12ee4e08805117e201c3ec87ff11020c642e6810b0cda07bc25d922f1baa21f25fbcaed26fa092244cd51900825044a9288990cdd0f8e18683e280df01ac0374bcd97121cd40108b9f133d1d1604d93628e6f2a5c6ee40238e96008c3a2874d25cd156e02f843f1a15008e00b80230e9a122a118ca5114960d5452240238e8a1cf42b8867f179a0f0462782ed0e6e3f9c16791010462175c01195e0846315c462793ef0e9a08c45fb855b09012fde2b88bcd189e0f0433f82ed0e6e3f9c1bc82cf1a2a4fbc3a2873d17ed1cde33f8571189e4fbc3a687450e7a08c467e8b850e6e193c2eb84810ab62fde4558ed4979b19fc2b88c4f05dd2e868398272973f0acc1434b9394722f7418996488ca70b3400a873682970a9c0a58652831300440c44b89856a50e2002c00524392e1e0028ba086e300141b847f9800a1fe20f8c00503e122be00288ae970b1d1439e85b49707019c9a640098e7200225c0c2671da902e605c83fc96ff5394a898fec96ef17443a086370f9216e25a0d5bb0f6250ca591c7490f624d820eac21903a92b7e3a58ec49303019c03289808dff14bc3d086fe94f70c34a7f49fd8f4256d24f7d37f134901be037825b13dd138e2718ba7173e0e6c5de44399fd210e47f844c38d1a2582068c92913fa03442548b8081a3130c5c282cb16fe193c5918b41120a2e245bf8b85125227f498894d115be2e0c5bd8553015e0342261c929095a27f2022c02909860112494c2c5125129b630b87b094832904545834714f5228e64a88a294830d4c1a68b9292532c8c4948a41059a2e143ca8a6d04222ddc96d8855119636246e4930f0a9a2e0c5e68b8896ef29045a0c3a916ed24a65368b870a5a0b345c285f714824c3c5c4892916ed2cde5dc94911865290616482c516fd261e1a28b9b0275227e1bc889e86bb17241ae445584e2479200bc98708aa1e6c2b69309002218f440984870b0e07cc59b930f002a24144778d730c9a192c0a680170dd5261e3da845516821bdc2988b3708be4c3c00a95950f36261c52083690e1e16d45f58716973b0054167865329152d0622a8b410e7a34bc59b930f002a56543cd8b9d0f6a07741398beb85720b3a5cecb3708252dd6697827296bf4a542434b41968234bc9e084549683115459b930f002a15b4aca879b059e0ae412c87290e1e0ffc3ab4b338eb23cbc3a842219666088480284be95e74954930445585ae15c45798147166e4c3c00a856d2b2a1e6ca5188290826003c0098b5f0e2a1d543a8863708de03942c3845503e607d40fb891d2c02295c5ea878116822dd428c4b41828e2e74077898f097e2aac5a08437089a13648dd4bd5996622a25afc5712b2a0f1c5af4bcb97da0a6c1508f8c9733195c1674913995e244c25f83010c41244e181891296eb0b3c32b875b08492dce03682ce95e715b43cd95950ae22d7c1e387150ea211bc987863d059e1d6c5ad46578cae2bca5afcb37261e00542b695950f361d6440d8f6117aa0b3c2c3825903ee30bc57986bb01c92d6e15f909486eb44e41ba817d160d2d06803843b1fed295e93984bf14ae391259bc63f0ada1e6c2eb87510e2a1d642b89595078d2cce1108c51097e13648014205840a4fe454d40098012332a520c00914812c9e004922089af002426b4b1b801241e2437c00910dd077600481dc962b002481746b980121ae2268c00909a10aee00482ba90c700244314ad38012346255ec009231d249e004892692fb00244be489f8012227a555c00922d92a5e0048b408173002405c412180120482544c00922912a160048f968e3f002438f4a35801233fa4f7c00917d524f6004893c93930024811489d801222720e2c009038926ce0048fd88a0b0024282428f80120a3a4d2c0091c11267e004957292e7002466d4641801219024b8c0091b95243e004924a8c2b002430a49018012318247ac009134923c60048cde8d4b002435248e180122c6a46dc009166522ce0048c689157002463d48a5801232d2377c0090ddd228e0048b98907b0024613482f801247a2415c00915791ff600489728fbf002445243ff80120ffa3eec00912011f26004883c8ee300243b847b18012304a3c3c00913651e1600487c88f07002446d47798012243a39ac00929b91cce00495e28e530024b594675801256aa338c009264d19be004923e8c930024478464780121cd2317c009243516d60048786840f0024103458f8012323227ec00909f9160e9e78989027e529a2bcc00904be56ac07e93ee8aeb30b461a8c0116f62c222a1c009261a5ada27dca650bee298a217c2f5061a3f047dd842f1f7913a617a830d1f810f8e18784be87c3002465280211ea10466108811881d70024a1880eb11b50f7e6818eec87bb0fc417941818b8606021ecd34d1d550f5600982e51b490f2e2e8822d0cfe58542dc87390e82) (q (ReplayFast.packedGroup 6 0x2ed22d3c2f91e2515f6297872c8a9314bc9cd44558f4e087c96b8586874b1e5c48d85b4815b051c2b8813e805747945b884e708aa4ee41d2846d110a00ac93686bb093900ae8f28b7109ce223c44583a50af649dc2be934100560b243fb402ba3ca41cc8f28b7109ce223c44593b908aa0e945fe8885119e38342bd96c3005615842be934124ee0214a8c866f033222a45b884e723ca1fdc935837f140647945b884e72772244c2a480ac874b233c5b884e723ca223c44593b908aa00ac20985a3110a2ff424383a50a5e1e84973858720e64a7cac143a58826169c2d087a125ce1aeca8c907320da11aa056cb7109ce47949dc83a50df656a403c83e3015a3bea467cb7109ce59948f2488f88aa146c5b884e718424792445cf070076335a440cb3307a11fde57683d10219157e2eb867f0ca5139e6df8f19006a3e5221ec0251d5208cc14f84091d321fdc4408e37087a139c74d84eb1895139e01d9639100e228404d85c908f65784752819b09ce157c67c87250206042475589531d0910f6754823308120a7c74c809b004a03d407e82c5294e238c21e85a91d36013460f8272910308cc2048ea9053e3a64405c863297d1fde4518e85060212e6a568194814b03a40fe80151b665a142398e01093a17444428531097220dc26686751741028605080a5040d1b1636287f68a87150c26647db81be53a4041826710621fdc23190968ea72d2416689f08d2f56a444046178c2e1f6a2fac78f0bea1cc232dc2190ade075a2f9c17d24c916768b1951c8a8b59bc32d8291053a3cda1e9c49d1762045c6de42dd8b921a5a0c3c0272556026c0db81c115ce00a460d82b30c5d05264608de50f6a1ca420c41378bba30c4447410d808e34bc9dc96951052167c2d0814905e604dc0c3810d27f203ec07f827105920b143b688310d3e09dc53a95310bb9061e16e8137059a03b40a482f3008e5a549dc8d2f01f61db48668271058a2bdc2f08cc9030e19842ce42dd826e05241798047021b03fc07d8081021a56a209bc271026d094e9c59188830f011cb4a8ca4826f011cb4a86bb194a04dc35d818708da34bc129905d086a415a129d3b90bba11ec697814915ee094c7af845122e5094e23d80470da620a42dd8661086a1a5c6508f56830f05241798d2f27722bdc09b8bfd008e20a42d0859f2d2a1d4c2dd86d3030e0b748c0912304a6416a16ec72509e62ef2129c14905e600ec69793b9008e5a5441485bb026e1b4c0c38af71016080c0b287ff22ee099c84d857304a643f20c3d18b2252462483083d310021ebc1338d0f214104de697814927722bdc179804710521684b4a813708e211eca8c936317fe2abc16e918b20c2061c14a90cf299608649bf42dd9a5e4ee4023969502920bcc57b813708e211ec2a2898511160b742f984ad192517ce2f98ca7208a44744e491228be741748b989c92301061e8c5918920c245d4330803b192104de69793b9008e5a540a48af7130a061c09b42dda30e329c893418785ba1a7c36d8df8826f34bc57b82f3165e005c4458b351ec6462c8308137119e01e48ba846d03b504de09b855523162e448c4906108da17cc2fb940322ea16545894149828e05242b7818682932e0c023808500ca0714023818720e605220c3c027030e4e82652d171086a461a650d3b91ec603847ac8ca102cb05944e04ca185e627764ee814684a7209c90583252986001c1294c9b85e6580c18682f7207132566fc8c8f1bf6422a647c29f1a79323633f80230d59208e15087b88ff31fe441182ac991717a430449198e7224624a7c94f259a432a4afc95f1171321e28e8024990700946ac8449226531eead48147032931de35495a3097d0c2e1858309097d0096921802522a2104c7514b03a2622c0c87d48d991b2394a5b1cc2d02fe2d8a636c52f129100ce01f803298d700f401d952092af15a44ab4c69ab16051c1794c679aea076a5f6c7930f1e31125e5cbcb17da3e7c1498fb298cb2afc03e8a3a98c7045c9b640bf817e1b8448747358b6a0df439a41ef83de474c2799008817302e457b4c6186260c5425f4c5f80760a7c189940698b703e41394c57852a3ce2629ce5d089a41ea60cc6410e821ca45bb4ac7861e2b1a069caf701a626124f2d6851b6636c22d2c79b0e9216022a8c5a50aa215544f2493192620da252cc4ab183127262ff88dc937b27cc4d2c4a916a9257e25382389217313c318899091d30df41e648cf8b920a8427b47db870a0a320cac7db1c6e233c4748fc90fb638dc4858267032a3e8a3edc44d1fa919de3ad87da832b3f542ef8fd70cc2113421a84491c6e3f2c7e880e127723f3c25f82330446065477f895f0542166c33b89bd1fa5065623d84711fa606547e649198e8216d2485d6651f9223a621f8fd4919f09b47c848c386f2244a451c3792996026c67285af173e0bbca9789a50026056441589189103051c25f48178d2a12fa3a1cb851a5517ae2f583e31e4517ae72994f71c5d10a600c8a8c867b48f421485eb06791b8e1a38a5889ff054c27f45c79a5e14da0ffc73b0e8616d2004c8170c6618e42d580091b8d039e25080e71215056e3c6815b11aa07fc37188e90ed6587a0adc78d1186239c0ad45738996131484c43a18c7e18dc45140398072171c40388030f96219492a83a111ae155469c44bd80a2) (ReplayFast.packedGroup 6 0x58b41658351068a07bc040809119a20b0c9cb80a5054a0e8c59596850c12302ca72830f14050e8e6748886854b27cc01040a5868a49ac1c9821f0f4e07bc0408363014a221c01084ad24ee4d04a68848500f227ec4fb89f508a605fc979889b0fe60a944e240a5a72e087c1a2808101222caca688473014a127a054c22701510e8625684a7143a273c1a68a1083df020476a8bf901520e8404083a3059e4dd40f78a0287473b5404095190082241c06543a181023b54a8c80410c8902a66e980a883df020476a81ef11321f920f7ced506260c24668826f2c5902a67f484351fe102061a88ed501f602a4245856f0ac209c40408ce9261e221c76a827101020b3403b82c90042459403c83a3094e18445ab8b5116a625b452e40a99daa09c404080ff01ee03ec16680a301060b2413383a30c224c3c4fe8d892d0a16cc23983a10152182c0f743a19daa03fc16683a1268216ca1d0ced501fe0b1416680810c120b241d180a301ee0e8441e85d117fa18444fe87a12d8607be0f783cd155d020643595350eee020423992e6810321ac3bb87812a6a3b5407f80f701f658b4041808104da0b246688363110e118c3ed87e924ee2c9c217872287473b54b16809104ce347c166895e86a309b476a431fa7ae330a157c0e1045f00741508f3a844f41cc9a68b1b270507be3dd876111c1038615783a323c6038421a91c081c3086c7c5835107720c7c209859f0b4254c4070934d01da555487582c503dd03861dc831f0436104c2cf9513091a54c42d08351008e12fc07091e108da471c3ad827122c252e43ff9219283a43ac04281ef845e1ae2070c31f077203848e984bf02163e2c0f781a5044e33e21dcd1b5087e478a113c3e3044d0e8e2a5835180d2470421a91e280cb0194033801901f62e3a18fd1db0892478a157c26d211d089e138916084371724b29420f8fce052a0c2c0271f0505b621084230b5633d20a9c3dd032901ee10c8278804300845b28a6302a6061403c807b261e56544fc8b4900fa05b4598418594c600845b2827b16da380c4838b4880f72dbc531802116ca01e41078b490746380c5b6807b16d253446e4818480f71e3c531820907da216c4288857112200845b2807b16b9083e10d8b69041e2d7210dc21b12e5083e531802116ca1c24339807d134903762b492e28043298c01080dd0ae2089c29789a516ba2dbc5b6868f0f1614a4076820f00fa0abc59e8b310d5204d41ab84bf06c250c41ec42af86a24192113d23b01bb2d24010857116de2d7406e83ad16610376010857116de1e3c10883ed10ae215446a88cb01ba089c1578b6d0f4224345b487310d2a2cc2157c35912de14ac8c1422781ba00842b88b6f0f1e08441f688551196215c46a851b0a5e2db41ac918c81bb00842b88b6f0f1e08441f68853103a215c46a821912ba153c5b4818d29a231b45aa8b6d06b214ac3478a610dce1b943b286b30d6a2cf424c81610b7a081c11392f7164a03740c2c9bd13f100860c2802107460f446344021804201e40c28b6f16620ee41f88c68804301e45988131030a2dbc1dc821f0f4e49ac1e78021167a0d2463d402196621b3c0b084c5247a008412182d10e6a0dec32182b9040e2c9406682af0c2220845b6883506ae0c7a4d2c2c913f10616598959516ba01e45a48353030a2da4987897393f253444d2491387e60b3a17cc91318260c3c17c45d58baa25ca532cabf186e2992381c8150e0525b63848672842f29a406841d7a4d6085c0c6896d129a075a059d2fd2aae4bca03dc07b0eca02ca4a6c1cd12992d7e2558bf4839b2d7c0e681c10a621be42c34bed91da0da25afc1cd03820124297933b0f0603d49889397217d105e442841688c311845af4b9f84d61db2449d389112600925b8c5e11ee91fee15187fa968711348af4537993214da59ac443004927b61c9937d168512be0a3898f05e612bc4f089ed075e277a4f0c3ab075201e2257ca0113e20ed44f04221895e33bc1104b0fab2a2cca2f9cac7161d147e647962a89ff09ec0a3439f873e17ca0f0c4d903c102ce28f84fe80730a6c01c409f813e02ca1a7c5c9069d0db614e836c8d831b0438142bb85620aea550c30b1b5116b62d68c20823b04745f64a8980222cd2273cb7109cd136e04f8b9e87ab00fc26d402180420f52375c5d70dd5238e0f988e291a707f454441e3802e078a3a7c22d0e9d089e11388d28a4708ac29147e78b562a82363c77b0d8d05b61a9816c8ce7147c3f3445d8ce6117255ec63f1579206e013881a9843167c7f5484f8f42213a544c1f31511230e4618af685f30be41888f8e98370654827831922bd304e25f862105ee244a605c7491b662c8e3208b22880b0b3400a87b1080922b6456905097db143c65696a0922b1ca430645a787e2245456385a71e49265e97e83b326720a920efcbbb03be265a2fac68f0be92ed6aab92fc97632f64680816917952e8604d95e09723304c64f82a1053a3aea59ac021013626423b7c71519661dba589d31310b2431c38a802117a92bce579880295f7009427581948cab0c34183865493030c441878f9e8e8b01043a294bf1302061a557d68504fe544c3f24a51981637345408355157d272610c856f252d254e109820f1539246e1f692db17d9233e528835315f5223e93b814691171ca46ec466f8f42)))) (q (q (ReplayFast.packedGroup 6 0x53e4838c0501620f943bf9595029e05bc4c7813102a505be58681311779053eaca80b1029e12b4519414f829e30120a9cb2f11fe2edc25594d1175d053e1f2877f04120d9c9358393016204a44fa862301621e345ad939729a215349808a2c825312b4058c02102522c245dc83b5016228bc057820b156233240a780b302a6300416180d1019e01f407887d10f9e1f843f581b3035615340f394cd0a3605ba0a7c12900422c245dc83b5156231a40a787a1016228bc057801f06ce0d9460082d50a9a22049e9858082a70d4c558414f82a61c840a74153986a00840948b0917720ed4619879b02a630043c9835502ea2ac405982a918d2007c132836918522ccc011871682eb04a458480b1145e15342b18b6282a700840948b0917720ed455881471992054a0a7c129166e1aa40a38cc9097d04a60588907059e15c461a80b1145e0afca688c2d0e12241c6008ab104f630cc1ac96870a62560493b877700fa086410980e926ea05d4a98937f040e2fc40bc839b2bde091c429815110862f7c1bb827526ed035635484d68167051c664819481630b2405985710166085406380b1031a15a40ec8021156230041088c35050a0f24429881d10b621e442b8835042a031c0c6856903b20e4c466812712520a9c55889b10e3a255c971939f25c2119c5dc943105a23054424882508a60d4c18d92f7092a0a4c21b842b1c3d02ce0588021156230041088929054e2c249878c35050a214c421931917e202cc2f0856125c102ce058892900422c249878c3518022ac4108828510a6210c98c8bf107a236aa058c18f261e30b4584817f180200841d78929156208441ed89af186a15d414280b30aa602c442d885317761fc440e829b25764bdc094824f029e03540f8418f985a00846008215018e15bc13b8bf12536151c94b8127072627f45588211186a0a14429881d10ae20d45dc83530f1e24a46199581166e20ec0f2818f06421dac0f68295055909de558821112520e5c386884310a64c3c4fe891a82fb05f41a9820d07560544169832b07d61d743af8847073d007e13b83dd003e0b2c9888c6e87bb09dc00f86650cce0b3400a842107ba117c31986390e7e1aca22fc277003e0b2c56743dd84ee007c33282cb059a00541ee8ace88435b5c00f4277803e4c4400f84210c7218cc13b82c70cca199c1658271059a0054b248b130ede0e72210c421003e0b2c576442184e2592413bc01f0c6a174c4148011151a315423c827708fa09ac138845f0c8a01e4571844d15923c2c17981a90841117e00f863d04ee2422210c44d20250e9e7098e231c5a078470a43379c3239b41498e5084ef007c23c8a0a831333e45d981091d1d03ae0c480ea84a34fbca0841fd8a0605b20e6c94d0ec50616a30864481f3023c22c84570b2214d41288e68803f007c9878271074e03e200fc1852b2a007c2e885a50dee117c85f8530830b0e9c00fc01f0ba611f400b847908de4e5c6b694612b765a146d98cef1052003c009818504f65a1c93b959d29e625ec2988775099a1284af8418584e22e7487081fd2bba0f441c7809184fe30f200fc1852b2a4cfc91d83670a621e9c10f801f24ee4e5c04884b708e6142c284875b0baa09dc1f88adc803f061491d95952d0a007c21083670a62241c25b833701222dfc28195a31912294c05789da803f56541b391fd028e24b4a1881cd153210949a6801f0b3a3b62210c1850f4e223c0c2887f066f0d841b38907066e0e461388a38866f33244c795370dd2571a0c2c1850ada09c43da934103ee03944ce833721c22d6a19bc97f21c2522c79e80a484d30e4c3398754841f2c7ca8991f4830b5a140c28369041e25244b08b0107a22bb41348421163d09a683e80e6841f06141b487a12d0a14bc93b83d115da02949fc9648830b0cdc0b08269041e11fc1078391066e05843cd85710c7e15b40c283c5028e09749ca960112fe2d6a107c3370d9e005425785710c7e2af41e380151222099415a820e895f0e4419b81612d0a0f241e8821926fe57745b54391866e058400a84af07220cdc13484af02c2206c23fc47f04e2592223fcaed049208644e4937f039a11fa1c8c39107920f4410c90c526fd0e460b086cf0ae218fc31b93410e7e0f1c2dc81f305ce1a2c1c8868101c912be2d5825d0b5909a619b81610d9e48ac25794d12c0209a426a44af8f6a5a1c5d68aed095e21ec15f433786ca14c4138833716e63022359c8f50a6109de30782768d2f01a45554673873a1c5457646459aca11f423446438e4231da305c147131e06520a9c35702a518262978c228bb30df41e4446988d211342a245a7aa9e19a2295c04713550cf619e940a896f167434b449f8f461c0a24ccad122c110c6218902b1d2910c62188447221910be2ec9324884723cc2bb43dd8c7218cc40a890087b3169c8f943b9929a4aaa1d1c17f132d07be96684ad1e7102a625b934c814b02949ba83a315365b5423996bc814b0d44163835101023b54052951910b23ad466e40a59daa09c4b16826d19a202940f780a9077212a459643b986a207bc0408ed504da3344054865d03c60ee403c80910ea627ec1d983d10fc90ee698883508153356c05443a381220204167435186a2334476a808104e258b40528a02815331d421f8db4814b020476a8307061a02a43f2409196d6) (ReplayFast.packedGroup 6 0xab444586fc855b1c1c00f861d146a22a453a82f9109a0ab45d38a05177a084c981432b840a0b34839431b8b6a142434b42df84da081600f89470377369c31d82de81a7007c33380d31b4e06ec2c48e0f065608120ddc01f059a005431a8aeb01a6199423796810376107470741bb803e034c6d38b7481a718ec0dd833700d20b349a6831b03760cdc136801f1b36199c33282cb0c7a49dc35280d2866f007c4a341bb84ce06ec16f431b863601a44dc8337059a00543638900866f199cafc8908865711cc2c0431b865634bc163801f063609ca195c2c7003e162418dcda706364072190cad500490c6eb5f864f0a1a240433396bf0c9e0b2c16385b50bb20fea18bc7730c7a49dc1e842fd89e224ca16fc5ef003e199433382c705bd0bbe00b80058ba620a40098cef1a5e061423c846f1b66001497082ee800b33bc69781852c0211e42e995bb1ada0bf49cb846f059e1d6c002822116b50016b4285d31052003c2378479272e0b3c3ad84251a5e56ec6b682fd28c2104c00f80050a024ddc62390af0742285a17ed4330f62308a14cc017030b061400f80eb0ba61e9416582c70c6a11e493b8417262a1fdc0fa827319e20fec53a8c46830b11bc00485d30b6636cc23c847d05fa39649cb829918ce1fdc0c28cb885fb0024501847908de1d6cb4640eb81d60a3e33286670e5206e631e8dd881d7005c7624009803e33bc17c800901d62b7c64d4157993603ae0ab819506260bf481b4009859a005400f86650cce03ac394828f00123762075c01f05f20b34237847d0c6a014400a85d301d606e43ad89791eee502c35d82728373007c8f6863d121203ac166801f23da0be40dc81c30d761f74163833d04e503ae00f91ed05f211e442482cd08de11f431e8051002a174c1e9890903860b1c075428f8cce19941474305933204f210dc5cd04350286212821d0ac216a4050846a85c74ee400242d99bde0f8c42682711f550b5616a8ecb1c7613b476142d5870e3cd2169cf1d088a236208ac00f02290ab61c984e325a22d82154c26b22990a6e576818b04910a6663383d0829f0b240a7411182220b8a11ec0fb0e89067615b825e83130fc408b938706f2070c26d8a9705d105b6028893e82d7172411e4165a8fa25c42c141418d3e1b7c64a410b9b5a20a207ccd8b2275018e32085d1168101864a2905080bb08cc15086f5000f0c3417a8fc2800b174c209847908de11f400f829919de17ac8f2829b000a001c2e6823b100e01740318e7705260182031d1e50b9a08ec3ff921900c603e41498e7d034a13cc0a094e31cf23fd473640f989ee069473e941d091a5afc13940639c8a38cca0e8607091a35ec0fe8e4080c33b7471f84f31be9017623e8cef23ca007c2f5829b0532001400385cd047620043d78805117e201c3e587d908f211bc02e96bf03fa295c0b580611c823a847718e6905b23b9436d85df095a17e2030c01f0cda01840a082ad0329018675294651de1017630780a308f211bc2e989790ced001e23c846f1de612fc77081a50282023c51b8ee90526140c741969502da2f24008896a800b331c14d847d19de479414c847908de00140038edd09e638fa003ca57003e17ac2e6823b0ffe4864413808f000e13cc7698317091e507422c84571cfa17ec29988e52c020dac1828e92800f023c00f85eb0b9a08ec3ff9219032a391471e848f08b2115c2ca854f09a61b6c723400588fa33bc8f2801f0bd60a6c2e6823b0ffe486414c847908de018c0b5808f000a39147208e3d0a6a12d2002c08f0802173411d88070fb21ffc90c920b0446007c0ce80071d4a32047698ee3091e042c917816508ba11643d4805d033e1b5436b860300c20012003c5cd034a050467c8a8f03123b3c003829d0526123c7598e79136a0a9c15880f882d73b7471f81e11db5018e23e8cef23ca007c2f5829b0b9a08ec403829908f211bc0318edd1c7e0694a718a8f1d1a0a4cb008e7725c2183c472898280c7479400f85eb0b9a08ec3ff92192416023c16982d5062e0aa40ca8e31091e05ac6bf8063283a0bcc15383251c6626d471a4317a432482c7528e6b091e018c22b83250a66580474942d59da638f40d28a3729c60a741498e8b1d5e39d41bc898285a7023c2e6801f0bd60b4c7698e3d034a28dca71829d05263a2c75784f91ce90b4e04784b123ca17ac2e6823b100a22fc40387d90ffe48641698ea5190239140ce848f08b2115c2ca86030c0a14ec34d88510daa1b5c45742d3811e47942f585cd0476201445f87ff24320aa40ca848f08b21654156d4651c8d0aa604791e50bd6173411d88071142069451b94e3055258042998558855317ac19b848f06c62eba14dccef003e17ac14c847908de396c7178e610282397400f8525183a09ca14cc5d318aa5a5423e8e2d1c2a007c70d91e508f2389c1d38e1309e6004c71485cd061e08ec40288bf28ca19ac94f84350a0638820c3c135102d01be0c3874500de09ca13fc2b5127909de12384bf062a38ba123c313062e399a118c23115ca29141a68ae0846308c45258347148d08c61a9834915dd0856859823106ae233a0f8c5af0cf619fca8541ed85ea3efa0f3c7ed0c8d0766353827f0cf60e320d9c29905e506ae5818194831f31ac7ca418d9c760c047444175a72e1d34935416f806e26fa0a9c5990479)) (q (ReplayFast.packedGroup 6 0x18742e49649004e3d7c28f80b701de5164aa987d70169009eb248471024241742e48eb90062009c8f8880324aa59248b9921f102611ec1294027ac92009c0908eb9213a41742e4812f00620164698815d08e22e8475f8317047611ec0cd82f30ffe46045ff920b17a212848bc8907059e0a9c6bf916f03fa42aa013cc3d2d7e12348558c1d22f2369c28480592c92048482e85c91d7200c4132802723e21ffc90c816b08f611c48c0941322e505ae090905d0b9218740188f5f016e03bcaa9886d0169009e30e80271a6232545d0809b05620b8c143412fac9204bc75c812101a6461c32e905d058e05ac8658d31107d05ae06991870cba417402c85e122e617fc5828c9510662e82097c0d3230e3ae4163812f0bfe18048b985e1219504be0699187024241742e4865d00622c146988c9502ba3afc04d8a8d1a9208ec70685a1100611ec92a91810c4e1c94a609188824334bc079c26d2c9100f6206964905e648cc43388090b9600f4079912504de483c82e40ff84e24492079c26d05e604348b384f512664172055cd2f2c91016607f8d2f01fe01647af847d20ba01647af80ff021a3ae48c380fd01ea03cc17980ab1a6205740db87b302d623da055c5c901fe043475c803100b202ac7af40f3a0ba03fc086804d01ea03cc698809b215630f423d930908e246048c4896b03c207f48bc40f38b9203fc0868eb9006202ae8f8880324aa03fc026847b261211c48c0918922e61c9490f405981fe03b4055805920ba03cc64a91870b9202dc4dd9553016b0bcc8b9846d1591016607f810d04d6449475c802d01da0484179817b21960984051909d058a461c112805b28da17843de87c122e648643e384010bfe32ac047845b016a01643d48491092605fc0cf812f055a03420bdc0ff021a0484179826b224a3ae40768261213a51b43e087c7118e256c8c3847923010486a3480ffac92459c07680fb1ebe03fc051826d219658dc82e40ff81f63d7c07f80f702f6459c8c3848b04da417464a8823016e0bccaa684df231204848bc417b82f64174b23826d1d7105eeb2491670b9e03b407d8f5f090a555405190ca81e7007c086905d1d7200b4055912501a611bc8b9808f05de03bc05190cb0a8a253c3038923061a0c3c004836b05e650ac8c440b7a0ba461c2e48c951ebe03cc865831d016e3ae4086916681e7461c7af905d192a093484e823d01e6459c22082711d7103ce1a29459100e1f2c2e48037024e363c0868eb901de330c07987bf12ca05ec044844b2156082426e8c63170e462487f81510c51093682e91870b923d7c01b9459192a1f5c4c69172847b06dc7af905d230e51642e48c95006e1f5c8b985e1047a459c24584411d720b14054423d821a09ca0dbc1b7230e028c12641b7a0ba08f475c80310092172418f885f05624f141b5835d02ba08ec0db87ff21fe20cc4138111240e45e21aec5fb1d7200c41ae87210882459c23d91810e4a05948c4431f847a09ca126d4a5062d043e08780a483930bbcb2441b78a3e218c04d804915ce4aac0e081b7105e0c5a0aec51f013641740e48049039a449417a830f21fe462457388d323f6057441592ab171e15c4967806b0d8a51f20e4c51f20ba0bcc3fa830d0632234c89291890cfe0724a8b882a83930c3489283192312072496789712691072675f809b0c3a1cdc1fb81c9182e0a2c16786ef070d072639b83f7039a0bcc75f809b054e0ac484e824d08f607248b3936308823ae2126c09b0c3a09348b395e10bae15c4992424da3021034278895510c2482c2409295070a1bbc1b48d7f22de0c8c172824d105a016c75c416b8062007c8c3819b129a32547af831f02d504ee479813a87bb37cc68043dba07e3d04150911687a735e490443af90de23e447843a79e160a8480b42af8db60aba1d0c37917990e6e01186a8872f034c706438790e651f21bbc0d318750d6606988ee86ab10fc78b434787a20bca19ec33d0f4a034c33489b901490cf600b931105961fda082c0d3225d016602c81050f510cde06982cd0d3252ca195ccd3100649541a79620862f08f4955894d04e50b8e0398c2f281501be0e0806e85bf1e7c69a42ad87b61fe214cc0d32da90a3e12a8eea840b169431b874b004e1ce43a4874101a6007c819968d164214c447a8587029607d433e9142830b0bbc069c1852dae034c23c80a4830b034c052863d0c7631543328667040a19c46978184840b199416586670c76315431e966508fa034c166801f123e49dc102877b0be2098412e8299127a23a461e8a67188e11a479f807d15c5081633386650c7618d41668015003e101435941bb972a57942238aa4837308e42548a1881a7171c06985d308260812069c28f0372034c00f81bb0b12199433382cb1dae0c6c684927714ea0c5c3398c58840b06e431e801f2d7e3b5c2c4969519de003c0098cbd030906e6102826701a60814327801f05be199c18d82e3055a0cac03484270b5606e2195cbfd0a610b8e03b82e2855b0cac102801f098a0b7c33382cd002a0ab419b87e3114e0104241433785be007c06982050cce1314309832b055a140c327831b05960b34034934d0c7a005423b891517fa25fc53a8adb14160f4462c42ad855a11cc3f142ad8a9a034c281864f040a0c6c16582cd00d24d3431e801503ee229c020877b003e) (q (ReplayFast.packedGroup 6 0x4bd202cc08300de113402c4081826212e2039c49920a501868238319226d01160228d2f008a02fc935808300c248d4b1480db1a7e020476b884f0231018602280bf01065924935930f018e2bb2022c0df058a0114030809f08e2013407a8073043a5afc1fd88c50fd249b204fc0df008a0b140604061813e40cc06f8061008a0b2404182c5059a0304623847d14a2031c46f83d115da02d204fc0df008a0b1423d80c080c301145f282c50182037a022c08301be48d4b0c8061008a4e443ba96bf0a2d011603080df010658a403582c5008a1dd43bd85310d9e4352022c0df010648d4b14806b2d7e4c3cb0c82c9058a0b3404f857b008a5a1412f833f01b2357c631835081b3020c1e88aed1879011603085310106037c04f857b090e122c3b992352c5201acb5f806101b23634b0c82c9043a0b14116851902ca119402284c1082216e412e8119188d059641b846b0b5219d204fc0df010648d4b1496bf00c24c3c06c8d8d2c32087416282cd25ce14c42b08519106e150c33a88a50026167cb4288290a81018606f80832c5201ac6c69235043a0b1416687a1136e1c9c13c8b1519b237243768615150a027c0308c8b1645018604182cd236e01840109165094e2d442598b52825f318c8f64061810644aa003c6f5000e0182076c9890bc102ae48783c70e2a0f42051cff9087210b42218ffa80df01bc0558e5480df01bc70e803701da59240518233172204bc75d80270b86060c3eb82c70bc23ac2037c0ed2c92028c097806f033e009c75d86610b863afc5d0813908e20ee423d8e0d03363ac41798eb70bfe237475e85d727d63acc5e8830129823a1a097c06f033e009c076964901463aec330823300422e445d08471077211ec75882f31d6e17fc46e8ebd025e532c00b816480df3a64119819f004e03b4b2480a31d7619841398989131a3ac42ff85971c3a11ec0268ba11d6e20cc037817a833f0b3401380ed2c92028c75d86610042028c75d8233172201340cf82652612316a0cfce9908f63adc431817a8147028c0c240edac9239c4013819f1d760614076847d2c4e38720cfce71046634cc300819f004e170c330862b117a2024aa8915b05e5067e0138e710c0219841198d331d7a500c086831906060bcc6318e868307170ca0d945d1c3905ee01382f3061a080c2078ebd10263ab200ec01d045e24820b5c301046d05762189109220a10ec744413981a61e6416393112b2a3d842d38138827b38a41518ef482730f449a082d703e6008c48e412181a633f208ec33d128d03f6132916081bf020c13940bfa61e020c05f8d8d2c32048413582c9023a08ac4cd8d2f07a20f2413080db01b2037c09c8013047e057453a80fd060a540438c86ad17f903f61be80fd027905760419619098a0d04366856a827b29d417688850b5e1e845ea413981be036469792090b4204f205fc2c90456012c07a813901ea012c9e7812104d60b2411583d1058a02fc4a58a7517fa540209dd017089a3922090c26b1a5e048209cd20907a2266c2d180bf2a2904860418d3e823b4c3c6f691fd010615bc6af4119859a22e404184a7246a08e207ed367177e5612062ca410efe2f4c1a48ba6818303f407a808107f60304062899f217503ee317936c81ef1e8469d408384e2020a050d3b90909020e0418611043a09e43d080a1010228549fc903d0dfa07fc44140a181060b2498789fd0fed020e07b82cd010602040348e0f2a263b5c2d4930f2d0a34ac07d848b090a178c2b780a1292e142c2878119059204ea041c0fb023203dc04182c9058a048408e8183010201a406f826d059a4c3c09c815d014636da0aec08100d209b456e88190d724b9432f4139a12e109c2f096850ab5047607b811d01010486164811901ee02042b3811d949a1f6a08cc0f701f609b408e82cd004203dc13680fb01da0b241628119209e3d3c89985cf2aaa26ec62485e12289047608e843f1a22028c6aa40f7859203dc1338121024b131453a41218a624c3c16496870fed03de07d80f702420874162804704da0b340928021089210d401296651a021a7c47888290b3e54c44468d2d227d049609082c9043a0b141368119089210d433080252cca340434f913f11e217842858dce823317dc5a582cd09f62e8c42b87e1042217dc03b844902324bfc59f883116cd0486162826d059a03b48278f4f023a00842538037277259948af915d0b8a2b5caaa91450bc242f208ecf4f07de028c78b410f8542149207fc0fb04a102d6330802680f3395401fc44d004d00f6013810d089a3952013c02701fe00fc05a8059004e043c0ed8121007a32548c3810d22ce3d7c82e8655023900f6013810d22ce048482e801f224a0574179803d0caa01e48c4411d88a245cc013810d22ce048482e805913520294087827105e600f4892830d2312203c26f91790a06370a01fc027021a459c090905d02ba0bcc01e9189007e007c892865500f3034c013810d22ce048482e89a9014a312c26f84f122f246049fd85e7181500fe013810d22ce02d47af815d007a4624179812120ba00fc8c38c950916121403c89a9014a01a441184df027245e40f78cc10a061abc08e90cb002604920aec02700b2043e086810e825f062c32d40b5804e0104086805928be0292013c059025e009c0e49186804f048482e8eb90062) (ReplayFast.packedGroup 6 0x792062c88501cd025604a86a9040a006c04a8185014a1744069801f0f4214bc2ae86ed027e220c4478d4127f234fc51c80bd0189081613d86a9012b025413d80d981a603640c2801f040a34fc0ca826d04760d2460d423b81a603640c28205014a07960c2801b01a6007c29890d9026d036652884ad0825025604a814701b212b4233842b068d03660a380d3003e02cc664830b068d025606981230026007c30e81d301b202540a38137017a06541a681e5095a2f1c57494d10aaa0ecc5dd8bc083cb007c33782c4812b034c06c8123003e373405984ad0129048e16484ad1751036654084ad04f1004e0698013003e0ae406c926b120e115411040d98572034c11d8385051e004c0c2801b0a36007c0f2841305a61a4409180d885a744dc21f915e83cb034c30e84ad0952254c61281e517f50ae611d80130d5108ee069801304f613fc7628221851e143405e84bf0d2a083e09180d909523092091c4ad094e08ea05ec951095a10aa009c0d300260a3a04ac4130ae9004e091801f0ae20614069856d028e004c04a82f90dfe132c4bf850c80274d040fa81f30c7e007c2b681230f362cac2b8818501a64f7c9a3941f001e004400980e50ed20f140a683c7123a02f484c4095a68207dc091801f165615b42b886370c7e061406982f915ee083c2b18589012a102c53a897f032a151c09884928247007c2b8801b0e961ce40a3822102ae19fc0914221a7be1e6c3a4858703ee07cc39c801f16560614069826d268e0b3c00884e50906039433e86570839083e31b873f0e8e0de46a98b8908bd048e2878122840b007c05285831a7d04de05884ad05ad048e2e8820500c5045612f81150ce9006e00d80d324760b3a00dc0eb0036007c091826d026e47b411382f8826f04dc091923b030a03ac00f85dd00360ac46418791014904de06981371a2a0a3a09bc2670247061426a411f958e0b4c2f940eba476034c3ef874b003603ac39c87410ae2047c1ce82cf163e1f242a18659041d047e1c681f31329006e091801a817b116c00f8787017a1d3c1a0401b8f6a006c0698db31271006e069812300360bb46d9812300360bb4ac2923b003e1a0c9ce85a30b5e42644ca85710f36005c0fa848f0845006e173801b01a60ae408f8db30f3619c208fc2e70036096408f863f0c6e08fa08fc12305d6006c17382b7133e0b0c08f811701a6007c10c83d115da325c2e881368037048c173801b01a60b3c12f942f0b560884b4242e7803e125413942218ada0ffc3ce4095878e0f4417387150c7e18dc22d8747012a08fa091c01f10ba048c3cd89950c6e116c2c081f507960d02091c01f10ba5854b43923b003e21742d385812476007c42e822112b2048c396922b17860b9c2664221803e132c11085a48b0348ec00f885d0b0257e42d3c56108f2051cb0088f324561692211c51d028e108c01245a58aee321a2c1c06909d910e636c8f6d1989018e0698062869310fc03041198872160c1a98349023100f601e905483c704e40f1459982ca1c840a386a9030e080a1eac9832c0211c497041f983f206520f0d15722be06548a581e1209d063e4878464806700cc1ea818e877329e45f482f2808b01141dc4185808a06121d7c045075d16260228b98851f01145014015802a0a3a002c045000906e602281b88b07011449d41e7802a079a054c0450151127e00a849e8a5701142954575808a182a2b4c01513c9089e02282268ac701144894559808a2442152c04505490e9600a83a48aa301145d04547808a2a8a2a2c0451215150e00a8c188a830114632453b802a30ba29ac04517f114ce02288988a3301146264517808a2e0a28ac04517d5143e00a8b768a1b01145ad43e1808a0f82283c0451809074e02281d289f3005467144f7808a3f9a276c045269901d6022807489c70114af044dd808a1b0a0eec01503b9135e022850689a7005476044d1808a1aea260c01509a1095e022825682e701140b944b5808a1bea257c04521c112660229024892b01148394493808a2bfa248c0151631123e00a851488ff01146274469808a1542233c04518fd119602293ee88bf0054659445d802a23d222dc01519991166022887688af0114ae64439808a303a218c01511f510b600a86c8885701144c74427802a1ff2210c0150ee1107600a860c882f0114b494413808a57fa208c0451431101600a87b687df0114a9243eb808a54621c3c04515050e160228a2886bb00543874351808a18c218fc0150dc10c5e00a865e8197011406542cf808a0b3a182c04513a10bbe02289d685c7011448142d7808a2812166c04514190b260228a00858b01144ff4279808a271a042c045010900a600a802884df01144fa4253808a2712128c04513e1093602289ca847f00542dc423d808a27aa11dc045145508e602289ce845f01144ed422d808a289a115c04513c508760228a32841301145094203808a28c20ffc045143d07be0228a1a8393011451041b7808a28220cfc04513bd05ee02289d282cb01144ec4153808a28fa08cc045141d03d602289e681bf01144e140db808a28ea06cc0451479035602289cc818f011451140c1808a27a205fc0451449020e0228a0680b301144ea4015802a011602c8045003e020c2b8827b01a902d614a81531269016698782c907a22bb402c409f8b6e))))) (q (q (q (ReplayFast.packedGroup 6 0x42e9dc810a81db4ee4076810ba2be134421a914081db03b40859665090e00d49dc833d0a56099c1ea82f9051d042e02384950ac2042a076c0ed006a4ee419e852b002e15bc11040eda77200d407693b903c2198419e80b081db2f140ca406580ca000a05ac31903290196b3284d1227e599421a915c806b011c05484ed00ca5a5a001c17d1d36061475480b51d4e19840da8e53000603b4008804d1d6a386c68b817505ba008436989050d51000e00180b5036a394c0be8e9b030a3aa47538661006a3a944058e1b1a2e00dc2cd915b1d5503b600180b5036a394c0be8e9b030a3aa47538661006a065401d816b0e42389475580ed0b2e386c19484711d7e3a7c0d1843d0f621aa20d1c5bd15e647c2076c17d1d3606140da80b51d5217fc0768e9e82d7000c05a81b51ca605f474d81851d523a9c33081a30bfe3a7c6a184711d0a345c0b541a3836a394c0be8e9b030a3aa475386610b7a189c45e880913824c247554175846605f474d8185006a3aac7128ea51d5206542f5815f89e60ae205ac15f1c36000c25c817d1d3606140da84091ca63aa47378601007602d42eb8ea70cc23c9c18080211d0a157c1cb9366816b06d4729803b024e05f474d81851d52172473780351d5617ac71280b482bf06d4729817d1d3606147548e6f0c023a9c33085968007057c0d18eab02fa3a6c0c28ea902ea3a7c01a8ea500de394c62f829f032a000c4248ea082bf057c0ba803502fa3a6c0c28075090d057e0be8e9b0bb6065493e815e834705f474d818502ea00d4409848682eb01bc01a8ea502fa3a6c0c28ea902ea065402884711c360a8c75385bd0cc21f5445e880903463aac99d8e8506da4f7472941a382fa3a6c0c28ea9054600d475286610faa22f440483d728d2394a0afc06f02fa3a6c0c28ea9006a049c0af417580de00d4093817d1d360614754847102bf057c70d403582fa3a6c0c28ea908f6386c75385bd0cc205d40ca8035035e01bc15181a3135a069a0d7c17d1d36069c0be8e9b035e175c6468e8502ea065423d8e1b030a3aa40da8e53060211420dac17d1a5e3a6a0bac17525ae01ba0bac17d1d3606bc2368e9f097a3a14753847b1c36061475481751ca60bec22841af82fa3a6c23d81b502fa3a6c02881bb035e4cec16941af8376394c70d817d1d3606140d78ea8837705f474d9469036b05f474d81bb1c3634bc0da41bb82fa11ec74d41b582fa3a6c0c28ea91ca617ac0d7c451034f11b474f417d881a34fa0bac2a30bb609b42368e9f011e498445d87cb0ca231540ca415f83b61fea0aec2f502b9048e09182c909520a645d241058d520ddc06981e30d5204fc4418d070f3e09c42e38105072e144c2eb83bd2612528c0af84c1002230ac5468cd514bd052e5c8844d192904de14c84a9168904a602985dc81af0a4c02f40c5818a014c00f856d0eb10316029879717fa15b43aa405382521bdc0ba856d08361a8c0a5835d0e7a15b44ce805301ae03142b886f70a5e005c34281ab04e60974861813682970bdc35086a302521ec40a582ce826f2eac63c81bb034e08c2075c4d70b11014e35192090096014c35086a301d61bb409b8919080a004a09bc56d00a6012c24540eb8ada03ac24540d7825215c406b86ed12324ee42b680ff0915035e3be93b901ae0292094c56d1845035e3cb87c92a2628540f340c5825203143d887b4818b053c35086a3080a194c05881af029e15c4062854d03a61a8c3508405002604a43cb875700460e4c0a58653016203443c081370f2a0fb4429881d036a08ac116830501ae4bdc1a9824304ea15d437b858503e607d4b57834303de05f410441b58d461a842028653057d03160a786a10d46194c0588405018a06be5af81fe818b0dec06286a10d46052c32980b101a210142b8820d25ba216c42987f1103a06d411692f704ea051c21582f3035e4afc01181792d5e07ba0dac37b0d421a8c32980b10f2a101409b84ab06fa06d42a3437d815e2d3a1bdc6a10d46194c20285710925031609b814f0ae203144f08af8818b1a843518653026e0eac1da80c485ef1a843518653120904de0f1813682530bdc16b835902510bde17b884310a61c5439e814f0ae20d640e9839f01620df496d42f78d460d7438887130e2a1cf439d8707029e15c43cb8147073e0df4179839506f60dd416882f7078a0ee437b858503ea097427c43c595e22a2a1dcc027028e055c1368d2f00de111c88d414f8596053a1cfc14707710e5654a813115e90df61ca83ab15e90dee1cf929d160d0cfe1ca83ab06a62922072c0d301c9039e19f80e683cf1a8c0f3434d803e2e7a1a4c61d22d5075e2b281d6868f034c33440e181c23be219fc0d30c810cb606994ba852f0ecc14b42eb912a0be2173c0d30ad10b4e78f88d88007136400142c5885a350215cc5c9116e21f49764293979613d400e423b8eea0412102cacd1f39080654b832d058107967b7906f0526435a073c01b01a61ec493d400581a60012062c14f168d025604a87a701a607943c085d5003e004cb42801b272e11cc6d98de7018a1d6c935856f079e087c0c280a52a62126c103837b067e0fec26e80a901cd079600f801301a60254b42801b272e11cc6d98de7018a49ac2b783cf0f4e1284b3f849d0402142422a85d50b6a0df465880e785f2261424c84ad172e) (ReplayFast.packedGroup 6 0x3f147c34057a74e200c92a80d308e211d40d794ff23b900de06980371f0e11c48d88441010d00de0698f2d21ce0a44000915d060e023451b81a923ba11b401b91b0801b0004069800d22ba471479690e700ae11b423891dd01ee3e1c046807f202e022496682f518c6445a044c0d301de021e19e8ef480ff0c3455a405781a600348e2800122ba46c402b9017126613c427584df09ea47748eb91cf23c614fc62080a480af003406991b1238a015c245803781a611040548ef4801b19740068f2d005a00dc02b80f700620d3c30088bd0b2e20246698f6a80af11d419b40319e5a434c32e8030806f00b41658f2d0cba11c4090835901ee00dc3008f3728b2200c92a8c630c5a1c84a804037858e0b2c11980010cba165c7a7815f05be3662016cf2d0b92000432e802d08da11c407b80370c02165ca018f4f061a3c2a01bc0f721ca3ec479b81a52aa60cf40778e7e805b08cc79685c90cba00b423a80f709ce47c4401925528f6434c018c33d065500b6119800101a619740168295210e42f47d882fd21a500b62e4802d069e22f44048cd3035500b685e90e51f6229ec869400d8b9208cc0009145001a0a8414a8f7521ba0b2c1638139278a202c64294a706d60de47ff85a9169a4444a5c87ff104e3b441918325214a15e40e38674801b00048a285c90cba00347ff830d007652e4a018c570ffe16542fd90dd104e0b1cacc828906e64442006c00d238619740e782cb005a3dd42cb85fb0c024374a4b8a8c801b00347ff82cb0a9a034c243802d82725282006c001228a172432e830d007652e4a018c57100e17ec86e87cb1ed23dd40d280bb0017021c546400182ea000400593110aa1002e00082cb06b204e40058bf7004d002e00082cb02723cc2000c00101a64c14005800d005a00040698487001a002c00080d30cba0b1c2f0826504e2069c077823d05c600c42e494590b2e225c18e95530ffe16442fe808b0112439484981a124160ab43df815126bd00c601b90e7214e5554966805b0b1a086c02b841f1246445c081836b27e100b606980f705423cb48e2400d801608cc138800d1eea0b1c0af85e101ed003600080d32609002e0ba800b1a5e3c82005c00b0b8e079a005c5c70002034c845865d058e121c2f080f72062231c22587cd210222f4a3d862d06921c84683400182ea0d14069865d08f611b416381210b8e099413882cb025600047909077203e398c21b802d0802023c2ff822500b641c400580f7192a05ac1ed810520be4234225908125ae3e7480681090496093c00688c9091a222411a81fd18a5002e02d8225011e1004077802d27ee32dc12887c30f8a1f342c5920b0f521eac45e935f00fe18b40aa826f08961e3c09682e0800304ac0ba82710b8e11b423d80011c5203e40858ede8003000409585c902ea0b2c13280d30b8e0484163846d08f600c40be80f7054205ac7ba8f2907b610042ff805b001605bc7c494170ffe092c1148f0b10923de20b7c001020b333c3a681048017002c04395db050e0e5c1b5816f24f23e220bec12b0b9205d42e382c708da11ec32e817d160a042c077831d0bf6225c4a090dc800304ac2e48175059609c42e3846d08f61974013851f02fa5174085880710063b7c3e5925501de000431683b304a104ae0ba827104ca034c2e3846d08f63e1c84591c5214e3bd4077805b034632544dd812b0b76344c80b41a381a605d41388ef50896475c13290a700b611ec7c3846d238a023c20085c72116088c077955f0596048416392d7199e405c8f1812b138203dc3ff816b0f5204241ed417581a605d40da82712ac505d60ba81b50346034c29b85c103b6009c0f088bd1012334c0dd41e784e2398a0f0c65d28f6497c31587d50bf6078423a8f6921b907867b490e483b705d40da80d3034614dc2e081390cba07340ed8cd30f72200c92a925f03c236bc683810483c311d40e880ff1f59076e0d181b50a6e06ee1388bd682eb068c29b817504e22f720bac1a3039a0e440d1829f004e0a540da80d30a6e04e4163817504e20b2c6399549210e103c222831921be341c874417583460ca404d81cd036a14dc09c94a72bb60a1c1bc817529c2312c6d782cb2a9106d60d185370272034c8d8906b036a0a7c14a802721a609c41638ebf008a0ca49e28ec7294e3fc41b58379221204240b78175236506d60d1853720d6034c2e081af117a2024aa881cd1fe106be06991b10a6e170432e947b24be434c7969198835755447f841a381a6068c24241a781a6197477a8f151cfd068e13582c70bc203dc0be81a304e22f7432e80d30656558a0d1c0d30cba46c48698f1520d505f613882c702bd05d6377947c82df258c18182da82d7566432493c282bf034c32e8f871c523c8458286010bfe2dc479b4133818a2bb207cce63054238a207bc0d30b8e342a076c195081a2bec63e81ab09e2330407c40d980ca000c0768133208e0fac05280690a963d246888d55053a216488d82c3065a03dc06c413380060cf4032800301da411c34e80a500d213b42a581951e92008425682532aa604cc13740ed84da000a032c00304da000c03280ed00060094224843309a244f2085c5c902dd03b6076810b02d6413c238846d1e9e455c0af89dd0329057e392831902bd05ae0858661086a11c423684d1111a3d2c89d82a10a79)) (q (ReplayFast.packedGroup 6 0x2f6c5498be6845b1984058422b85f2230c6ab4229820602bc06d42239a020c345e541dda4ee5424674876c825f3d9c330892a820f17947f840bb8ba2004c32c81dc81234dd40aa407380d2152a01acd2f006a11c411281550eb6005c05d804d07de4c2423d847d00e609c404883d124ee08643b98777020e0acc46d8222820f09940aa899107ce0f22048c6f904f62202039c035295a11c411281550eb6005c05d804d261211ec23e80730f423424299822280e700d4238822502aa1d6c0e38017009a4c2423d847d0a6614c4139898917365afc0dc8072806b34bc1128471045200d4097804d2612089400b94a30b42079c93b865b02aa09940834035802e04bc23d8471009a4c2401a822518aa25340228c6311ee167c1c58425012104be0269309045604ba111c22311bd04be116812f03c508b657b81e2845711c41128228806b09c40868035154214ac0f142298eb60552112c47b272d088e663872522f9088618f890e81a71d8c0e0878280e7065400180730a72413427980b101a6188c21d915c843b227c3d393c2843703d431180c0841f08340578a530c460472106c22f0c460542104c79b161d07fe153815481a7034c05841fd892e4ec4a7640eb8a4e0092000c00101d5079e0008220817b000405e41e380020a3a058c001016102ce00080b283c300042b141db800215620e4c00114c9071e00082a48043000401041bb8002254a0dbc00114a106d60008cc8835f00042a041ab800214520d4c00109f5069e00083e0834b000428341a3800213da0d0c00109b9066e00084d68327000412b4173800205ca0c7c001095d060e00090a882fb00045884175800222e20b7c001082d05ae00082bc82bf00041c2415580020b3a0a8c00105dd05260008ae882730004538413780022aa2099c001157d04b600081c8825700040db40f5800203d2090c001150104760008a4e822300045c540db8002036a087c001178d042e0008ab88213000461f410580022a72081c001162d04060008ac081ef000460640ef80023112070c0011781034e52c821c817700041074093863e0cea047c2fb0c4102361a2814881170f8c4c0908e8113014c2014087872604ca03fcfa900dd01c657d80d880af0cc438f403b848e38ba01bc37f040d00b6691844f1a4100665c8844f134d000616585c7000100361c9836915da0a6c1248bf704320e349b28a96801738b407082a11ccd000614c87a500021974226844903c6034c1a3864d0c96002c93b800d067a00b4212800f00323ad42f180371cca3a047768e2b26123cf4080962701c23b9c724813709c212ea01bc425001e5afc2de80371c9e38547268e5f24b2177c9848f3d116a399c0498e5c806f00dc1a78601117a500c4048afd07a2060a01bc425001e385c73d93091e7a04047418e79055638ca016c001086a113406982c70cba237c2928e210216165c76686010bc239d2006c65d068e49dc0008435089a0d640698ebf08ca22ac052847b009a03fc984876311be39d47698525198e38f430088dc801719340008435089a034c19e800b1d7e348c00684252bba01c40c7400d9a3a237a005c33d0c96000421a844d01a6002c46f810f1c41002e32680d3137210942148bd880030a64000811d2d7e099c00585c70a49002e19e8001128e034c0058ef5001a3e1c21b91bd01de0b2c8ae96bf0c9e0e5c209400d85964c44006813907a1003601382cb262204e4576400b8016000432e85c90bfe00b4013800d28060a5401d803703360cf406180c9039606f40e38947058e20bc014810300fe015c85e407f905e0324061885f278a16a412f8c1f0a7608ec28c40579cfe3ec40b49228806f000432e800b005a009c01b803b8cba002c2ff8001005a009c4d085c91e9e0b2c02b8f0b2972200c92a86270e420f442e4865d001626840008f4f00ae3c2ca5c88070fb200ec2ff800d280603dc0168027058e0e04229819b067a56747148169163a34947bc96011e81015e32e800b0bfe0034a01823301a60004016802701ee2684165803107b6172479887210ae2189c1e388b5117a0dac4138809022223447bc88491be100c69c38379122d003632e8001001600b401389a10bfe1724006830d05ea00c492f8b05117a202466980571e163d046318f6a80af0c3c1868057097e391c9dc8ff080af072c01bc139121100c632e80010016003418782f5061a00b401389a101a60a5401890ad01ee3ec487482cb00465282018c031074e3e24a5e8f408063202c4518fc0801b00b401389a104663d3c0068295217a228c4058dde801b17fc2e4925f160a003445e402d8bfe172414f925f160a500c45e8307001b202466980d88017000432e800d004e00dc005802d006245147ba859710ea0b1c2fd90dd05120a2c008819326760d641c64031805a00dc0068027000219747968031060e3d3c78a90bc80633cb40068027006e0a7c32e9403046e1804395803108da4392016c00b001a009c01b829f0596197409c802d1e5a11c404e803106b20e1c30089ed280500b60068027006e0a7c2e48001228a212c401925503c1002e0068027006e0a7c2e480010cba00b48a28fff060e212c01d9403100e200c62b85fb0f96495486e81e1004e3dd40058650806f0034013800101a645748e283071e5a439c1488037202e4e9c40387cb00ae) (q (ReplayFast.packedGroup 6 0x3ebc7ca40d3819611c408080d3226a11c44c69669131a11c43308d4508e2042c72b4101819611d44c68101020a13c421f9086821705a40574105819611c40248a38820301244c68101020a08b41024105809204ea080c0cb08e2034c4998bdc81a7032c23882651a7d02e605c80828197263402480e5068a099c5d88059095a02ba024c0d308c6040406a80490196055413281930052086413385010c5d04060098095131a1db407283450202369c3088455034629d2080c98d01a64dd40aa939704ce11b46c940d3931a5afc08080d301aa4e5c23680a91b25034e133826502aa14044c696bf0202041402480d2820b099cb5f912a820311bc05240e584ca3402070c0a10d5101ae035819c81bf3dc463c40d58f5a1d8a04fc0a1013e03541df847f0e01035604f8533010348ec04f83bf078203741f9809501be0354041853112d2020422b804b08b2098490480970e6613142cf85a32a62367c3be84a303cd020601a82eb05f217acb00808101c225fc234807d10fd020601a809d10fe02c40d2808101160d5c19c40e198a2413206fc09f07821aa206ac3f1013f035404f926a81572bdc041409f858611fc8f3808306c20d9c00f83e504c61e9c91d80df013e09ac01a827107fa0b44b0082ed11520b64343954f071e348c0d98217078a1dfc0bc8167085602ac067837081bf028400980dd8d5212da06ac18b077e1eb432d40af8042016405880130202037406f811d015e0eec06a810b0e122dec0bf81052d6202843f8813311d6264a06fc90701ba004c08080b1004201640dd8105050a0ec442a88cb01aa042c384896f04f604ca06ac0d500b103760588059002604042a7810b01ab53442548136813f004c354405981ca004c11780e101aa027c08780dd00b2037c0bf8bb524b5039618280e501ba016425884b306de05ea072c0e101ca05940a880d5013e037402c80df02320a5c97e4119813e037c06a83b301ba01640b281d3021e17d2070c0e104a5043e06e8059013e037c2a980e5802608ba070c09f01be037402c815100260284117820d02ca1e341dd855326ae239c46a923b0a360c1434785f70aae198a06ec15129a2039204fc907060a004c117808301aa0eb4087809f01ba1a5407080590a9e30441a284130afa0462070c565002608bc06e854901c1043e009822f0e1609343848059021e0efc0eb410f813e0c12070c165013e0934385808301aa0544129862311f9037639080dd041a094a06ec17b04f6027c126870b01c205443c681650d1e1cbc47388d50c49027e0a8809f0a9e016406e80e5894e08e2062c5f702b5027e06a80e104a6054431180e5018a18441a284c3013d0316070815501ca1e8410c817b018a01642b292e11b024e7c30c92cf056a163a062c25302a2188c25980c481cb0544129862301c203540b2868f0826027a070c0d50762094a062c1510f1a077c06a408381c2048c9cb80a10026020c058856f01890386041812b130a078c090852d07ca05f4009810f0292038434780b081c3004c08780e5042604bc07080b08293004c08783b1004104be0c8880c81c3004c087854f29a20382095c27b03c65344009810f0242052407083a3016103160a380c481cb020c09540d7a86213b205ed3dd04e5020e25680bd130a078c13c80130f4202841669277024653440cf82d70746020a05ec4ad00260b3436982d701ca09e42fb80bd120e048c209821101ad02f605e81470c8503962568013059a0b5cb43923b033e048c0b8827881af261400982cd0a365834ad182d6818b06d4321810e813b48ec06280a1002615bc04a8531013a02f432184bf1ece28e421f826d207604bc08740c58142004c2b780950ac2580405e864307223d9c21f81f9025e03ba050c367005648ec05086ed0d7e4e5c93592d7029e34bc308826d0ac2131c7d540a186ce00ac69787a70c2209b400986fd0482220c007856a80574e5c1b3861124d6035c23c846d08f60314050802b0da60f9407282731b4e237c62385250b9247c44028841029a0c8c4bb835b0bae0bd41868c8d1f7a10dc71a414d9b4e37140e340e58a56071a050c7a706ce49ac10f8611272e0b0c0a7856f01ae11e423d80c508da039429580a1092a25dcae783af017a2f2a072c2731b4e44ac1c088e306c62f3c33a816b2d85035e9cb856f0ac2053c1b3861124d6004c06280d70a6611fc86184c9029a33b206bc0c5029e0d9c1618611002605344bb80e5012a12142f080d6829b0294441841481cb4e5c2b7802106ce31ec25684b4818b0d9c05dc45524d502ae5858984802f05748314015888a44ca009c0170ada004c24080bb268207dc0fa81f30f6a56543cd80150c1257b4055873d014a140c284814d03fa16d2055c48b01561d4204ec5030149005600b856d0026122c240809d0ae20824232950900a6250c2b5401381764d043da95950f3615c4009873f002a0e9432c81e0802b0f1c39f863f0c6e004c00f81f503e6078400a93750cb21f2422e831b01ca1b4205dc0c5268207dc3da856d002e56543cd8571028e08dc17980bb0902122c122875714fa4cac291809d10e2128c44e814705e607c40918be920d20c1c10a41f1828e0bcc0f88215872206520f8c2151b9a0cfc11a40bb818a18fc134839d0ce602ec0f886aa846f15c421584ad036908d61cc8a768463) (ReplayFast.packedGroup 6 0x1ec202ac0350196035404f80cd29962e2426d8a6d00a901261398155006a001406586f70df21bc41b280cd04fe020c0e683fc8087000405e4037888e113c6ff400f9ac25384227898a800b01240078013000a00dc03e80c70762054a01bca9f07622b0a002c005004e1134007402f9a5e0062007c013000a003c0378049155a0554000815f1a2a03a410c93750eb615bc0b780a7252e062c9bf80c90cb60c5c089831f02c50016024815500c601240aa8043000a00bc0af875b1a862fb2017c02f089600bc0d7801300d2032c226853123ad00be017800f09aa00bc0028049008609ac0078155019600dc1ef844900bf032c07c8ef4806f0ad4000804d2d0e1512017c04902aa0014159805f006a14c42858509005e2b4c2bd857f006e118202fc53100920014021800f0a06142c284851b02aa0ad400080130d5200bc9ad8ad3043a1e242bd8343154e2f845598c0326f2080a017c013050200bc437404380be010c0078003035e032c00980691a5e550a034c623039201f40a94043809205540008043098a01b401885108097012c262806d01360f4c049405f801e017600082728087012453a400f8092000403b826d04e2017c0078533000a057c00983cd06f2024435e80cb14ea0d5406c4005809205540008004801f017402380a500be012402e800f0086245c04183c307d61254138826d02aa032c034951329da019c695822b07b901a61e180011a2a0de435480b880cf3b5c0dc405d80be14cc1f5804904e209b403b8001010a01a458d80670126032c0418a7501b210342d8805d18e1019e042805f0a660124138826d0196019c040837914ea3402040c069009200040404067810a019c02f804902aa1254193806904e200041a0878105820de4040c17302bd017e024815500be152c0348063a6ea057a02fc04904da032c64a806300262ab421f826d021a017a031c04904da032c03189a704e209b4065869f000204942984063809209c413680cb0d3e15c40aa80010a3a4a14262898702ea08c420885290c462a7c55d83b104261d9a02fc0cb007a3d54150916880930124138804904d6017c02483f105860d84041814700c6020423f808b05d21fd2031c04907e2032c0a5405f80920fc4065806304d6017c4a6814a80bf020c161826b07e20fdc065805f013a4f1404581b31a62009c189908a813b249c1a6408b81964f1406680350059018e13880498586012202fc09f12e901269358393120e012406d81110452040c067820b02be4e5ca68854d021205fc0d887ef0fa606bc0784049920e012425685990105012600980ef095a054a017c219079900ae18682f28053022c82880b522c1001668a815e8003004c04a80010d1a0994130800500c600ac05c400584ce00a4130800519aa2d62002c2610052342c1338049000a055404e9120800b0f940028261005211543b640058002098401480e51a161b6c34685bf04ce2f641328bb117964794188802f22420d7c60e8f10800300a413082650002017c00280c30092099c04e912a800b030c0098049000a1d6cb5f8b8081870994000805f04c2004c0148267018600140708ac51c5a111c0f240e182aa030c0098f32818700a4132800100be09840aa80bb0039017e1328261002600a4158806302aa0284935839301061aa41ec400184c200a400080cb00be00748ad81048177004c070405f80260ac40aa80a10d520ac4041826700c60fec06582610052002c02f82a1211a10ec83a405fa11e2b1c07e402b856202ec0aa40018202018c13080290002032c00e40018202018c1308029009219fc015805f04ce175c91d8001047e030c0c2876c8187522430d914680bf040403182610052030ca448d0b00be110c5ac40c38202018c130802904ce0fa2015c0630056030a031c2b100c649ac0aa410584ce4532031c01300c500ae1308013005200ac0558005003a018e1bc82bb278500ae13080130052175ca608c8d00c600ac3d086ed0eda06ac0d1893c8203098400980b9012a0404354841900561e840d587288203099c01482610092020c00380b901a604045d882b102aa028493c84888203004c0148049041e15bc24440c384ce004c03182610052453204ec75b2d7d025e2cf85a90bd217b424f87428053030c04e809f012e00a41fa83f3267a012449793970e9a0f3a04ec155056e099c04e40c384ca49ac06140d382ae020a066cd23124a111c698802721ce0a44aa240c382aa09841338501013b06ac04b80491871025e026930900530994130809701560354133819b03261d8c05581c10c5e00a204bc26704ca098404b8193033602740e5890f0172046c014c0c9018600a2065c0130129027604b809980260f4204bc0490586027c04c8519012e126c04e8013079d02760e89026812f0fd493b826104ca035405c82c307ea0fcc04c80cb066a16d438386710a32025c06682d1013e0e4c121847f09c62df404e94d10162034462e881f108a0dd45f98bef03de23fc57a409d813a4e5a065c09f285d0266130826501aa02e41f983f5013e0b0c04c8207066607ac4d9409984c2099406a80b907e6267c04f8099037a25a40cc40b985f2020a02ac0ab07f20fdc05c404984c20124065801f002611dc239846f05ce4e5c055819304ce01541e882190861032e13380cb08e201244c6810101a6)))) (q (q (ReplayFast.packedGroup 6 0x4c539405d82aa020c050801301a21aa409a923b0082061c25f86931719015e02c8139148623fc53784ab29a229aa02ac08302620d5c027c02500820652026c08312ce0104055404ba99a007c3d0939b1101012600581c6802f005c20340418082028402081470ae250c4276804b02aa01249ee82730dda1bcc4c4819b04aa06ac2da87290d5a14bc10c88b30f0a0e245bc40498082012c5fe80490c2222140a3943101061e84337821911661e0c0279090809305540a38571286213b40258049010603a4159850113da4c84795859f2a0210945d5404b80821b4c00283670096055407481c68097051ca18804106ca012c0fd81f50a5e1e12025c1c500f5012602086d3000a051c9b6804906ce012c10c862e809731542d092cf031e071a024d36d092a044c62a859f028e318c028930928d2010404191ed0b26070c3c1806b04e501060208155009251a4631814726da14c410c84950c5e2fb40cd40498e0a01240e68013012a122a024c0a50b060104022c00b1b3234fa020c705272d002e0058154807753040ec403198c200bc226803a805f31847d2402d80260fc41b4832f19f60f440ed82e501920c9c487401d86023a4200ccb3914b50036065801d17960c44680400b801a34bc005800d04da1352006c00b0586001436980cb001a006468685f7005a06dc012402d84e2032c7028d0c8033003400c82710892112c02f4019801a032c000827300ee006406c84431e2d0066006800104e601cc00286df0dba4ee4033400d801a14cc00584d5001a11ec00582c3002653e41e8400d80160014006826d04e20064b4380fe8033032c0a089a6801b002c00684d4802b000c00a8024801b002c00688130196018c00c8d2f19290066065802e801b002c065800d04e209ac0168019192900b60068271001642ac00682710016032c0188055009a00c4006826b04e2002c0658c070522010401690e680630034135827100160a7ca9d804d00620106b4383508063032c0168d30801b002c00280cb1862224c14f819704da0c8400580051862032c44982a308720a7c0cb80750616020a005c00b006a0b0c00286d30002020c00694ad006209b413593cf0092012c5438d3e80630b0c006809905860014369803106d2032c005803504e2003404194ad00821adc4518f4d008a142c064890f064e15c467b40418016003401880050da60b0c1b480410566026c00983d101920882020c2c3000a1b4c018836904e2003400580350196000468a8f4d008a0584476802307a234acaee890e8063002c00680010a6609ca005c00b00ae0acc00682c3000a1b4c052801307a20f2410c8d9726fd002e02b800d058600c402e806904d6015c02080cb00da0204226800a810301b404180050bee1a4c058406d801a0174034826b00ae0acc04194e1028e070c07d40698026341a033c0cb1162423202ec057008234bc4c44057800a032c000805700ba34bc1398d0b1a024ee4157405d819609c4135917e80af032c02b82710551015e065805704da156a02bcd3f019634140008d15058600143698066801b003402b805d00da352c065806880db003402b806d000a01742fb80cb00d2000468a82c3000a1b4c065954318863b5c0ba406d819609c413580cc80d309b421f892480bb015c006805d1a6209b46a5405d801a009c02b80cb21ce0a44845826d22b1015e00680cb006a34bc3b64045819601b47a6400d801a004c02082c3000a09ac0418d2f008a009c1db83a9017e12b407b404581061b4c2fb81b7015e000c03e8447025a0ea488d400d8196003464a8041089a2e42006c04100ba00143698045006a0b0c03482830102020c00980570ef60cc400687f500de0bcc2238de080af0acc020805d058601a404080130106011415a80050da6015c10086a907f9015e00981f50afe07a485c805681030014369804100ba0b0c1b4406981360a342d785a1058600d4020805d008a004c04180050da61a9c124802700de111c290404184da09c402080690a6a0b0c0404069892a0104138826d0586020441680688103001436980cb0d3e32542fb81b680d30acc034804104da09c40698383015619fc24a83eb056a0204042937527e61c6c282857f09f902169ba8ce681034ee41f5826d01961294040857b03b90206065848080d301041f5827104da00143698001252a0a342d085af00d2034c24a8d1f05e101a6065853518aa02a4244404184e209b400286d3002601041bc8083044e1aa417c404180821254299821907d64a54034856f084101a629980cb037e121a020c2c301310016020806900260f4413d800480e7032c6fb406981420012024c0df080d0106020826b000a0284020804900d203cc065826d00e64564136808105462b62040c0cb027901ce079826d089a01cc151843f1c3d01ce13680cb087e3b22034cd2f0081018e0658be323ea0a8c02acc2719510126020800500924f3c2ee4049808205540028035014a0124036827b08ad012630880048083018c0248041006a01cc052404180c6012429a800504e2034c02080010bba230433f805502aa2a24362849505d901563d1809f10d212543bc4049800a000402490ab04e60d9c4a480868093018c002800100aa0122031c0cb0296032c03189a708923252031c0cb0eda001413883eb1d6a035c06980ab0c2e) (ReplayFast.packedGroup 6 0xc827843b2091001e138826b001a00241fc83f10106001cafc8041001d0036009800906ce1aa4041800907e209ac008800e8013020c004800d04d601040098d07001f00040188078801b09ac00789490012003c04180012a76004c10c86a9001a253402886b10f050026000826b17ba002400a8083001e00d437b804104d640342b781d506ca577a00ac00f129200261b4832304ca09ac007800b0026086400a815507920dac0d690830b3a008c0168008802b0004009826b00161aa4293859d2109003e13580010132003c0438078801f004c041809904d609940078011800201e4020953b22b6376c17f8a7f089e3ea2007c00100f22ab40078d0708ce09dc017807d0bee060a007c00100f254ec00685d7007607ec248400d800201e413b802f089e24da004c001211a399c84790211e4a40d464e860110224a42003c0a1035900060418011001e000401f8083001e000400e8041002a002400a83f30106003c000801d00820b0c008800d046609cc00d803880030054007926b0466003c0068273002a0b0c0008006801302ec0244007802e020a000c3f3000200840418011001a08cc003800900361134169401b8bae025c9b68115015a4342004c02b089e00ca003c083046600440048041000d005600780830022006c01f8083001e006c00e804100520044006823302aa012413980431312068c025856700290076008805e803700a40078083002208cc00d80d300820074006806f060e000a00dc233001e003413980010052004401b804102aa068c4c4804b0ace006c012404b82524a24a8040178022003411983fb002d0126008800d0466047a01bc233001e0034139808300220004010823305f206ac07380078cc2001a015c03700220034001830d1c6900a60078083002200a4015803f804e0c1c17d90f28057020c008800f0052017c01c85d70466003413981550356262412c802b015a08fa01cc011158e328a014c233001e020c008802901a6456c8f64029801e020c008800d046611340018f1f05ea0c340148e8f1c6a0104748808d24f23a4c2678576806f0bd41808194806700444d181ed004900ae33c867b170a540200ec011001a47d4223844f05f6441a007c033001e00ac01b8083007200fc0348443003900e6008800d031900de0418069006e0044222844f208100de0418011046600dc55b40338106003c8ad803900660074224803f802200340bb401d8022003400e8e428073003c8ad803301060044119844d08962ada019c069001f020c008800d046600fc00783f107fa01047f08f7e801f020c00780330057010401540338022003411986b6801f020c01980350022003411981cd001d00ce041803f003e00440068233006600e402080b700fe113c7bf403f80220c54047403984ca00cc02080510022055496b8039038600fc1e4804b0b0a0da43ba87771072134a01fc05125ae0104132801f01124abc49840398082007c0a183d10226022495781e88067020c008800d04664032008c033007208940084033809200fc01c82c301060044006823307e60fc41fa81a112fa00cc12d833300a2045c0b6814315ce109c36580e3034d00e601c80498cfe004420c8053266100e601c803f810600440068c6318c200fc03740398072004c9e180488073020c0088c630067003411985eb07c6065418c8b4280470acc54b4011805601040418011001a08cc5c9401b80b6000a008c023022e00cc0e680410036099401c8a911eba42642d78379009e345499d8011028e073c277846b091100e601983650046010400d82330b8200340e68b3b07e2002c8f8818900260f440e793931bca149c2ce91d523b646ac87180391f01013e0ed803380660e6c0118041024e020c006861f061e000c027805b889e0052019c0230082003411982730bba47ec43481a2804700ac01980231a0e016a02ec0232785016e041800d1a7e0c3451c4049831e0122019c05d07e2002c0198083001a016c30f954d00c2111c222900e80c3003416a87b880b70194220800d0f723fd4a0c403380ba0fc4005805d0106041c119800d0066018413280630632016c851406381060994083806100c63e9a032c00d1595018e119800d0066016e02d8181054e076a030c00d1c760c64765405d801a08cc04185eb07c6065418c8061088e457a015c00d09a900a6375805307790036006853504e2020c03b80290056065406c8313087e009a014c533001b035c138808300ee019411980cb01060034015869f032a019c010400d819608cc02e808307d6099c006806b07ea0b0c03682230052018c24a8083061a0d2c05184c5149a40f439a851080db0fcc1fa83a105160a1c471814528f900a602e800d04ce125404180291a3e0d2a035c49500163664014c07701b249e407687b8801b0fac24a80cb010601dc11983e30052065406c822b063200347a9915f104604d40d4405d8196020c369800500420174015819500cf0c4c8f5405d8142099c02e80530da6001411980cb0042020c0aa80672786001c330805e80cf34540e3405d8da6001411984e7019617048f8880710ca0172032c06527720f8a031c07701b201c43dc405d8466139c065805c80570c1c015405f846613a46ef405d810601dc11980b907c600a42b980d9109a235a02bc05d14aa01740aa890700ae)) (q (ReplayFast.packedGroup 3 0x22000c011000234bc13680448023020c000800f9a5e09b40058013001e006469f4001801600446cc802101960002008c0830196002c01080130c220044441813f082a005c0008019803255c4371401783460b142eb80a480231e8400980410a36013405c88850cde0f4445486710d12086424a819b13dd003e130866f085e2ca2001c7a10d82036403b84150005002603b801d0bba034c004958506121b14008800f008e110c00b401d802a2cd406c400d803e001a004c00d004e110c004401b84fa015a000c0011159005e0008f94802b0004827401180023e62007c0011f39003600090588013000401e40038002) (q (ReplayFast.packedGroup 2 0x1a44062400ba4760002004c0010006241c0418005095a02bc1ab80b2800700043d380a1002649dc06e4001801a000400180091a5e002c6cc8c828013020c00780038002000c0058d9901d5000e0008009002a009430884430005002600588c10bba07fc041801903462ca45df801b04e6017428b815907d6) (ReplayFast.packedGroup 1 0x658007000200240018005001a002c28d890701ea015402c400d800248ec0008003000a0024041851b120e004c935839300b20d5c02a80c10436)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33304 : (runProg 6 (evenMask 217) (s33304,get4 s33304 0) p33304).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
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
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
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
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4697 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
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
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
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
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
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
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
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
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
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
  intro h36 h40 h76 h84 h86 h88 h90 h102 h104 h106 h112 h116
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u100 := (R u36 Z1818 36)
  have u38 := (R u102 Z1924 102)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s33304 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3489,Z7151,(R u1 Z4 1)⟩,⟨(R u79 Z751 79),(R Z4815 u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5735 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2707 49),Z6695,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u84 Z173 84),Z3697,(R Z7284 u116 116),(R u84 Z173 84)⟩,⟨Z1063,(R (R Z4976 u76 76) u90 90),Z1063,Z1063⟩,⟨(R (R u102 Z1971 102) u104 104),Z6013,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u113 Z2952 113),Z6791,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z401 u104 104),(R Z3986 u86 86),Z7586,(R Z401 u104 104)⟩,⟨Z1296,Z5166,Z1296,Z1296⟩,⟨Z2214,Z6191,Z2214,Z2214⟩,⟨(R Z3121 u116 116),Z6890,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4402 u90 90),(R Z7727 u116 116),(R u15 Z630 15)⟩,⟨Z1482,(R Z5481 u106 106),Z1482,Z1482⟩,⟨(R u112 (R (R Z2501 u104 104) u111 111) 112),Z6487,(R u112 (R (R Z2501 u104 104) u111 111) 112),(R u112 (R (R Z2501 u104 104) u111 111) 112)⟩,⟨(R u127 Z3257 127),Z7030,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3539,Z7187,(R u65 Z28 65)⟩,⟨Z811,Z4856,Z811,Z811⟩,⟨(R Z1812 u100 100),Z5831,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2764,Z6722,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z233 65),Z3747,Z7352,(R u65 Z233 65)⟩,⟨Z1095,(R Z5011 u76 76),Z1095,Z1095⟩,⟨(R (R Z2027 u104 104) u111 111),Z6058,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨Z2992,Z6823,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z450 65),(R Z4070 u76 76),Z7638,(R u65 Z450 65)⟩,⟨Z1314,(R Z5316 u86 86),Z1314,Z1314⟩,⟨(R u36 Z2250 36),Z6227,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3177,(R Z6914 u116 116),Z3177,Z3177⟩⟩,⟨⟨Z686,Z4506,Z7757,Z686⟩,⟨Z1507,(R Z5530 u90 90),Z1507,Z1507⟩,⟨(R u113 Z2526 113),Z6539,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 (R u112 Z3296 112) 127),Z7052,(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3585,Z7225,(R u65 Z62 65)⟩,⟨(R (R Z915 u86 86) u90 90),(R (R Z4905 u76 76) u86 86),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R u40 (R u36 Z1831 36) 40),Z5867,(R u40 (R u36 Z1831 36) 40),(R u40 (R u36 Z1831 36) 40)⟩,⟨(R Z2801 u86 86),Z6742,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u102 Z277 102),Z3827,Z7433,(R u102 Z277 102)⟩,⟨Z1181,(R Z5055 u76 76),Z1181,Z1181⟩,⟨Z2121,Z6095,Z2121,Z2121⟩,⟨(R u127 Z3049 127),Z6842,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z484,Z4182,Z7659,Z484⟩,⟨Z1392,(R Z5352 u86 86),Z1392,Z1392⟩,⟨Z2329,Z6311,Z2329,Z2329⟩,⟨Z3214,(R Z6968 u116 116),Z3214,Z3214⟩⟩,⟨⟨Z708,Z4730,Z7796,Z708⟩,⟨Z1530,(R Z5578 u90 90),Z1530,Z1530⟩,⟨(R u49 Z2544 49),(R Z6590 u116 116),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3353,(R Z7104 u116 116),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3632,Z7247,(R u1 Z103 1)⟩,⟨(R u88 (R u84 Z997 84) 88),(R (R Z4946 u76 76) u86 86),(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨(R u102 Z1900 102),Z5963,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u40 Z2871 40),Z6760,(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R u79 Z340 79),Z3873,Z7481,(R u79 Z340 79)⟩,⟨Z1259,(R Z5102 u90 90),Z1259,Z1259⟩,⟨Z2146,Z6146,Z2146,Z2146⟩,⟨Z3092,Z6862,Z3092,Z3092⟩⟩,⟨⟨(R u79 Z557 79),(R Z4308 u86 86),Z7687,(R u79 Z557 79)⟩,⟨(R u84 Z1425 84),(R (R Z5402 u86 86) u106 106),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u112 (R u102 Z2376 102) 112),Z6426,(R u112 (R u102 Z2376 102) 112),(R u112 (R u102 Z2376 102) 112)⟩,⟨(R u63 Z3234 63),Z6990,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4757,Z7851,(R u15 Z727 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5636 u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2607 49),Z6659,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3434,Z7124,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3496,Z7161,(R u1 Z11 1)⟩,⟨(R u15 Z759 15),(R Z4823 u90 90),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5746,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2727 113),(R Z6703 u116 116),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3706,Z7289,(R u1 Z195 1)⟩,⟨(R Z1071 u86 86),(R Z4983 u76 76),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u102 Z1975 102),(R Z6019 u116 116),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u113 Z2958 113),Z6808,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3998,(R Z7594 u116 116),(R u1 Z414 1)⟩,⟨Z1300,(R Z5175 u106 106),Z1300,Z1300⟩,⟨Z2223,Z6199,Z2223,Z2223⟩,⟨(R u63 Z3127 63),Z6897,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4418 u90 90),(R Z7731 u116 116),(R u79 Z646 79)⟩,⟨Z1494,(R Z5493 u106 106),Z1494,Z1494⟩,⟨(R u112 (R (R Z2505 u104 104) u111 111) 112),Z6510,(R u112 (R (R Z2505 u104 104) u111 111) 112),(R u112 (R (R Z2505 u104 104) u111 111) 112)⟩,⟨Z3264,(R Z7035 u116 116),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3555,Z7192,(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4881,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1817,(R Z5840 u106 106),Z1817,Z1817⟩,⟨Z2775,(R Z6728 u116 116),Z2775,Z2775⟩⟩,⟨⟨Z244,Z3769,Z7411,Z244⟩,⟨Z1141,(R Z5033 u76 76),Z1141,Z1141⟩,⟨(R u40 (R u36 Z2037 36) 40),Z6067,(R u40 (R u36 Z2037 36) 40),(R u40 (R u36 Z2037 36) 40)⟩,⟨(R (R Z3014 u90 90) u106 106),Z6827,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨Z460,(R Z4118 u76 76),Z7642,Z460⟩,⟨Z1356,(R (R Z5328 u86 86) u90 90),Z1356,Z1356⟩,⟨(R u36 Z2257 36),Z6242,(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3196,(R Z6929 u116 116),Z3196,Z3196⟩⟩,⟨⟨Z691,Z4542,Z7761,Z691⟩,⟨Z1511,(R Z5539 u90 90),Z1511,Z1511⟩,⟨(R u113 Z2530 113),Z6551,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3317,Z7069,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3594,Z7229,(R u65 Z66 65)⟩,⟨Z936,(R Z4909 u76 76),Z936,Z936⟩,⟨(R u40 (R u36 Z1835 36) 40),Z5907,(R u40 (R u36 Z1835 36) 40),(R u40 (R u36 Z1835 36) 40)⟩,⟨(R u63 Z2826 63),Z6746,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u102 Z291 102),Z3842,Z7440,(R u102 Z291 102)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z5075 u86 86),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R Z2131 u106 106),Z6103,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3057 127),Z6846,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),(R (R Z4259 u86 86) u90 90),Z7674,(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨Z1397,(R Z5370 u86 86),Z1397,Z1397⟩,⟨(R Z2345 u111 111),Z6334,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3220,Z6972,Z3220,Z3220⟩⟩,⟨⟨Z712,(R Z4738 u76 76),Z7833,Z712⟩,⟨(R (R Z1548 u86 86) u90 90),(R Z5586 u90 90),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u49 Z2548 49),Z6607,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3376,Z7108,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3642,Z7253,(R u65 Z118 65)⟩,⟨(R u84 Z1004 84),(R (R Z4952 u76 76) u90 90),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1911,Z5979,Z1911,Z1911⟩,⟨(R (R Z2906 u104 104) u116 116),Z6773,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u79 Z346 79),Z3877,(R Z7487 u116 116),(R u79 Z346 79)⟩,⟨(R Z1282 u90 90),(R Z5112 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2150,Z6154,Z2150,Z2150⟩,⟨Z3096,Z6873,Z3096,Z3096⟩⟩,⟨⟨Z579,Z4318,Z7695,Z579⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5409 u86 86),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u102 Z2383 102),(R Z6438 u116 116),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3239 63),Z6996,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4767,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1628 u24 24),(R Z5656 u106 106),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2633 113),Z6667,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3451,Z7128,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3519,Z7166,(R u65 Z20 65)⟩,⟨(R u15 Z764 15),Z4830,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u102 Z1757 102),(R Z5817 u106 106),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u113 Z2738 113),Z6711,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3719,Z7296,(R u1 Z207 1)⟩,⟨Z1081,(R Z4989 u76 76),Z1081,Z1081⟩,⟨(R u40 Z1980 40),Z6027,(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨Z2978,Z6813,Z2978,Z2978⟩⟩,⟨⟨(R u1 Z426 1),(R Z4024 u106 106),(R Z7609 u116 116),(R u1 Z426 1)⟩,⟨Z1304,Z5184,Z1304,Z1304⟩,⟨Z2235,Z6211,Z2235,Z2235⟩,⟨(R u127 Z3152 127),Z6902,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4458,Z7737,(R u79 Z657 79)⟩,⟨Z1499,(R Z5510 u90 90),Z1499,Z1499⟩,⟨(R u49 Z2514 49),(R Z6522 u116 116),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3269 63),Z7041,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3563,(R Z7199 u116 116),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4887 u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u36 Z1822 36),(R Z5846 u106 106),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R Z2779 u38 38),Z6732,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z264,Z3794,Z7422,Z264⟩,⟨(R u88 Z1156 88),(R (R Z5039 u76 76) u106 106),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2083,Z6079,Z2083,Z2083⟩,⟨Z3018,Z6831,Z3018,Z3018⟩⟩,⟨⟨Z471,Z4130,Z7648,Z471⟩,⟨Z1371,(R (R Z5337 u86 86) u90 90),Z1371,Z1371⟩,⟨(R (R (R Z2292 u76 76) u100 100) u106 106),Z6255,(R (R (R Z2292 u76 76) u100 100) u106 106),(R (R (R Z2292 u76 76) u100 100) u106 106)⟩,⟨Z3200,Z6936,Z3200,Z3200⟩⟩,⟨⟨Z695,(R Z4662 u106 106),(R Z7766 u116 116),Z695⟩,⟨Z1515,(R Z5560 u90 90),Z1515,Z1515⟩,⟨(R u113 Z2535 113),(R Z6559 u116 116),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3321,(R Z7079 u116 116),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3613,Z7236,(R u65 Z70 65)⟩,⟨(R Z940 u20 20),(R Z4919 u76 76),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u36 Z1842 36),Z5935,(R u36 Z1842 36),(R u36 Z1842 36)⟩,⟨(R u127 Z2846 127),Z6751,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3854,Z7444,(R u15 Z309 15)⟩,⟨Z1235,(R (R Z5081 u86 86) u106 106),Z1235,Z1235⟩,⟨Z2138,Z6122,Z2138,Z2138⟩,⟨Z3068,Z6851,Z3068,Z3068⟩⟩,⟨⟨(R u15 Z518 15),(R Z4267 u86 86),(R Z7679 u116 116),(R u15 Z518 15)⟩,⟨Z1404,(R Z5391 u86 86),Z1404,Z1404⟩,⟨Z2355,Z6342,Z2355,Z2355⟩,⟨Z3224,Z6980,Z3224,Z3224⟩⟩,⟨⟨Z717,(R (R Z4744 u76 76) u106 106),(R Z7841 u116 116),Z717⟩,⟨(R (R Z1552 u86 86) u90 90),Z5600,(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u113 Z2572 113),(R Z6618 u116 116),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3394,Z7113,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3665,(R Z7262 u116 116),(R u65 Z129 65)⟩,⟨(R u88 (R u84 Z1013 84) 88),(R Z4963 u76 76),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨(R u102 Z1957 102),Z5991,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u49 Z2927 49),Z6782,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R Z374 u24 24),Z3881,Z7573,(R Z374 u24 24)⟩,⟨Z1287,(R Z5120 u106 106),Z1287,Z1287⟩,⟨Z2154,Z6163,Z2154,Z2154⟩,⟨Z3107,(R Z6878 u116 116),Z3107,Z3107⟩⟩,⟨⟨Z588,(R Z4341 u106 106),Z7703,Z588⟩,⟨Z1465,(R Z5417 u86 86),Z1465,Z1465⟩,⟨(R u112 Z2390 112),Z6450,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R u63 Z3247 63),(R Z7006 u116 116),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4788 u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u88 Z1643 88),(R Z5690 u106 106),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R Z2645 u116 116),(R Z6678 u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3456,(R Z7134 u116 116),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3528,(R Z7171 u116 116),(R u65 Z24 65)⟩,⟨(R u112 (R u79 Z788 79) 112),Z4836,(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨Z1783,(R Z5822 u106 106),Z1783,Z1783⟩,⟨(R u113 Z2745 113),Z6718,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3739,Z7338,(R u65 Z225 65)⟩,⟨Z1085,(R (R Z5005 u76 76) u106 106),Z1085,Z1085⟩,⟨Z2016,Z6038,Z2016,Z2016⟩,⟨Z2988,Z6818,Z2988,Z2988⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4058 u76 76) u86 86),(R Z7631 u116 116),(R u65 Z441 65)⟩,⟨Z1308,Z5192,Z1308,Z1308⟩,⟨(R Z2241 u111 111),Z6219,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u127 Z3163 127),Z6907,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z669,Z4482,(R Z7745 u116 116),Z669⟩,⟨Z1503,(R Z5519 u90 90),Z1503,Z1503⟩,⟨(R u49 Z2521 49),Z6531,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u127 Z3292 127),Z7048,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3574,Z7216,(R u1 Z42 1)⟩,⟨(R Z887 u20 20),Z4897,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u36 Z1826 36),Z5854,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2790,Z6737,Z2790,Z2790⟩⟩,⟨⟨(R Z271 u38 38),Z3814,Z7429,(R Z271 u38 38)⟩,⟨(R u88 Z1162 88),(R Z5048 u76 76),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2105,Z6087,Z2105,Z2105⟩,⟨(R u63 Z3025 63),(R Z6836 u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z478,Z4146,Z7655,Z478⟩,⟨Z1387,(R Z5341 u86 86),Z1387,Z1387⟩,⟨Z2316,Z6298,Z2316,Z2316⟩,⟨Z3208,Z6944,Z3208,Z3208⟩⟩,⟨⟨Z703,Z4702,(R Z7788 u116 116),Z703⟩,⟨Z1519,(R (R Z5569 u90 90) u106 106),Z1519,Z1519⟩,⟨(R u113 Z2540 113),Z6567,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3326,Z7096,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3617,Z7243,(R u1 Z90 1)⟩,⟨(R u84 Z950 84),(R (R Z4939 u76 76) u86 86),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1894 u38 38),Z5955,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2852 127),Z6755,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z328 79),Z3863,(R Z7458 u116 116),(R u79 Z328 79)⟩,⟨Z1247,(R Z5086 u86 86),Z1247,Z1247⟩,⟨Z2142,Z6134,Z2142,Z2142⟩,⟨Z3085,Z6855,Z3085,Z3085⟩⟩,⟨⟨(R u79 Z550 79),(R Z4290 u86 86),Z7683,(R u79 Z550 79)⟩,⟨Z1413,(R (R Z5397 u86 86) u106 106),Z1413,Z1413⟩,⟨(R (R Z2370 u38 38) u48 48),Z6407,(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,⟨Z3228,Z6986,Z3228,Z3228⟩⟩,⟨⟨Z721,(R Z4749 u76 76),(R Z7847 u116 116),Z721⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5606,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2576 113),Z6626,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3418,Z7117,Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z146,Z3686,Z7279,Z146⟩,⟨Z1037,(R (R Z4968 u76 76) u90 90),Z1037,Z1037⟩,⟨(R u102 Z1967 102),Z5999,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u113 Z2940 113),Z6787,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z390,Z3886,Z7578,Z390⟩,⟨Z1292,(R Z5141 u106 106),Z1292,Z1292⟩,⟨Z2189,Z6174,Z2189,Z2189⟩,⟨Z3116,Z6883,Z3116,Z3116⟩⟩,⟨⟨Z618,Z4358,(R Z7720 u116 116),Z618⟩,⟨Z1478,(R Z5429 u90 90),Z1478,Z1478⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6474,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3252 127),(R Z7024 u116 116),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4796 u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u88 Z1650 88),Z5727,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R Z2669 u20 20),Z6686,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3463,Z7140,Z3463,Z3463⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3491,Z7158,(R u1 Z5 1)⟩,⟨(R u79 Z752 79),(R Z4818 u90 90),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5736 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2712 49),Z6698,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u84 Z179 84),Z3699,Z7285,(R u84 Z179 84)⟩,⟨Z1064,(R (R Z4977 u76 76) u90 90),Z1064,Z1064⟩,⟨(R (R u102 Z1972 102) u104 104),Z6014,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u113 Z2953 113),Z6792,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z406,(R Z3987 u86 86),Z7587,Z406⟩,⟨Z1297,Z5167,Z1297,Z1297⟩,⟨Z2217,Z6194,Z2217,Z2217⟩,⟨(R Z3122 u116 116),Z6891,(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R u15 Z632 15),(R Z4410 u90 90),Z7728,(R u15 Z632 15)⟩,⟨Z1490,(R Z5489 u106 106),Z1490,Z1490⟩,⟨(R u112 (R (R Z2502 u104 104) u111 111) 112),Z6494,(R u112 (R (R Z2502 u104 104) u111 111) 112),(R u112 (R (R Z2502 u104 104) u111 111) 112)⟩,⟨(R u127 Z3259 127),(R Z7031 u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3540,Z7189,(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4857,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1813 u100 100),Z5835,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2768,Z6725,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z237 65),Z3756,Z7361,(R u65 Z237 65)⟩,⟨Z1096,(R (R Z5029 u76 76) u106 106),Z1096,Z1096⟩,⟨(R (R Z2028 u104 104) u111 111),Z6062,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨Z3002,Z6824,Z3002,Z3002⟩⟩,⟨⟨(R u65 Z452 65),(R Z4078 u76 76),Z7639,(R u65 Z452 65)⟩,⟨Z1341,(R (R Z5320 u86 86) u106 106),Z1341,Z1341⟩,⟨(R u36 Z2251 36),Z6230,(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨Z3188,Z6915,Z3188,Z3188⟩⟩,⟨⟨Z688,Z4510,Z7758,Z688⟩,⟨Z1508,(R Z5531 u90 90),Z1508,Z1508⟩,⟨(R u113 Z2527 113),Z6546,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3297 127),Z7056,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3589,Z7226,(R u65 Z63 65)⟩,⟨Z917,(R Z4906 u76 76),Z917,Z917⟩,⟨(R u36 Z1832 36),Z5868,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z2806,Z6743,Z2806,Z2806⟩⟩,⟨⟨(R u102 Z282 102),Z3828,Z7434,(R u102 Z282 102)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z5056 u76 76),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2122,Z6098,Z2122,Z2122⟩,⟨(R u127 Z3050 127),Z6843,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4186,Z7662,(R (R Z506 u76 76) u90 90)⟩,⟨Z1393,(R Z5362 u86 86),Z1393,Z1393⟩,⟨Z2338,Z6318,Z2338,Z2338⟩,⟨Z3215,Z6969,Z3215,Z3215⟩⟩,⟨⟨Z709,(R Z4733 u76 76),(R Z7812 u116 116),Z709⟩,⟨Z1536,(R Z5579 u90 90),Z1536,Z1536⟩,⟨(R u49 Z2545 49),(R Z6591 u116 116),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3372,Z7105,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3637,Z7248,(R u1 Z104 1)⟩,⟨(R u84 Z999 84),(R (R Z4949 u76 76) u86 86),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u102 Z1901 102),Z5966,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R Z2881 u24 24),(R Z6761 u116 116),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u79 Z341 79),Z3874,Z7482,(R u79 Z341 79)⟩,⟨Z1260,(R Z5103 u90 90),Z1260,Z1260⟩,⟨Z2147,Z6147,Z2147,Z2147⟩,⟨Z3093,Z6870,Z3093,Z3093⟩⟩,⟨⟨(R Z562 u76 76),(R Z4310 u86 86),Z7688,(R Z562 u76 76)⟩,⟨Z1427,(R Z5403 u86 86),Z1427,Z1427⟩,⟨(R u112 Z2377 112),Z6430,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u63 Z3235 63),Z6991,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4761 u106 106),(R Z7852 u116 116),(R u15 Z728 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5644,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2609 49),(R Z6662 u116 116),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3436,(R Z7125 u116 116),Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3498,Z7162,(R u1 Z12 1)⟩,⟨(R u15 Z760 15),(R Z4824 u90 90),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5750,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2731 113),(R Z6706 u116 116),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3710,(R Z7290 u116 116),(R u1 Z199 1)⟩,⟨(R Z1072 u86 86),(R (R Z4984 u76 76) u106 106),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R (R u102 Z1976 102) u104 104),Z6022,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨Z2961,Z6809,Z2961,Z2961⟩⟩,⟨⟨(R u1 Z415 1),Z4002,Z7596,(R u1 Z415 1)⟩,⟨Z1301,(R Z5176 u106 106),Z1301,Z1301⟩,⟨Z2224,Z6202,Z2224,Z2224⟩,⟨(R u63 Z3128 63),(R Z6898 u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4419 u90 90),Z7732,(R u79 Z647 79)⟩,⟨Z1495,Z5506,Z1495,Z1495⟩,⟨(R u49 Z2509 49),Z6514,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3265 63),Z7036,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨Z35,Z3557,Z7193,Z35⟩,⟨(R u113 (R u65 Z847 65) 113),Z4882,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u40 (R u36 Z1819 36) 40),(R Z5841 u106 106),(R u40 (R u36 Z1819 36) 40),(R u40 (R u36 Z1819 36) 40)⟩,⟨(R Z2776 u38 38),Z6729,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z247,Z3771,Z7412,Z247⟩,⟨Z1142,(R Z5034 u76 76),Z1142,Z1142⟩,⟨(R u40 Z2040 40),Z6070,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R (R Z3015 u90 90) u106 106),Z6828,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨Z462,(R Z4125 u86 86),Z7643,Z462⟩,⟨Z1364,(R (R Z5329 u86 86) u90 90),Z1364,Z1364⟩,⟨Z2258,Z6246,Z2258,Z2258⟩,⟨Z3197,Z6933,Z3197,Z3197⟩⟩,⟨⟨Z692,Z4546,Z7762,Z692⟩,⟨Z1512,(R Z5540 u90 90),Z1512,Z1512⟩,⟨(R u113 Z2531 113),Z6554,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3318,Z7070,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3595,Z7233,(R u65 Z67 65)⟩,⟨Z937,(R Z4910 u76 76),Z937,Z937⟩,⟨(R u40 (R u36 Z1836 36) 40),Z5911,(R u40 (R u36 Z1836 36) 40),(R u40 (R u36 Z1836 36) 40)⟩,⟨(R u127 Z2834 127),Z6747,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z294 u86 86),Z3847,(R Z7441 u116 116),(R Z294 u86 86)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z5076 u86 86),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R Z2133 u106 106),Z6106,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3061 127),Z6847,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z4262 u86 86),(R Z7675 u116 116),(R (R Z510 u90 90) u106 106)⟩,⟨Z1398,(R Z5371 u86 86),Z1398,Z1398⟩,⟨(R Z2347 u111 111),Z6335,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3221,Z6973,Z3221,Z3221⟩⟩,⟨⟨Z714,(R Z4739 u76 76),Z7836,Z714⟩,⟨(R Z1549 u90 90),Z5587,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2549 49),Z6610,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3378,Z7109,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3656,(R Z7254 u116 116),(R u65 Z126 65)⟩,⟨(R u88 (R u84 Z1007 84) 88),(R Z4958 u76 76),(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,⟨Z1923,Z5982,Z1923,Z1923⟩,⟨Z2912,Z6775,Z2912,Z2912⟩⟩,⟨⟨Z349,Z3878,Z7488,Z349⟩,⟨(R Z1283 u90 90),(R Z5113 u90 90),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2151,(R Z6158 u116 116),Z2151,Z2151⟩,⟨Z3097,(R Z6875 u116 116),Z3097,Z3097⟩⟩,⟨⟨Z581,Z4322,Z7696,Z581⟩,⟨Z1447,(R Z5410 u86 86),Z1447,Z1447⟩,⟨Z2384,(R Z6439 u116 116),Z2384,Z2384⟩,⟨(R u63 Z3241 63),(R Z6998 u116 116),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4784 u86 86),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1629,Z5662,Z1629,Z1629⟩,⟨(R u113 Z2634 113),Z6671,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3452,Z7131,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3521,(R Z7167 u116 116),(R u65 Z21 65)⟩,⟨(R u15 Z766 15),(R Z4831 u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z5818 u106 106),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u113 Z2739 113),Z6713,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3722,(R Z7304 u116 116),(R u1 Z211 1)⟩,⟨Z1082,(R Z4990 u76 76),Z1082,Z1082⟩,⟨(R u40 Z1981 40),Z6030,(R u40 Z1981 40),(R u40 Z1981 40)⟩,⟨Z2981,Z6814,Z2981,Z2981⟩⟩,⟨⟨(R u65 Z434 65),Z4038,(R Z7624 u116 116),(R u65 Z434 65)⟩,⟨Z1305,Z5185,Z1305,Z1305⟩,⟨(R Z2236 u111 111),Z6214,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u127 Z3153 127),Z6904,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4462,(R Z7738 u116 116),(R u79 Z658 79)⟩,⟨Z1500,(R (R Z5514 u90 90) u106 106),Z1500,Z1500⟩,⟨(R u49 Z2515 49),(R Z6523 u116 116),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3271 63),Z7042,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3564,Z7200,(R u1 Z39 1)⟩,⟨Z864,(R Z4888 u106 106),Z864,Z864⟩,⟨(R u40 (R u36 Z1823 36) 40),(R Z5850 u106 106),(R u40 (R u36 Z1823 36) 40),(R u40 (R u36 Z1823 36) 40)⟩,⟨Z2781,Z6733,Z2781,Z2781⟩⟩,⟨⟨Z268,Z3799,Z7423,Z268⟩,⟨(R u88 Z1158 88),(R (R Z5040 u76 76) u106 106),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2084,Z6082,Z2084,Z2084⟩,⟨(R u63 Z3019 63),Z6833,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z472,(R Z4134 u90 90),(R Z7649 u116 116),Z472⟩,⟨Z1381,(R (R Z5338 u86 86) u90 90),Z1381,Z1381⟩,⟨Z2295,(R Z6282 u116 116),Z2295,Z2295⟩,⟨Z3201,Z6937,Z3201,Z3201⟩⟩,⟨⟨Z696,Z4697,(R Z7767 u116 116),Z696⟩,⟨Z1516,(R Z5563 u90 90),Z1516,Z1516⟩,⟨(R u113 Z2536 113),Z6562,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3322,Z7080,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3614,Z7237,(R u65 Z71 65)⟩,⟨(R Z941 u20 20),(R Z4920 u76 76),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1871,(R Z5943 u116 116),Z1871,Z1871⟩,⟨(R u127 Z2847 127),Z6752,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z314 15),Z3858,(R Z7450 u116 116),(R u15 Z314 15)⟩,⟨Z1236,(R Z5082 u86 86),Z1236,Z1236⟩,⟨Z2139,Z6126,Z2139,Z2139⟩,⟨Z3071,Z6852,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z519 15),(R Z4270 u86 86),Z7680,(R u15 Z519 15)⟩,⟨Z1406,(R Z5392 u86 86),Z1406,Z1406⟩,⟨Z2358,Z6346,Z2358,Z2358⟩,⟨Z3225,Z6981,Z3225,Z3225⟩⟩,⟨⟨Z718,(R Z4745 u76 76),Z7842,Z718⟩,⟨Z1553,(R Z5601 u106 106),Z1553,Z1553⟩,⟨(R u113 Z2573 113),(R Z6619 u116 116),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3395,Z7114,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3666,Z7263,(R u65 Z130 65)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z4965 u76 76),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u102 Z1958 102),Z5994,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u49 Z2929 49),Z6783,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z380,Z3883,(R Z7575 u116 116),Z380⟩,⟨Z1289,Z5127,Z1289,Z1289⟩,⟨Z2155,Z6166,Z2155,Z2155⟩,⟨Z3109,Z6880,Z3109,Z3109⟩⟩,⟨⟨Z589,(R Z4342 u106 106),(R Z7709 u116 116),Z589⟩,⟨Z1469,(R Z5419 u90 90),Z1469,Z1469⟩,⟨(R u102 Z2394 102),Z6454,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3248 127),Z7007,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4791 u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u88 Z1646 88),(R Z5692 u106 106),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u36 Z2655 36),(R Z6679 u116 116),(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3458,Z7135,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3531,Z7172,(R u65 Z25 65)⟩,⟨(R u79 Z792 79),(R Z4842 u106 106),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1791,Z5823,Z1791,Z1791⟩,⟨Z2750,Z6719,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z226 65),Z3741,Z7349,(R u65 Z226 65)⟩,⟨Z1086,(R Z5007 u76 76),Z1086,Z1086⟩,⟨Z2022,Z6042,Z2022,Z2022⟩,⟨Z2989,Z6819,Z2989,Z2989⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4060 u76 76) u86 86),Z7633,(R u65 Z446 65)⟩,⟨Z1309,(R (R Z5313 u86 86) u90 90),Z1309,Z1309⟩,⟨Z2242,(R Z6222 u116 116),Z2242,Z2242⟩,⟨(R u127 Z3164 127),Z6908,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z671,(R Z4486 u106 106),Z7754,Z671⟩,⟨Z1504,(R Z5520 u90 90),Z1504,Z1504⟩,⟨(R u49 Z2522 49),Z6534,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 (R u112 Z3293 112) 127),Z7049,(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3575,Z7217,(R u1 Z43 1)⟩,⟨(R Z888 u20 20),Z4901,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u36 Z1828 36),Z5855,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u102 Z2791 102),Z6738,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R Z272 u38 38),Z3816,Z7430,(R Z272 u38 38)⟩,⟨Z1167,(R Z5049 u76 76),Z1167,Z1167⟩,⟨Z2107,(R Z6090 u116 116),Z2107,Z2107⟩,⟨(R u63 Z3035 63),Z6837,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z480,Z4158,Z7656,Z480⟩,⟨Z1388,(R (R Z5345 u86 86) u106 106),Z1388,Z1388⟩,⟨Z2318,Z6306,Z2318,Z2318⟩,⟨Z3209,Z6945,Z3209,Z3209⟩⟩,⟨⟨Z704,Z4706,(R Z7791 u116 116),Z704⟩,⟨Z1520,(R (R Z5570 u90 90) u106 106),Z1520,Z1520⟩,⟨Z2541,Z6571,Z2541,Z2541⟩,⟨Z3327,Z7097,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3618,Z7244,(R u1 Z91 1)⟩,⟨(R u84 Z951 84),(R (R Z4941 u76 76) u86 86),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R Z1896 u38 38),Z5958,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2855,Z6756,Z2855,Z2855⟩⟩,⟨⟨(R u79 Z331 79),Z3864,Z7459,(R u79 Z331 79)⟩,⟨Z1248,(R Z5087 u86 86),Z1248,Z1248⟩,⟨Z2143,Z6135,Z2143,Z2143⟩,⟨Z3086,Z6857,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z551 79),(R Z4294 u86 86),Z7684,(R u79 Z551 79)⟩,⟨(R Z1416 u20 20),(R (R Z5398 u86 86) u106 106),(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨(R (R Z2372 u38 38) u48 48),Z6410,(R (R Z2372 u38 38) u48 48),(R (R Z2372 u38 38) u48 48)⟩,⟨Z3229,Z6987,Z3229,Z3229⟩⟩,⟨⟨Z722,(R Z4750 u76 76),Z7848,Z722⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5607,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2577 113),Z6627,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3420,Z7118,Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z152,Z3689,(R Z7280 u116 116),Z152⟩,⟨Z1038,(R (R (R Z4972 u76 76) u90 90) u106 106),Z1038,Z1038⟩,⟨(R u102 Z1968 102),Z6007,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u113 Z2943 113),Z6788,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u88 Z391 88),(R Z3911 u86 86),Z7583,(R u88 Z391 88)⟩,⟨Z1293,Z5146,Z1293,Z1293⟩,⟨Z2205,Z6182,Z2205,Z2205⟩,⟨(R Z3118 u116 116),Z6884,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u15 Z620 15),Z4362,(R Z7724 u116 116),(R u15 Z620 15)⟩,⟨Z1479,(R Z5430 u90 90),Z1479,Z1479⟩,⟨(R u112 Z2492 112),Z6478,(R u112 Z2492 112),(R u112 Z2492 112)⟩,⟨(R u127 Z3253 127),Z7026,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4798 u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1655,Z5729,Z1655,Z1655⟩,⟨Z2700,Z6687,Z2700,Z2700⟩,⟨Z3464,(R Z7142 u116 116),Z3464,Z3464⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3493,Z7159,(R u1 Z8 1)⟩,⟨(R u79 Z754 79),(R (R Z4819 u90 90) u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5737 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2717 49),Z6699,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3701,Z7286,(R (R Z189 u76 76) u100 100)⟩,⟨Z1065,(R Z4979 u76 76),Z1065,Z1065⟩,⟨(R (R u102 Z1973 102) u104 104),Z6015,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u113 Z2955 113),Z6806,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3990,Z7588,(R u1 Z408 1)⟩,⟨Z1298,Z5169,Z1298,Z1298⟩,⟨Z2218,Z6195,Z2218,Z2218⟩,⟨(R Z3123 u116 116),Z6895,(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4414 u90 90),Z7729,(R u15 Z634 15)⟩,⟨Z1491,(R Z5491 u106 106),Z1491,Z1491⟩,⟨(R u112 (R Z2503 u111 111) 112),Z6495,(R u112 (R Z2503 u111 111) 112),(R u112 (R Z2503 u111 111) 112)⟩,⟨(R u127 Z3261 127),Z7033,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3542,Z7190,(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4858,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1814 u100 100),Z5836,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2771,Z6726,Z2771,Z2771⟩⟩,⟨⟨(R u65 Z238 65),Z3763,(R Z7374 u116 116),(R u65 Z238 65)⟩,⟨(R Z1100 u24 24),(R Z5030 u76 76),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R Z2029 u111 111),Z6063,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R Z3012 u106 106),Z6825,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z455,(R Z4110 u76 76),(R Z7640 u116 116),Z455⟩,⟨Z1343,(R Z5324 u86 86),Z1343,Z1343⟩,⟨Z2252,Z6231,Z2252,Z2252⟩,⟨Z3194,Z6916,Z3194,Z3194⟩⟩,⟨⟨Z689,Z4522,Z7759,Z689⟩,⟨Z1509,(R Z5534 u90 90),Z1509,Z1509⟩,⟨(R u113 Z2528 113),Z6547,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 (R u112 Z3298 112) 127),Z7057,(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3591,Z7227,(R u65 Z64 65)⟩,⟨Z934,(R (R Z4907 u76 76) u90 90),Z934,Z934⟩,⟨(R u36 Z1833 36),Z5872,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u63 Z2814 63),Z6744,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u102 Z286 102),Z3829,Z7438,(R u102 Z286 102)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z5073 u86 86),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2125,Z6099,Z2125,Z2125⟩,⟨(R u127 Z3051 127),Z6844,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4254 u86 86),(R Z7664 u116 116),(R (R Z507 u76 76) u106 106)⟩,⟨Z1394,(R Z5365 u86 86),Z1394,Z1394⟩,⟨(R Z2342 u111 111),Z6326,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3216,Z6970,Z3216,Z3216⟩⟩,⟨⟨Z710,(R (R Z4735 u76 76) u86 86),(R Z7815 u116 116),Z710⟩,⟨Z1542,(R Z5584 u90 90),Z1542,Z1542⟩,⟨(R u49 Z2546 49),Z6595,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3373,Z7106,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3639,Z7251,(R u65 Z115 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R (R Z4950 u76 76) u86 86),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R u102 Z1905 102),Z5970,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u88 Z2889 88),Z6762,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u79 Z343 79),Z3875,(R Z7483 u116 116),(R u79 Z343 79)⟩,⟨Z1273,(R Z5104 u90 90),Z1273,Z1273⟩,⟨Z2148,Z6150,Z2148,Z2148⟩,⟨Z3094,(R Z6871 u116 116),Z3094,Z3094⟩⟩,⟨⟨Z568,(R Z4314 u90 90),Z7692,Z568⟩,⟨(R u84 Z1429 84),(R Z5405 u86 86),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u112 Z2378 112),Z6431,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u63 Z3237 63),Z6992,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4763,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1606,Z5650,Z1606,Z1606⟩,⟨(R u49 Z2610 49),(R Z6663 u116 116),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3437,Z7126,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3500,Z7163,(R u1 Z18 1)⟩,⟨(R u15 Z761 15),(R Z4825 u90 90),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1712,Z5751,Z1712,Z1712⟩,⟨(R u113 Z2732 113),(R Z6707 u116 116),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3716,(R Z7291 u116 116),(R u1 Z200 1)⟩,⟨(R Z1074 u86 86),(R Z4986 u76 76),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1977,Z6023,Z1977,Z1977⟩,⟨Z2965,Z6810,Z2965,Z2965⟩⟩,⟨⟨(R u1 Z420 1),Z4006,(R Z7602 u116 116),(R u1 Z420 1)⟩,⟨Z1302,(R Z5177 u106 106),Z1302,Z1302⟩,⟨Z2229,Z6203,Z2229,Z2229⟩,⟨(R u63 Z3140 63),Z6899,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4422,Z7735,(R u79 Z648 79)⟩,⟨Z1496,Z5508,Z1496,Z1496⟩,⟨(R u49 Z2510 49),Z6518,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3266 63),Z7038,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3559,Z7196,(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4884 u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u36 Z1820 36),(R Z5844 u106 106),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R Z2777 u38 38),Z6730,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z258,Z3773,(R Z7420 u116 116),Z258⟩,⟨(R Z1153 u24 24),(R (R Z5036 u76 76) u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u40 (R u36 Z2049 36) 40),Z6071,(R u40 (R u36 Z2049 36) 40),(R u40 (R u36 Z2049 36) 40)⟩,⟨(R (R Z3016 u90 90) u106 106),Z6829,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨Z463,(R Z4126 u86 86),Z7646,Z463⟩,⟨Z1369,(R (R Z5332 u86 86) u90 90),Z1369,Z1369⟩,⟨(R u36 Z2262 36),Z6250,(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3198,Z6934,Z3198,Z3198⟩⟩,⟨⟨Z693,Z4550,(R Z7763 u116 116),Z693⟩,⟨Z1513,(R Z5541 u90 90),Z1513,Z1513⟩,⟨(R u113 Z2533 113),Z6555,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3319,Z7071,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3596,Z7234,(R u65 Z68 65)⟩,⟨(R Z938 u20 20),(R Z4916 u76 76),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u40 (R u36 Z1837 36) 40),Z5915,(R u40 (R u36 Z1837 36) 40),(R u40 (R u36 Z1837 36) 40)⟩,⟨(R u127 Z2837 127),Z6748,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z300,Z3848,Z7442,Z300⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z5077 u86 86),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R Z2134 u106 106),Z6110,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3062 127),Z6848,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),(R Z4263 u86 86),Z7677,(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨Z1400,(R Z5372 u86 86),Z1400,Z1400⟩,⟨Z2348,(R Z6338 u116 116),Z2348,Z2348⟩,⟨Z3222,Z6977,Z3222,Z3222⟩⟩,⟨⟨Z715,(R Z4740 u76 76),Z7839,Z715⟩,⟨(R Z1550 u86 86),(R Z5591 u106 106),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 Z2550 49),Z6611,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3380,Z7110,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3661,Z7255,(R u65 Z127 65)⟩,⟨(R u88 (R u84 Z1008 84) 88),(R (R Z4959 u76 76) u106 106),(R u88 (R u84 Z1008 84) 88),(R u88 (R u84 Z1008 84) 88)⟩,⟨(R u102 Z1955 102),Z5986,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u49 Z2920 49),Z6780,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z353,Z3879,Z7567,Z353⟩,⟨(R Z1285 u90 90),(R Z5114 u90 90),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2152,(R Z6159 u116 116),Z2152,Z2152⟩,⟨Z3100,Z6876,Z3100,Z3100⟩⟩,⟨⟨Z586,Z4326,Z7700,Z586⟩,⟨Z1452,(R Z5415 u86 86),Z1452,Z1452⟩,⟨(R u112 (R u102 Z2388 102) 112),Z6442,(R u112 (R u102 Z2388 102) 112),(R u112 (R u102 Z2388 102) 112)⟩,⟨(R u63 Z3242 63),Z6999,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4785 u86 86) u90 90),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1630 u24 24),(R Z5680 u106 106),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2635 113),Z6674,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3454,Z7132,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3524,Z7169,(R u65 Z22 65)⟩,⟨(R u79 Z786 79),Z4833,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1765,(R Z5820 u106 106),Z1765,Z1765⟩,⟨(R u113 Z2743 113),Z6714,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3735,Z7321,(R u1 Z213 1)⟩,⟨Z1083,(R (R Z4995 u76 76) u106 106),Z1083,Z1083⟩,⟨Z2003,Z6031,Z2003,Z2003⟩,⟨Z2984,(R Z6815 u116 116),Z2984,Z2984⟩⟩,⟨⟨(R u65 Z437 65),Z4046,Z7626,(R u65 Z437 65)⟩,⟨Z1306,Z5186,Z1306,Z1306⟩,⟨(R Z2238 u111 111),Z6215,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u127 Z3154 127),Z6905,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4466,Z7739,(R u79 Z659 79)⟩,⟨Z1501,(R Z5516 u90 90),Z1501,Z1501⟩,⟨(R u49 Z2518 49),Z6526,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3273 63),Z7043,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3566,Z7201,(R u1 Z40 1)⟩,⟨(R Z885 u20 20),Z4889,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u40 (R u36 Z1824 36) 40),(R Z5851 u106 106),(R u40 (R u36 Z1824 36) 40),(R u40 (R u36 Z1824 36) 40)⟩,⟨(R u102 Z2782 102),Z6735,(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R Z269 u38 38),Z3810,Z7424,(R Z269 u38 38)⟩,⟨(R u88 Z1159 88),(R Z5042 u76 76),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2096,Z6083,Z2096,Z2096⟩,⟨(R u63 Z3023 63),Z6834,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z475,Z4138,Z7650,Z475⟩,⟨Z1382,(R (R Z5339 u86 86) u90 90),Z1382,Z1382⟩,⟨Z2300,Z6286,Z2300,Z2300⟩,⟨Z3202,Z6941,Z3202,Z3202⟩⟩,⟨⟨Z697,Z4698,Z7768,Z697⟩,⟨Z1517,(R Z5564 u90 90),Z1517,Z1517⟩,⟨(R u113 Z2537 113),Z6563,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3324,Z7081,Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z87,Z3615,Z7238,Z87⟩,⟨(R u84 Z948 84),(R (R Z4937 u76 76) u86 86),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1892 u38 38),Z5951,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u127 Z2849 127),Z6753,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z317 15),Z3860,Z7451,(R u15 Z317 15)⟩,⟨Z1238,(R Z5083 u86 86),Z1238,Z1238⟩,⟨Z2140,Z6130,Z2140,Z2140⟩,⟨Z3075,(R Z6853 u116 116),Z3075,Z3075⟩⟩,⟨⟨(R u15 Z524 15),(R Z4271 u86 86),Z7681,(R u15 Z524 15)⟩,⟨Z1407,(R Z5394 u86 86),Z1407,Z1407⟩,⟨Z2367,Z6347,Z2367,Z2367⟩,⟨Z3226,Z6982,Z3226,Z3226⟩⟩,⟨⟨Z719,(R Z4746 u76 76),Z7845,Z719⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5603,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2574 113),Z6622,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3412,(R Z7115 u116 116),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z139,Z3668,Z7264,Z139⟩,⟨Z1023,(R (R Z4966 u76 76) u90 90),Z1023,Z1023⟩,⟨(R u102 Z1959 102),Z5995,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u49 Z2930 49),Z6784,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u88 Z382 88),Z3884,Z7576,(R u88 Z382 88)⟩,⟨Z1290,(R Z5131 u106 106),Z1290,Z1290⟩,⟨Z2156,Z6167,Z2156,Z2156⟩,⟨Z3110,(R Z6881 u116 116),Z3110,Z3110⟩⟩,⟨⟨Z590,Z4346,Z7711,Z590⟩,⟨Z1470,(R Z5420 u90 90),Z1470,Z1470⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6455,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3249 127),(R Z7013 u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4792 u86 86) u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u88 Z1647 88),(R Z5725 u106 106),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u36 Z2661 36),Z6682,(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨Z3460,Z7136,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3536,Z7177,(R u65 Z26 65)⟩,⟨(R u112 (R u79 Z793 79) 112),Z4851,(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨Z1808,Z5829,Z1808,Z1808⟩,⟨Z2753,Z6720,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z227 65),Z3745,(R Z7350 u116 116),(R u65 Z227 65)⟩,⟨Z1093,(R Z5009 u76 76),Z1093,Z1093⟩,⟨(R (R Z2024 u104 104) u111 111),Z6050,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨Z2990,Z6820,Z2990,Z2990⟩⟩,⟨⟨(R u65 Z447 65),(R Z4062 u76 76),Z7635,(R u65 Z447 65)⟩,⟨Z1310,(R Z5314 u86 86),Z1310,Z1310⟩,⟨(R u36 Z2244 36),(R Z6223 u116 116),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R u127 Z3166 127),Z6911,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z676,Z4494,Z7755,Z676⟩,⟨Z1505,(R Z5521 u90 90),Z1505,Z1505⟩,⟨(R u49 Z2524 49),Z6535,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3294 127),(R Z7050 u116 116),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3579,Z7222,(R u1 Z44 1)⟩,⟨Z889,Z4902,Z889,Z889⟩,⟨(R u40 (R u36 Z1829 36) 40),Z5856,(R u40 (R u36 Z1829 36) 40),(R u40 (R u36 Z1829 36) 40)⟩,⟨(R u102 Z2793 102),Z6739,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R Z273 u38 38),Z3817,(R Z7431 u116 116),(R Z273 u38 38)⟩,⟨Z1168,(R Z5050 u76 76),Z1168,Z1168⟩,⟨Z2108,(R Z6091 u116 116),Z2108,Z2108⟩,⟨(R u63 Z3037 63),Z6838,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z481,Z4170,(R Z7657 u116 116),Z481⟩,⟨Z1389,(R Z5349 u86 86),Z1389,Z1389⟩,⟨Z2319,Z6307,Z2319,Z2319⟩,⟨Z3210,Z6959,Z3210,Z3210⟩⟩,⟨⟨Z705,Z4722,(R Z7794 u116 116),Z705⟩,⟨Z1525,(R (R Z5571 u90 90) u106 106),Z1525,Z1525⟩,⟨(R u49 Z2542 49),Z6579,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3351,Z7098,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3619,(R Z7245 u116 116),(R u1 Z101 1)⟩,⟨(R u84 Z952 84),(R (R Z4944 u76 76) u86 86),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1897,Z5959,Z1897,Z1897⟩,⟨Z2859,Z6758,Z2859,Z2859⟩⟩,⟨⟨(R u79 Z334 79),Z3866,(R Z7465 u116 116),(R u79 Z334 79)⟩,⟨Z1256,(R Z5088 u90 90),Z1256,Z1256⟩,⟨Z2144,Z6138,Z2144,Z2144⟩,⟨Z3087,Z6859,Z3087,Z3087⟩⟩,⟨⟨(R u79 Z555 79),(R Z4303 u86 86),(R Z7685 u116 116),(R u79 Z555 79)⟩,⟨(R Z1418 u20 20),(R (R Z5400 u86 86) u106 106),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R Z2373 u38 38),Z6411,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u63 Z3232 63),Z6988,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z723,(R Z4752 u86 86),(R Z7849 u116 116),Z723⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5630,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2593 u116 116),Z6654,(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3432,Z7119,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3690,Z7281,(R u36 Z159 36)⟩,⟨Z1046,(R (R Z4973 u76 76) u90 90),Z1046,Z1046⟩,⟨(R u102 Z1969 102),Z6010,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u113 Z2946 113),Z6789,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u88 Z393 88),Z3971,Z7584,(R u88 Z393 88)⟩,⟨Z1294,Z5147,Z1294,Z1294⟩,⟨Z2211,Z6186,Z2211,Z2211⟩,⟨(R Z3119 u116 116),Z6886,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u15 Z621 15),Z4366,Z7725,(R u15 Z621 15)⟩,⟨Z1480,(R Z5436 u106 106),Z1480,Z1480⟩,⟨(R u112 Z2493 112),(R Z6482 u116 116),(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨(R u127 Z3254 127),(R Z7028 u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4806 u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5730,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2701 49),(R Z6690 u116 116),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3465,Z7144,Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3495,(R Z7160 u116 116),(R u1 Z9 1)⟩,⟨(R (R u79 Z757 79) u111 111),(R Z4821 u90 90),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5738,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2719 49),(R Z6702 u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z194,Z3703,(R Z7287 u116 116),Z194⟩,⟨(R Z1070 u86 86),(R Z4980 u76 76),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R (R u102 Z1974 102) u104 104),(R Z6018 u116 116),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u113 Z2956 113),Z6807,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z411 1),(R Z3994 u90 90),Z7592,(R u1 Z411 1)⟩,⟨Z1299,(R Z5173 u106 106),Z1299,Z1299⟩,⟨Z2219,Z6198,Z2219,Z2219⟩,⟨Z3124,Z6896,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z645 79),(R Z4416 u90 90),(R Z7730 u116 116),(R u79 Z645 79)⟩,⟨Z1492,(R Z5492 u106 106),Z1492,Z1492⟩,⟨(R u112 (R (R Z2504 u104 104) u111 111) 112),Z6502,(R u112 (R (R Z2504 u104 104) u111 111) 112),(R u112 (R (R Z2504 u104 104) u111 111) 112)⟩,⟨(R u127 (R Z3263 u111 111) 127),(R Z7034 u116 116),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3553,Z7191,(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4876 u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1815 u100 100),(R Z5838 u106 106),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2774 u38 38),Z6727,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u65 Z239 65),Z3765,(R Z7395 u116 116),(R u65 Z239 65)⟩,⟨Z1129,(R Z5031 u76 76),Z1129,Z1129⟩,⟨(R u40 (R u36 Z2036 36) 40),Z6066,(R u40 (R u36 Z2036 36) 40),(R u40 (R u36 Z2036 36) 40)⟩,⟨(R Z3013 u90 90),(R Z6826 u116 116),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z459,(R Z4114 u76 76),Z7641,Z459⟩,⟨Z1355,(R (R Z5327 u86 86) u90 90),Z1355,Z1355⟩,⟨(R u36 Z2256 36),Z6234,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3195,Z6921,Z3195,Z3195⟩⟩,⟨⟨Z690,Z4534,(R Z7760 u116 116),Z690⟩,⟨Z1510,(R (R Z5535 u90 90) u106 106),Z1510,Z1510⟩,⟨(R u113 Z2529 113),Z6550,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 (R u112 Z3300 112) 127),Z7058,(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3593,Z7228,(R u65 Z65 65)⟩,⟨Z935,(R Z4908 u76 76),Z935,Z935⟩,⟨(R u36 Z1834 36),Z5903,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u63 Z2815 63),(R Z6745 u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u102 Z288 102),Z3830,Z7439,(R u102 Z288 102)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R (R Z5074 u86 86) u90 90),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R Z2130 u106 106),Z6102,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3056 127),(R Z6845 u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),(R (R Z4258 u86 86) u90 90),Z7673,(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨Z1395,(R (R Z5366 u86 86) u106 106),Z1395,Z1395⟩,⟨(R Z2344 u111 111),Z6330,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3218,Z6971,Z3218,Z3218⟩⟩,⟨⟨Z711,(R (R Z4737 u76 76) u90 90),Z7817,Z711⟩,⟨(R (R Z1547 u86 86) u90 90),(R Z5585 u90 90),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u49 Z2547 49),Z6599,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3375,Z7107,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3641,Z7252,(R u65 Z116 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R (R Z4951 u76 76) u86 86),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R u102 Z1906 102),Z5978,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u88 Z2900 88),Z6763,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u79 Z344 79),Z3876,(R Z7486 u116 116),(R u79 Z344 79)⟩,⟨Z1274,(R (R Z5108 u90 90) u106 106),Z1274,Z1274⟩,⟨Z2149,Z6151,Z2149,Z2149⟩,⟨Z3095,Z6872,Z3095,Z3095⟩⟩,⟨⟨Z576,(R Z4315 u90 90),(R Z7694 u116 116),Z576⟩,⟨(R u84 Z1438 84),(R Z5406 u86 86),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u102 Z2382 102),Z6434,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3238 63),Z6995,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4765,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1627 u24 24),Z5652,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2632 113),Z6666,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3439,Z7127,Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3517,(R Z7164 u116 116),(R u65 Z19 65)⟩,⟨(R u15 Z763 15),Z4827,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1737 u38 38),Z5752,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2733 113),Z6710,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3718,Z7292,(R u1 Z201 1)⟩,⟨Z1075,(R Z4988 u76 76),Z1075,Z1075⟩,⟨(R u40 Z1978 40),Z6026,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z2977,Z6812,Z2977,Z2977⟩⟩,⟨⟨(R u1 Z423 1),(R Z4022 u106 106),Z7604,(R u1 Z423 1)⟩,⟨Z1303,Z5178,Z1303,Z1303⟩,⟨Z2230,Z6210,Z2230,Z2230⟩,⟨(R u127 Z3151 127),Z6900,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4426,Z7736,(R u79 Z656 79)⟩,⟨Z1497,(R Z5509 u90 90),Z1497,Z1497⟩,⟨(R u49 Z2511 49),(R Z6521 u116 116),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3268 63),Z7040,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3561,Z7197,(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4886 u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u36 Z1821 36),(R Z5845 u106 106),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R Z2778 u38 38),Z6731,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z261,Z3774,Z7421,Z261⟩,⟨(R Z1154 u24 24),(R (R Z5037 u76 76) u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R (R u40 (R Z2054 u38 38) 40) u48 48),Z6078,(R (R u40 (R Z2054 u38 38) 40) u48 48),(R (R u40 (R Z2054 u38 38) 40) u48 48)⟩,⟨(R (R Z3017 u90 90) u106 106),Z6830,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨Z466,(R Z4127 u86 86),Z7647,Z466⟩,⟨Z1370,(R (R (R Z5333 u86 86) u90 90) u106 106),Z1370,Z1370⟩,⟨(R u112 Z2274 112),Z6254,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3199,Z6935,Z3199,Z3199⟩⟩,⟨⟨Z694,(R Z4661 u106 106),Z7765,Z694⟩,⟨Z1514,(R (R Z5559 u90 90) u106 106),Z1514,Z1514⟩,⟨(R u113 Z2534 113),(R Z6558 u116 116),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3320,Z7072,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3602,(R Z7235 u116 116),(R u65 Z69 65)⟩,⟨(R Z939 u20 20),(R Z4918 u76 76),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R u36 Z1838 36),Z5931,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u127 Z2840 127),Z6749,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 Z308 15),Z3849,Z7443,(R u15 Z308 15)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z5080 u86 86),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2137,Z6118,Z2137,Z2137⟩,⟨(R u127 Z3063 127),Z6850,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4266 u86 86),Z7678,(R u15 Z517 15)⟩,⟨Z1401,(R (R Z5390 u86 86) u106 106),Z1401,Z1401⟩,⟨Z2354,(R Z6339 u116 116),Z2354,Z2354⟩,⟨Z3223,(R Z6979 u116 116),Z3223,Z3223⟩⟩,⟨⟨Z716,(R Z4743 u76 76),(R Z7840 u116 116),Z716⟩,⟨(R (R Z1551 u86 86) u90 90),Z5597,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u49 Z2551 49),Z6615,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3393,Z7112,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3663,Z7256,(R u65 Z128 65)⟩,⟨(R u84 Z1010 84),(R Z4961 u76 76),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u102 Z1956 102),Z5990,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u49 Z2921 49),Z6781,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u40 Z366 40),Z3880,Z7568,(R u40 Z366 40)⟩,⟨(R Z1286 u90 90),Z5116,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2153,Z6162,Z2153,Z2153⟩,⟨Z3101,Z6877,Z3101,Z3101⟩⟩,⟨⟨Z587,Z4338,(R Z7702 u116 116),Z587⟩,⟨Z1464,(R Z5416 u86 86),Z1464,Z1464⟩,⟨(R u112 (R u102 Z2389 102) 112),Z6446,(R u112 (R u102 Z2389 102) 112),(R u112 (R u102 Z2389 102) 112)⟩,⟨(R u63 Z3244 63),Z7000,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4786 u86 86),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1631 u24 24),(R Z5688 u106 106),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2636 113),Z6675,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3455,Z7133,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3527,(R Z7170 u116 116),(R u65 Z23 65)⟩,⟨(R u79 Z787 79),Z4835,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u36 Z1770 36),(R Z5821 u106 106),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2744 113),Z6716,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3737,Z7332,(R u65 Z221 65)⟩,⟨Z1084,(R Z5004 u76 76),Z1084,Z1084⟩,⟨Z2015,Z6034,Z2015,Z2015⟩,⟨Z2987,Z6817,Z2987,Z2987⟩⟩,⟨⟨(R u65 Z440 65),(R Z4050 u76 76),(R Z7630 u116 116),(R u65 Z440 65)⟩,⟨Z1307,Z5190,Z1307,Z1307⟩,⟨(R Z2240 u111 111),Z6218,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u127 Z3162 127),Z6906,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4470,Z7740,(R u79 Z660 79)⟩,⟨Z1502,(R Z5518 u90 90),Z1502,Z1502⟩,⟨(R u49 Z2519 49),Z6530,(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨(R u127 Z3291 127),Z7047,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3572,Z7215,(R u1 Z41 1)⟩,⟨(R Z886 u20 20),Z4896,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R u40 (R u36 Z1825 36) 40),(R Z5852 u106 106),(R u40 (R u36 Z1825 36) 40),(R u40 (R u36 Z1825 36) 40)⟩,⟨(R u102 Z2787 102),Z6736,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R Z270 u38 38),Z3813,Z7425,(R Z270 u38 38)⟩,⟨(R u88 Z1161 88),(R Z5045 u76 76),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2104,Z6086,Z2104,Z2104⟩,⟨(R u63 Z3024 63),Z6835,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z477,Z4142,Z7651,Z477⟩,⟨Z1383,(R Z5340 u86 86),Z1383,Z1383⟩,⟨Z2312,Z6290,Z2312,Z2312⟩,⟨Z3203,(R Z6943 u116 116),Z3203,Z3203⟩⟩,⟨⟨Z702,Z4699,(R Z7784 u116 116),Z702⟩,⟨Z1518,(R (R Z5567 u90 90) u106 106),Z1518,Z1518⟩,⟨(R u113 Z2538 113),Z6566,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3325,Z7095,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z88,Z3616,Z7239,Z88⟩,⟨(R u84 Z949 84),(R (R (R Z4938 u76 76) u86 86) u90 90),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R Z1893 u38 38),Z5954,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z2850 127),Z6754,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3861,Z7452,(R u15 Z320 15)⟩,⟨Z1241,(R Z5085 u86 86),Z1241,Z1241⟩,⟨Z2141,Z6131,Z2141,Z2141⟩,⟨Z3084,Z6854,Z3084,Z3084⟩⟩,⟨⟨(R u15 Z530 15),(R (R Z4286 u86 86) u106 106),(R Z7682 u116 116),(R u15 Z530 15)⟩,⟨Z1410,(R Z5396 u86 86),Z1410,Z1410⟩,⟨(R (R Z2369 u38 38) u48 48),Z6406,(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,⟨Z3227,Z6983,Z3227,Z3227⟩⟩,⟨⟨Z720,(R Z4748 u76 76),(R Z7846 u116 116),Z720⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5605,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2575 113),Z6623,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3417,Z7116,Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z141,Z3670,(R Z7269 u116 116),Z141⟩,⟨Z1025,(R (R Z4967 u76 76) u90 90),Z1025,Z1025⟩,⟨(R u102 Z1960 102),Z5998,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u49 Z2932 49),Z6785,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u88 Z385 88),Z3885,Z7577,(R u88 Z385 88)⟩,⟨Z1291,Z5137,Z1291,Z1291⟩,⟨Z2159,Z6170,Z2159,Z2159⟩,⟨Z3113,(R Z6882 u116 116),Z3113,Z3113⟩⟩,⟨⟨Z591,Z4350,Z7719,Z591⟩,⟨Z1471,(R (R Z5424 u90 90) u106 106),Z1471,Z1471⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6462,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3250 127),Z7023,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4794 u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u88 Z1649 88),Z5726,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u36 Z2664 36),Z6683,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3462,Z7139,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3538,(R Z7185 u116 116),(R u65 Z27 65)⟩,⟨(R u112 (R u79 Z794 79) 112),(R Z4852 u106 106),(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨Z1809,Z5830,Z1809,Z1809⟩,⟨Z2755,Z6721,Z2755,Z2755⟩⟩,⟨⟨(R u65 Z232 65),Z3746,Z7351,(R u65 Z232 65)⟩,⟨Z1094,(R Z5010 u76 76),Z1094,Z1094⟩,⟨(R (R Z2025 u104 104) u111 111),Z6054,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨Z2991,Z6821,Z2991,Z2991⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4066 u76 76) u90 90),Z7637,(R u65 Z449 65)⟩,⟨Z1311,(R Z5315 u86 86),Z1311,Z1311⟩,⟨Z2246,Z6226,Z2246,Z2246⟩,⟨Z3175,Z6912,Z3175,Z3175⟩⟩,⟨⟨Z682,Z4502,(R Z7756 u116 116),Z682⟩,⟨Z1506,(R (R Z5525 u90 90) u106 106),Z1506,Z1506⟩,⟨(R u113 Z2525 113),Z6538,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3295 127),Z7051,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3582,(R Z7224 u116 116),(R u1 Z45 1)⟩,⟨(R u84 Z906 84),Z4903,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u40 (R u36 Z1830 36) 40),Z5866,(R u40 (R u36 Z1830 36) 40),(R u40 (R u36 Z1830 36) 40)⟩,⟨(R u102 Z2796 102),Z6740,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨Z275,Z3823,Z7432,Z275⟩,⟨Z1171,(R Z5054 u76 76),Z1171,Z1171⟩,⟨Z2109,Z6094,Z2109,Z2109⟩,⟨(R u127 Z3045 127),Z6839,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z483,Z4178,Z7658,Z483⟩,⟨Z1390,(R Z5350 u86 86),Z1390,Z1390⟩,⟨Z2326,Z6310,Z2326,Z2326⟩,⟨Z3212,Z6960,Z3212,Z3212⟩⟩,⟨⟨Z707,Z4726,(R Z7795 u116 116),Z707⟩,⟨Z1529,(R Z5572 u90 90),Z1529,Z1529⟩,⟨(R u49 Z2543 49),Z6587,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3352,Z7102,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3620,Z7246,(R u1 Z102 1)⟩,⟨Z969,(R (R (R Z4945 u76 76) u86 86) u106 106),Z969,Z969⟩,⟨(R u102 Z1899 102),Z5962,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2860,Z6759,Z2860,Z2860⟩⟩,⟨⟨(R u79 Z335 79),Z3868,(R Z7480 u116 116),(R u79 Z335 79)⟩,⟨Z1257,(R Z5095 u106 106),Z1257,Z1257⟩,⟨Z2145,Z6139,Z2145,Z2145⟩,⟨Z3091,(R Z6860 u116 116),Z3091,Z3091⟩⟩,⟨⟨(R u79 Z556 79),(R Z4306 u86 86),(R Z7686 u116 116),(R u79 Z556 79)⟩,⟨(R Z1420 u20 20),(R (R Z5401 u86 86) u106 106),(R Z1420 u20 20),(R Z1420 u20 20)⟩,⟨(R (R Z2374 u38 38) u48 48),Z6418,(R (R Z2374 u38 38) u48 48),(R (R Z2374 u38 38) u48 48)⟩,⟨(R u63 Z3233 63),(R Z6989 u116 116),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4754 u90 90),(R Z7850 u116 116),(R u15 Z726 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5635 u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2598 49),Z6655,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3433,Z7123,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3694,Z7282,(R Z162 u20 20)⟩,⟨Z1048,(R (R Z4974 u76 76) u90 90),Z1048,Z1048⟩,⟨(R u102 Z1970 102),Z6011,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u113 Z2947 113),(R Z6790 u116 116),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u88 Z396 88),Z3978,(R Z7585 u116 116),(R u88 Z396 88)⟩,⟨Z1295,(R Z5165 u106 106),Z1295,Z1295⟩,⟨Z2212,Z6190,Z2212,Z2212⟩,⟨Z3120,Z6889,Z3120,Z3120⟩⟩,⟨⟨(R u15 Z622 15),(R Z4374 u90 90),Z7726,(R u15 Z622 15)⟩,⟨Z1481,(R Z5457 u106 106),Z1481,Z1481⟩,⟨(R u112 Z2499 112),Z6486,(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨(R u127 Z3256 127),Z7029,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4813 u90 90),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5733 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2706 49),(R Z6691 u116 116),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3488,(R Z7149 u116 116),Z3488,Z3488⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33304 ok33304)
