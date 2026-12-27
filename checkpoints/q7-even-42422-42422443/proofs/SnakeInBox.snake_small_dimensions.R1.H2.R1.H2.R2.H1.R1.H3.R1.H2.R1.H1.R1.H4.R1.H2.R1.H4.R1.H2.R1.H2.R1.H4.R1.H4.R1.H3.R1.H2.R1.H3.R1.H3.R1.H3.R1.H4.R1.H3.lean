import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1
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
private def s17485 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 900805694897848348) (lf 57349) (lf 57349)) (node (lf 9224227823600260169882) (lf 1564776) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6778560549) (lf 13556842570) (lf 6778560549) (lf 6778560549)) (lf 3539315)) (node (node (lf 13758603405) (lf 112155286831158) (lf 13758603405) (lf 13758603405)) (node (lf 57729259986953) (lf 666609717644263436) (lf 57729259986953) (lf 57729259986953)) (lf 7986896951) (lf 10939269166)) (node (node (lf 12550627475) (lf 963880278936961096) (lf 12550627475) (lf 12550627475)) (node (lf 102158438020456222074355730) (lf 882786896731209748) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 3211529) (lf 117653515730960)) (node (node (lf 319523) (lf 122604942458892) (lf 319523) (lf 319523)) (node (lf 68725987057693) (lf 1062970465587003430) (lf 68725987057693) (lf 68725987057693)) (lf 3260741) (lf 5637586968))) (node (node (node (lf 7158066364012550996100) (lf 9298140883638609985564) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 138551150198940) (lf 81366276538376) (lf 138551150198940) (lf 138551150198940)) (lf 7315742763) (lf 112161125400643)) (node (node (lf 5570207763) (lf 8265042167208377647162) (lf 5570207763) (lf 5570207763)) (node (lf 99740291179273090748661770) (lf 103363488743436) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 16846315707) (lf 10939662390)) (node (node (lf 86322065875085) (lf 9298167931624653324364) (lf 86322065875085) (lf 86322065875085)) (node (lf 51132995510293) (lf 1062930883168501780) (lf 51132995510293) (lf 51132995510293)) (lf 3408153) (lf 112155286683664)) (node (node (lf 15772115115) (lf 778276) (lf 15772115115) (lf 15772115115)) (node (lf 139103053652125) (lf 882803389405626418) (lf 139103053652125) (lf 139103053652125)) (lf 3408207) (lf 963880277192015896))) (node (node (node (lf 2617319431) (lf 112155286831150) (lf 2617319431) (lf 2617319431)) (node (lf 1630403) (lf 846770192460890120) (lf 1630403) (lf 1630403)) (lf 16980484331) (lf 85764256006168)) (node (node (lf 83418980732527781374738436) (lf 927853678659469376) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 59928551710733) (lf 990868890010189836) (lf 59928551710733) (lf 59928551710733)) (lf 16980484317) (lf 123156241842240)) (node (node (lf 8117414157133615890572) (lf 9298140915524447191126) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 53332287332377) (lf 1062952873400696868) (lf 53332287332377) (lf 53332287332377)) (lf 3309861) (lf 119852807749648)) (node (node (lf 7718002739) (lf 14965997606) (lf 7718002739) (lf 7718002739)) (node (lf 106390194929471084095537184) (lf 108864268189756) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3244381) (lf 117655261069336))) (node (node (node (lf 5033271307) (lf 1135019264605519918) (lf 5033271307) (lf 5033271307)) (node (lf 98531217821735768226848834) (lf 990899676335603720) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 7986896979) (lf 89620667088924)) (node (node (lf 117657878806662) (lf 1008926169741606976) (lf 117657878806662) (lf 117657878806662)) (node (lf 1695823) (lf 9932423188) (lf 1695823) (lf 1695823)) (lf 8658067553) (lf 119857706909780)) (node (node (lf 1237135) (lf 778248) (lf 1237135) (lf 1237135)) (node (lf 1810525) (lf 6980042788) (lf 1810525) (lf 1810525)) (lf 3359031) (lf 918820090991050776)) (node (node (lf 11437260579116744491030) (lf 14966882372) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1876131) (lf 13154058308) (lf 1876131) (lf 1876131)) (lf 3178857) (lf 85767544553500)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7896125283639350624284) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 68723839311931) (lf 15838576735) (lf 68723839311931) (lf 68723839311931)) (node (lf 1892455) (lf 14093582418) (lf 1892455) (lf 1892455)) (lf 3219847)) (node (node (lf 3154255887) (lf 119852807913526) (lf 3154255887) (lf 3154255887)) (node (lf 57730333745161) (lf 9395535884) (lf 57730333745161) (lf 57730333745161)) (lf 8389615723) (lf 10939433006)) (node (node (lf 1286173) (lf 1008916275210747976) (lf 1286173) (lf 1286173)) (node (lf 981902380672499858) (lf 111060607123476) (lf 981902380672499858) (lf 981902380672499858)) (lf 3178765) (lf 138546786795536)) (node (node (lf 1466531) (lf 846758100181942292) (lf 1466531) (lf 1466531)) (node (lf 68725718491165) (lf 846770195413827626) (lf 68725718491165) (lf 68725718491165)) (lf 3211591) (lf 1135009369000722456))) (node (node (node (lf 2483101701) (lf 5637586990) (lf 2483101701) (lf 2483101701)) (node (lf 516143) (lf 9932275720) (lf 516143) (lf 516143)) (lf 16040943787) (lf 89620666875920)) (node (node (lf 12013707411) (lf 927843783457488954) (lf 12013707411) (lf 12013707411)) (node (lf 129207314784459) (lf 8117450174931155845132) (lf 129207314784459) (lf 129207314784459)) (lf 2072701) (lf 927843788759089210)) (node (node (lf 88521223348365) (lf 8265123242996786741326) (lf 88521223348365) (lf 88521223348365)) (node (lf 48934106488855) (lf 6979633188) (lf 48934106488855) (lf 48934106488855)) (lf 3391773) (lf 7516569616)) (node (node (lf 1941675) (lf 14965997604) (lf 1941675) (lf 1941675)) (node (lf 1135028616763637916) (lf 115460666966066) (lf 1135028616763637916) (lf 1135028616763637916)) (lf 3162451) (lf 112155823800344))) (node (node (node (lf 13355835527) (lf 123151745286190) (lf 13355835527) (lf 13355835527)) (node (lf 46734412161093) (lf 11945787400) (lf 46734412161093) (lf 46734412161093)) (lf 1135037413930598604) (lf 10939269144)) (node (node (lf 10000416900) (lf 1008918473160097856) (lf 10000416900) (lf 10000416900)) (node (lf 59929625468941) (lf 1062926485121990668) (lf 59929625468941) (lf 59929625468941)) (lf 1056891) (lf 963880284506996808)) (node (node (lf 221199) (lf 105012755791880) (lf 221199) (lf 221199)) (node (lf 1794139) (lf 107759119400996) (lf 1794139) (lf 1794139)) (lf 3227943) (lf 1008916274136809488)) (node (node (lf 1089973376418857106) (lf 1004406082942500914) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 123709958095008) (lf 120958896275516) (lf 123709958095008) (lf 123709958095008)) (lf 3375457) (lf 1135030259721961496))) (node (node (node (lf 9597722763) (lf 119852807913518) (lf 9597722763) (lf 9597722763)) (node (lf 127007486189767) (lf 720904) (lf 127007486189767) (lf 127007486189767)) (lf 7718199347) (lf 918823944650850332)) (node (node (lf 84628054144109948558278664) (lf 918844280784126024) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 131405532717255) (lf 6936777493816350752788) (lf 131405532717255) (lf 131405532717255)) (lf 8657838145) (lf 1008926174237950042)) (node (node (lf 2214830097) (lf 129757338238984) (lf 2214830097) (lf 2214830097)) (node (lf 53332555816989) (lf 846774590507466790) (lf 53332555816989) (lf 53332555816989)) (lf 3506491) (lf 981870486713761816)) (node (node (lf 32439015923739) (lf 13288333382) (lf 32439015923739) (lf 32439015923739)) (node (lf 1990891) (lf 8117513256112264724548) (lf 1990891) (lf 1990891)) (lf 3178861) (lf 837755298235498524)))) (node (node (node (node (lf 1335429) (lf 927827290783072284) (lf 1335429) (lf 1335429)) (node (lf 4362575901) (lf 129757338239064) (lf 4362575901) (lf 4362575901)) (node (lf 7986798663) (lf 14764802140) (lf 7986798663) (lf 7986798663)) (lf 3539325)) (node (node (lf 5301985295) (lf 900822184887844922) (lf 5301985295) (lf 5301985295)) (node (lf 1646790) (lf 846753699786440716) (lf 1646790) (lf 1646790)) (lf 8255332411) (lf 10939662382)) (node (node (lf 51131384569877) (lf 8265069198701746569292) (lf 51131384569877) (lf 51131384569877)) (node (lf 51133264076883) (lf 120956211920916) (lf 51133264076883) (lf 51133264076883)) (lf 3375377) (lf 927827290380009488)) (node (node (lf 10846928735012479320070) (lf 9932890132) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 123709890977997) (lf 882798992432857130) (lf 123709890977997) (lf 123709890977997)) (lf 3162443) (lf 5637668888))) (node (node (node (lf 4630618117) (lf 102258876825646) (lf 4630618117) (lf 4630618117)) (node (lf 11806492703664705601568) (lf 1062930883167813640) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 1941613) (lf 10939269136)) (node (node (lf 14161436819) (lf 1135009369000935482) (lf 14161436819) (lf 14161436819)) (node (lf 8634058123378647646346) (lf 909804096448970764) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 14020102025499227553852) (lf 112161125400640)) (node (node (lf 103914386137229) (lf 1135024762163740756) (lf 103914386137229) (lf 103914386137229)) (node (lf 122060220711062) (lf 891810587452260388) (lf 122060220711062) (lf 122060220711062)) (lf 3359007) (lf 102258876825616)) (node (node (lf 129754989936780) (lf 122607492284454) (lf 129754989936780) (lf 129754989936780)) (node (lf 778327) (lf 945853784188928050) (lf 778327) (lf 778327)) (lf 3424597) (lf 1135019264605519896))) (node (node (node (lf 13745036271621) (lf 927851479636181038) (lf 13745036271621) (lf 13745036271621)) (node (lf 97926681115943859833552900) (lf 882808885621522440) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 7584210991) (lf 112161125400600)) (node (node (lf 1677910035) (lf 963883575726948416) (lf 1677910035) (lf 1677910035)) (node (lf 112713566560397) (lf 891794094777729044) (lf 112713566560397) (lf 112713566560397)) (lf 1007735) (lf 112161125466188)) (node (node (lf 1319063) (lf 12818087944) (lf 1319063) (lf 1319063)) (node (lf 104576584825608357357961242) (lf 111056580591652) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3195179) (lf 1008918473160097808)) (node (node (lf 4093943829) (lf 1062972119552196658) (lf 4093943829) (lf 4093943829)) (node (lf 876647) (lf 990895278289256508) (lf 876647) (lf 876647)) (lf 3490145) (lf 900805692213280796))) (node (node (node (lf 1155085) (lf 981902372551442478) (lf 1155085) (lf 1155085)) (node (lf 8486430125394151096454) (lf 1062970465587003400) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1990835) (lf 89620667334684)) (node (node (lf 1946378259) (lf 927851481917931592) (lf 1946378259) (lf 1946378259)) (node (lf 999912930287337614) (lf 8117369114535909539860) (lf 999912930287337614) (lf 999912930287337614)) (lf 3219847) (lf 138549404860528)) (node (node (lf 4362346521) (lf 860285394758287372) (lf 4362346521) (lf 4362346521)) (node (lf 68725718605901) (lf 1062947375842476070) (lf 68725718605901) (lf 68725718605901)) (lf 3440961) (lf 102258474074136)) (node (node (lf 94905178124558541550665754) (lf 14093639762) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990819) (lf 1062957271447437380) (lf 1990819) (lf 1990819)) (lf 3342701) (lf 918820090991345692)))) (node (node (node (node (lf 1204363) (lf 85769423847452) (lf 1204363) (lf 1204363)) (node (lf 12685107357) (lf 882782497342062600) (lf 12685107357) (lf 12685107357)) (node (lf 62129454243913) (lf 1062970465587101788) (lf 62129454243913) (lf 62129454243913)) (lf 10939293712)) (node (node (lf 1224996691971784712) (lf 981886979388473402) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 58829979639883) (lf 6936777489418304241676) (lf 58829979639883) (lf 58829979639883)) (lf 16980599019) (lf 109964249595958)) (node (node (lf 85837127663781805736280084) (lf 112157702914124) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 46734814781461) (lf 8707809040083765051412) (lf 46734814781461) (lf 46734814781461)) (lf 3522833) (lf 1134992876326060048)) (node (node (lf 32438747488267) (lf 122608163455012) (lf 32438747488267) (lf 32438747488267)) (node (lf 139103053766813) (lf 8117414167024857743410) (lf 139103053766813) (lf 139103053766813)) (lf 3293515) (lf 7516717080))) (node (node (node (lf 10000375941) (lf 1008908577555300398) (lf 10000375941) (lf 10000375941)) (node (lf 581699) (lf 294920) (lf 581699) (lf 581699)) (lf 62129722662989) (lf 119857706909712)) (node (node (lf 46731190542357) (lf 109956800512064) (lf 46731190542357) (lf 46731190542357)) (node (lf 59928551710789) (lf 9395961868) (lf 59928551710789) (lf 59928551710789)) (lf 14020102025498287898684) (lf 5637668899)) (node (node (lf 6936696433977169445004) (lf 123152819290196) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 53332287348809) (lf 882808885621522468) (lf 53332287348809) (lf 53332287348809)) (lf 3522847) (lf 112155286831120)) (node (node (lf 11142328850567594819598) (lf 122609103093798) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1827031) (lf 107764756545596) (lf 1827031) (lf 1827031)) (lf 3359067) (lf 123151745450008))) (node (node (node (lf 9740205143286557491204) (lf 1135017065582231598) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1026930679425286276) (lf 891820483057057800) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 131407344877774) (lf 117658683621400)) (node (node (lf 3691175955) (lf 7516880960) (lf 3691175955) (lf 3691175955)) (node (lf 130305886822541) (lf 801722100888158228) (lf 130305886822541) (lf 130305886822541)) (lf 2056431) (lf 981897979403911246)) (node (node (lf 1269911) (lf 122607492284424) (lf 1269911) (lf 1269911)) (node (lf 8191345281055680184474) (lf 852004) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3359023) (lf 85764994203672)) (node (node (lf 169328817504276) (lf 122608163684412) (lf 169328817504276) (lf 169328817504276)) (node (lf 1892581) (lf 111063828348996) (lf 1892581) (lf 1892581)) (lf 3195235) (lf 1008892084880785436))) (node (node (node (lf 9887797105876965343236) (lf 1135026961187029038) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 57729259987013) (lf 7453151215494289850380) (lf 57729259987013) (lf 57729259987013)) (lf 2072819) (lf 89620667564060)) (node (node (lf 3959644171) (lf 1008916274136907848) (lf 3959644171) (lf 3959644171)) (node (lf 50033618231379) (lf 846758099712180244) (lf 50033618231379) (lf 50033618231379)) (lf 3318163) (lf 4295163920)) (node (node (lf 6510092321) (lf 12818939916) (lf 6510092321) (lf 6510092321)) (node (lf 68725987057749) (lf 1062952873400696870) (lf 68725987057749) (lf 68725987057749)) (lf 3547567) (lf 119852807602200)) (node (node (lf 7010609527555859234970) (lf 1826904) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7047258181) (lf 13288407110) (lf 7047258181) (lf 7047258181)) (lf 3457393) (lf 1008892084880932892))))) (node (node (node (node (node (lf 90117) (lf 9298059818845317169180) (lf 90117) (lf 90117)) (node (lf 1548349) (lf 852063) (lf 1548349) (lf 1548349)) (node (lf 1941733) (lf 129755928952906) (lf 1941733) (lf 1941733)) (lf 3252619)) (node (node (lf 918820095354028164) (lf 109956800512054) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 57730333745221) (lf 8707529812508821061644) (lf 57730333745221) (lf 57730333745221)) (lf 7986667575) (lf 109955994992675)) (node (node (lf 14698111123) (lf 8265123239698251857992) (lf 14698111123) (lf 14698111123)) (node (lf 133605361377491) (lf 8117450179329202356244) (lf 133605361377491) (lf 133605361377491)) (lf 3260681) (lf 119852807421968)) (node (node (lf 352291) (lf 1062954524816015372) (lf 352291) (lf 352291)) (node (lf 68725718556749) (lf 6936777505910978658346) (lf 68725718556749) (lf 68725718556749)) (lf 3293509) (lf 102258876825624))) (node (node (node (lf 1089541) (lf 1008892085954936860) (lf 1089541) (lf 1089541)) (node (lf 532543) (lf 801722100888010760) (lf 532543) (lf 532543)) (lf 7181262891) (lf 113260637044803)) (node (node (lf 5570453523) (lf 900822187572265018) (lf 5570453523) (lf 5570453523)) (node (lf 99740291233316286277107722) (lf 7453367388276404027404) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 16846250203) (lf 102265520652346)) (node (node (lf 103914386186389) (lf 981897974504915022) (lf 103914386186389) (lf 103914386186389)) (node (lf 12544200349672429617172) (lf 103358119854116) (lf 12544200349672429617172) (lf 12544200349672429617172)) (lf 3424537) (lf 5637521424)) (node (node (lf 1053944578863022218) (lf 1826852) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1135030266232520908) (lf 882803390479368242) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 3457359) (lf 1008916274136809496))) (node (node (node (lf 4764803079) (lf 5637668910) (lf 4764803079) (lf 4764803079)) (node (lf 1663171) (lf 882798990016725000) (lf 1663171) (lf 1663171)) (lf 15906726093) (lf 85766403489816)) (node (node (lf 85771907383428) (lf 112155823800384) (lf 85771907383428) (lf 85771907383428)) (node (lf 59929625468997) (lf 1062926485121859596) (lf 59929625468997) (lf 59929625468997)) (lf 16980484285) (lf 10939662400)) (node (node (lf 270363) (lf 1008923971792142422) (lf 270363) (lf 270363)) (node (lf 48933972287513) (lf 13153894436) (lf 48933972287513) (lf 48933972287513)) (lf 3326245) (lf 123151745286160)) (node (node (lf 32439284424723) (lf 122610311200806) (lf 32439284424723) (lf 32439284424723)) (node (lf 12987084341976450695200) (lf 111063291478076) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3277149) (lf 1135024762163740696))) (node (node (node (lf 2885902347) (lf 113255335444526) (lf 2885902347) (lf 2885902347)) (node (lf 98530627489893313900199942) (lf 1062957271447273480) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 7986896947) (lf 837759151358033948)) (node (node (lf 48929945346057) (lf 1135026961187029056) (lf 48929945346057) (lf 48929945346057)) (node (lf 12322848423038629232654) (lf 81369766346772) (lf 12322848423038629232654) (lf 12322848423038629232654)) (lf 8658067521) (lf 123156241842260)) (node (node (lf 8191210140627507527822) (lf 1826824) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 53332555817045) (lf 129749620555812) (lf 53332555817045) (lf 53332555817045)) (lf 3424567) (lf 927827290380009496)) (node (node (lf 11437512784544503578646) (lf 122608700555332) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1990887) (lf 120959433146436) (lf 1990887) (lf 1990887)) (lf 3211625) (lf 837755296893321244)))) (node (node (node (node (lf 1106053) (lf 8043699236229295472668) (lf 1106053) (lf 1106053)) (node (lf 4094124061) (lf 15839518828) (lf 4094124061) (lf 4094124061)) (node (lf 7986815079) (lf 14764703832) (lf 7986815079) (lf 7986815079)) (lf 3391869)) (node (node (lf 5301739535) (lf 123151745450038) (lf 5301739535) (lf 5301739535)) (node (lf 12101460469257547055112) (lf 76971719819276) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 8389615707) (lf 123151745138723)) (node (node (lf 51129237069837) (lf 9298167929425630068808) (lf 51129237069837) (lf 51129237069837)) (node (lf 1089988771729391762) (lf 909808494495481876) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 3195149) (lf 85764994203664)) (node (node (lf 1315106069256880132) (lf 1004406080929234964) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 105180088500219139439820828) (lf 8707709972986590625834) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (lf 3227975) (lf 109955995140120))) (node (node (node (lf 4630585349) (lf 117653515976750) (lf 4630585349) (lf 4630585349)) (node (lf 1564859) (lf 945837291111350280) (lf 1564859) (lf 1564859)) (lf 16846250187) (lf 10939121680)) (node (node (lf 14161191059) (lf 981886979388637242) (lf 14161191059) (lf 14161191059)) (node (lf 8634058124478226456770) (lf 882782499758440460) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 68727732019293) (lf 1008908582051905594)) (node (node (lf 103914654638229) (lf 981902372551442516) (lf 103914654638229) (lf 103914654638229)) (node (lf 103367511432038939215052822) (lf 846770192460890148) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3473693) (lf 138546786975760)) (node (node (lf 1548429) (lf 129755190755364) (lf 1548429) (lf 1548429)) (node (lf 1135030266232406172) (lf 11946098738) (lf 1135030266232406172) (lf 1135030266232406172)) (lf 3227987) (lf 981896874993221656))) (node (node (node (lf 13355901063) (lf 7516717102) (lf 13355901063) (lf 13355901063)) (node (lf 97926090784102505085681668) (lf 97862440861704) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 1957999) (lf 4496818200)) (node (node (lf 85771907383428) (lf 112157702848576) (lf 85771907383428) (lf 85771907383428)) (node (lf 12249124504285601103884) (lf 801722100888141844) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 1056887) (lf 981894683016511560)) (node (node (lf 188431) (lf 122604941836296) (lf 188431) (lf 188431)) (node (lf 51133398278219) (lf 1062957271447273508) (lf 51133398278219) (lf 51133398278219)) (lf 3309863) (lf 109958679560208)) (node (node (lf 4094058533) (lf 1004410480989077554) (lf 4094058533) (lf 4094058533)) (node (lf 15101313184) (lf 12617318460) (lf 15101313184) (lf 15101313184)) (lf 3408225) (lf 138546787516440))) (node (node (node (lf 13624254603) (lf 123151745450030) (lf 13624254603) (lf 13624254603)) (node (lf 127008023060679) (lf 851976) (lf 127008023060679) (lf 127008023060679)) (lf 13651140118578511626290) (lf 918820090991370268)) (node (node (lf 10330573015638421454868) (lf 8265060189303468556360) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 131405532717199) (lf 7231925398996240449556) (lf 131405532717199) (lf 131405532717199)) (lf 3162371) (lf 119857707090010)) (node (node (lf 4362346525) (lf 860268902083624972) (lf 4362346525) (lf 4362346525)) (node (lf 51133398294605) (lf 882803388063301670) (lf 51133398294605) (lf 51133398294605)) (lf 3350935) (lf 1008892084880637976)) (node (node (lf 67623924949035) (lf 13556768842) (lf 67623924949035) (lf 67623924949035)) (node (lf 1925315) (lf 8707809066472044118084) (lf 1925315) (lf 1925315)) (lf 3195245) (lf 8264979100320919928860)))) (node (node (node (node (lf 1597573) (lf 927827292662120476) (lf 1597573) (lf 1597573)) (node (lf 8389140541) (lf 666609712007053320) (lf 8389140541) (lf 8389140541)) (node (lf 7986798631) (lf 129757136912476) (lf 7986798631) (lf 7986798631)) (lf 3359103)) (node (node (lf 113259295359110) (lf 918836583665762362) (lf 113259295359110) (lf 113259295359110)) (node (lf 1646788) (lf 882782497342275596) (lf 1646788) (lf 1646788)) (lf 8255266875) (lf 138546786975779)) (node (node (lf 51131384569869) (lf 963882476215369804) (lf 51131384569869) (lf 51131384569869)) (node (lf 48933972369477) (lf 9932963860) (lf 48933972369477) (lf 48933972369477)) (lf 3440913) (lf 85767544340496)) (node (node (lf 10847144907794593103878) (lf 14966489108) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 139103322218715) (lf 7231970451485188653106) (lf 139103322218715) (lf 139103322218715)) (lf 3195211) (lf 117653516058648))) (node (node (node (lf 2483200005) (lf 918836583665713198) (lf 2483200005) (lf 2483200005)) (node (lf 11806492703664705601568) (lf 103358119837704) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 68727060930667) (lf 112161125400592)) (node (node (lf 1220629) (lf 8265123232001670463546) (lf 1220629) (lf 1220629)) (node (lf 8634058124478159274122) (lf 8117477196528920117260) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 14020102025499227422780) (lf 112155286855744)) (node (node (lf 121506572181645) (lf 1008926169741606996) (lf 121506572181645) (lf 121506572181645)) (node (lf 53332287348821) (lf 11945787428) (lf 53332287348821) (lf 53332287348821)) (lf 3408159) (lf 900822184887795728)) (node (node (lf 25841409253391) (lf 122608163455014) (lf 25841409253391) (lf 25841409253391)) (node (lf 778319) (lf 990889780731117618) (lf 778319) (lf 778319)) (lf 3359063) (lf 113255335444504))) (node (node (node (lf 40133852274697) (lf 109956800512046) (lf 40133852274697) (lf 40133852274697)) (node (lf 125907840344261) (lf 12616957960) (lf 125907840344261) (lf 125907840344261)) (lf 7449731119) (lf 112155286855704)) (node (node (lf 1677910023) (lf 117653516222528) (lf 1677910023) (lf 1677910023)) (node (lf 130306960629963) (lf 9932406804) (lf 130306960629963) (lf 130306960629963)) (lf 1007727) (lf 981896879892283468)) (node (node (lf 1319055) (lf 14965571592) (lf 1319055) (lf 1319055)) (node (lf 104576584825608357357895706) (lf 111057654333476) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3244331) (lf 113255335444496)) (node (node (lf 1387141673934684180) (lf 1004410481660166204) (lf 1387141673934684180) (lf 1387141673934684180)) (node (lf 843843) (lf 103361073053756) (lf 843843) (lf 843843)) (lf 3514795) (lf 927827290380156956))) (node (node (node (lf 15944059559947) (lf 1135024762163740718) (lf 15944059559947) (lf 15944059559947)) (node (lf 8486466154191170060422) (lf 666609713080860684) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16846315731) (lf 85767544659996)) (node (node (lf 3959660571) (lf 9298086864632337252424) (lf 3959660571) (lf 3959660571)) (node (lf 1071978770998050958) (lf 801722104512135188) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 3227907) (lf 85763786211344)) (node (node (lf 6509830169) (lf 1004406080392364044) (lf 6509830169) (lf 6509830169)) (node (lf 51133398229021) (lf 882808885621522470) (lf 51133398229021) (lf 51133398229021)) (lf 3473729) (lf 4295344152)) (node (node (lf 94905178124558541550600218) (lf 14966997074) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8929278100447367282850) (lf 990899677141106756) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3285391) (lf 927827290380304412)))) (node (node (node (node (lf 1335435) (lf 1134992876326518812) (lf 1335435) (lf 1335435)) (node (lf 16980091067) (lf 9395339272) (lf 16980091067) (lf 16980091067)) (lf 1621353597059760200) (lf 89620667195420)) (node (node (lf 1224996691971768328) (lf 1008908577555349562) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 50033081278475) (lf 97865930522636) (lf 50033081278475) (lf 50033081278475)) (lf 16980599003) (lf 112161125400630)) (node (node (lf 85837127663781805736280076) (lf 1135019264605585484) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 51133264076869) (lf 990873288056700948) (lf 51133264076869) (lf 51133264076869)) (lf 3277077) (lf 102258474074128)) (node (node (lf 58827831894059) (lf 122608700391460) (lf 58827831894059) (lf 58827831894059)) (node (lf 139103322218701) (lf 846774593460338738) (lf 139103322218701) (lf 139103322218701)) (lf 3342667) (lf 138546787123224))) (node (node (node (lf 13221601413) (lf 102262098051118) (lf 13221601413) (lf 13221601413)) (node (lf 614467) (lf 5905874952) (lf 614467) (lf 614467)) (lf 68727060930637) (lf 123156241842192)) (node (node (lf 1677893637) (lf 1008916274136809536) (lf 1677893637) (lf 1677893637)) (node (lf 42336231399437) (lf 120955675049996) (lf 42336231399437) (lf 42336231399437)) (lf 16980599021) (lf 10939433024)) (node (node (lf 8117288054694580748428) (lf 1135030259721961556) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 53332287348761) (lf 12616957988) (lf 53332287348761) (lf 53332287348761)) (lf 3178789) (lf 113254932676624)) (node (node (lf 1466419) (lf 1564710) (lf 1466419) (lf 1466419)) (node (lf 1827023) (lf 7748515319844572790844) (lf 1827023) (lf 1827023)) (lf 3391835) (lf 7516880920))) (node (node (node (lf 9740205143287027277828) (lf 112155823800366) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 1026932878448541828) (lf 13153894408) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 1657395039200723052) (lf 117660831105048)) (node (node (lf 5838921751) (lf 138546787287104) (lf 5838921751) (lf 5838921751)) (node (lf 1062970472097464460) (lf 846758097832951828) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 2056415) (lf 113260637323342)) (node (node (lf 1269903) (lf 122608163454984) (lf 1269903) (lf 1269903)) (node (lf 9224371956933029675162) (lf 15838576676) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3506479) (lf 837755296490422296)) (node (node (lf 30239992635415) (lf 1062952873400983612) (lf 30239992635415) (lf 30239992635415)) (node (lf 1925349) (lf 909834882774548548) (lf 1925349) (lf 1925349)) (lf 3228003) (lf 85769423536156))) (node (node (node (lf 9887797112474035109892) (lf 123152819290158) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 40136939708425) (lf 81373255860236) (lf 40136939708425) (lf 40136939708425)) (lf 2072805) (lf 1134996726765027356)) (node (node (lf 6107389979) (lf 109958679658568) (lf 6107389979) (lf 6107389979)) (node (lf 63227757748243) (lf 846758100785922068) (lf 63227757748243) (lf 63227757748243)) (lf 3326211) (lf 112155286503440)) (node (node (lf 15100813469) (lf 9396019212) (lf 15100813469) (lf 15100813469)) (node (lf 53332555767837) (lf 13153894438) (lf 53332555767837) (lf 53332555767837)) (lf 3178821) (lf 123151745138712)) (node (node (lf 9224227824150620029098) (lf 14765514844) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7047258149) (lf 108858631192646) (lf 7047258149) (lf 7047258149)) (lf 3482023) (lf 1134992876326354972))))) (node (node (node (node (node (lf 286725) (lf 7600977378459460927516) (lf 286725) (lf 286725)) (node (lf 4362575931) (lf 1826920) (lf 4362575931) (lf 4362575931)) (node (lf 15906676933) (lf 1062960569982320714) (lf 15906676933) (lf 15906676933)) (lf 3449251)) (node (node (lf 1140973579) (lf 1135017065582231606) (lf 1140973579) (lf 1140973579)) (node (lf 48933166948361) (lf 846753699786424332) (lf 48933166948361) (lf 48933166948361)) (lf 2056315) (lf 109955995164718)) (node (node (lf 14698111115) (lf 981894677446475848) (lf 14698111115) (lf 14698111115)) (node (lf 120410953375891) (lf 882786897804951572) (lf 120410953375891) (lf 120410953375891)) (lf 3293449) (lf 123151744958480)) (node (node (lf 417827) (lf 1062972117002059788) (lf 417827) (lf 417827)) (node (lf 51132995575837) (lf 801734198066298922) (lf 51132995575837) (lf 51132995575837)) (lf 3342661) (lf 918836583665713176))) (node (node (node (lf 872488965) (lf 9298167905236374257692) (lf 872488965) (lf 872488965)) (node (lf 516155) (lf 846758097832804360) (lf 516155) (lf 516155)) (lf 15906726091) (lf 2349006864)) (node (node (lf 10134659219) (lf 9298059835337991585850) (lf 10134659219) (lf 10134659219)) (node (lf 99740291233317385788735498) (lf 107761535320076) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 16846250171) (lf 900827140340645946)) (node (node (lf 121506572230805) (lf 1008919572671791182) (lf 121506572230805) (lf 121506572230805)) (node (lf 48934106587207) (lf 311332) (lf 48934106587207) (lf 48934106587207)) (lf 3490073) (lf 119852807602192)) (node (node (lf 1548459) (lf 115455096930340) (lf 1548459) (lf 1548459)) (node (lf 1135030266232520860) (lf 111062620389426) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3490127) (lf 109958679560216))) (node (node (node (lf 2617434119) (lf 117653516058670) (lf 2617434119) (lf 2617434119)) (node (lf 1728707) (lf 846774590507466760) (lf 1728707) (lf 1728707)) (lf 16980484325) (lf 10939121688)) (node (node (lf 85771907383428) (lf 963882476215304256) (lf 85771907383428) (lf 85771907383428)) (node (lf 51132458639373) (lf 990868890815528972) (lf 51132458639373) (lf 51132458639373)) (lf 16980353213) (lf 138549404860480)) (node (node (lf 270351) (lf 9298167937122211463254) (lf 270351) (lf 270351)) (node (lf 53332287234073) (lf 945863679390810148) (lf 53332287234073) (lf 53332287234073)) (lf 3162407) (lf 138546787123216)) (node (node (lf 133053390676130) (lf 129757338239014) (lf 133053390676130) (lf 133053390676130)) (node (lf 12987084341976450662432) (lf 115461338054716) (lf 12987084341976450662432) (lf 12987084341976450662432)) (lf 3342685) (lf 1008926169741606936))) (node (node (node (lf 5033385995) (lf 1135020364117164078) (lf 5033385995) (lf 5033385995)) (node (lf 98531217821732469624815622) (lf 13288128520) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 8255332435) (lf 89620667170844)) (node (node (lf 48929945329673) (lf 1135030259721961536) (lf 48929945329673) (lf 48929945329673)) (node (lf 12322920488879339945998) (lf 1062930883167961108) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 8657969249) (lf 10939662420)) (node (node (lf 1318945) (lf 12818645000) (lf 1318945) (lf 1318945)) (node (lf 53332555817037) (lf 129749620686884) (lf 53332555817037) (lf 53332555817037)) (lf 3359035) (lf 85767544340504)) (node (node (lf 11437512784544503480342) (lf 1004423676336767044) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1892547) (lf 13154189380) (lf 1892547) (lf 1892547)) (lf 3309929) (lf 7527109337371195686940)))) (node (node (node (node (lf 1138821) (lf 8265060165114212745244) (lf 1138821) (lf 1138821)) (node (lf 8389107771) (lf 990907379560972370) (lf 8389107771) (lf 8389107771)) (node (lf 7047274567) (lf 852056) (lf 7047274567) (lf 7047274567)) (lf 3416479)) (node (node (lf 3154239499) (lf 7516880950) (lf 3154239499) (lf 3154239499)) (node (lf 13490503876) (lf 76972793561100) (lf 13490503876) (lf 13490503876)) (lf 8389615675) (lf 123156241842222)) (node (node (lf 33537050976269) (lf 1135017065582559304) (lf 33537050976269) (lf 33537050976269)) (node (lf 1089990970752647314) (lf 8707773011286746021908) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 3293453) (lf 85766202163216)) (node (node (lf 30239724199943) (lf 9932627988) (lf 30239724199943) (lf 30239724199943)) (node (lf 105181121531399715726917660) (lf 7305793452179133595690) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (lf 3293511) (lf 112155286831128))) (node (node (node (lf 1409392645) (lf 123151745204270) (lf 1409392645) (lf 1409392645)) (node (lf 1441187619047702560) (lf 81369766199304) (lf 1441187619047702560) (lf 1441187619047702560)) (lf 16846250155) (lf 10939187216)) (node (node (lf 12013723795) (lf 1008908577555513402) (lf 12013723795) (lf 12013723795)) (node (lf 8043708269824413548682) (lf 8707745985290935238668) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 68726792364093) (lf 102265521045562)) (node (node (lf 121506840682645) (lf 1008923970718318676) (lf 121506840682645) (lf 121506840682645)) (node (lf 122060220809414) (lf 11408850980) (lf 122060220809414) (lf 122060220809414)) (lf 3490077) (lf 109955995058192)) (node (node (lf 1941693) (lf 129757338239012) (lf 1941693) (lf 1941693)) (node (lf 794719) (lf 120958225186866) (lf 794719) (lf 794719)) (lf 3277139) (lf 1008918473160097816))) (node (node (node (lf 13745036271623) (lf 138546787123246) (lf 13745036271623) (lf 13745036271623)) (node (lf 97926681079912863791333380) (lf 97863514603528) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7584211047) (lf 109964249595928)) (node (node (lf 10470203524) (lf 1135019264605519936) (lf 10470203524) (lf 10470203524)) (node (lf 121509793849541) (lf 846758097832935444) (lf 121509793849541) (lf 121509793849541)) (lf 1056879) (lf 1135017065582231587)) (node (node (lf 86441664369572614215221262) (lf 105013292728328) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 67626206978123) (lf 108857557303332) (lf 67626206978123) (lf 67626206978123)) (lf 3326247) (lf 1135017065582231568)) (node (node (lf 4094058517) (lf 11946156082) (lf 4094058517) (lf 4094058517)) (node (lf 843877) (lf 129754989428796) (lf 843877) (lf 843877)) (lf 3440993) (lf 837755296490569756))) (node (node (node (lf 11476885643) (lf 7516880942) (lf 11476885643) (lf 11476885643)) (node (lf 127008023109831) (lf 115454627168264) (lf 127008023109831) (lf 127008023109831)) (lf 2056435) (lf 927831143905607708)) (node (node (lf 10330573015638421454856) (lf 918844282663174216) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 131405532684431) (lf 97866467393556) (lf 131405532684431) (lf 131405532684431)) (lf 3187075) (lf 1135026963804553306)) (node (node (lf 6509830173) (lf 122604942032908) (lf 6509830173) (lf 6509830173)) (node (lf 68725718605909) (lf 11945787430) (lf 68725718605909) (lf 68725718605909)) (lf 3375425) (lf 85769423388696)) (node (node (lf 67623924883483) (lf 14966931530) (lf 67623924883483) (lf 67623924883483)) (node (lf 1925283) (lf 990899676335767620) (lf 1925283) (lf 1925283)) (lf 3244397) (lf 9297996768450533867548)))) (node (node (node (node (lf 1204359) (lf 981870486714220572) (lf 1204359) (lf 1204359)) (node (lf 68723839311901) (lf 76968229961736) (lf 68723839311901) (lf 68723839311901)) (node (lf 6912794663) (lf 1062964968028831826) (lf 6912794663) (lf 6912794663)) (lf 3383707)) (node (node (lf 1224988445433233416) (lf 927843783054721082) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1663051) (lf 9395552268) (lf 1663051) (lf 1663051)) (lf 8255135803) (lf 138546787147822)) (node (node (lf 85835946946058649289785356) (lf 981896874993287244) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 48933972369429) (lf 945837291514511380) (lf 48933972369429) (lf 48933972369429)) (lf 3457297) (lf 981870486713761808)) (node (node (lf 10847144912192639614982) (lf 14965588004) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 123709890977949) (lf 103366038880306) (lf 123709890977949) (lf 123709890977949)) (lf 3244363) (lf 119852807749656))) (node (node (node (lf 4630683653) (lf 102260219002926) (lf 4630683653) (lf 4630683653)) (node (lf 1441222253865320480) (lf 107756703219720) (lf 1441222253865320480) (lf 1441222253865320480)) (lf 62129722712141) (lf 113260637044752)) (node (node (lf 1946329107) (lf 9298167921729048674362) (lf 1946329107) (lf 1946329107)) (node (lf 1679437) (lf 8707773006888699510796) (lf 1679437) (lf 1679437)) (lf 114852675792889672121417788) (lf 112163272884288)) (node (node (lf 121508719730837) (lf 119854284357716) (lf 121508719730837) (lf 121508719730837)) (node (lf 48934106603593) (lf 97862440861732) (lf 48934106603593) (lf 48934106603593)) (lf 3473695) (lf 102260219002896)) (node (node (lf 61026049810471) (lf 122608700391462) (lf 61026049810471) (lf 61026049810471)) (node (lf 1843423) (lf 97863514914866) (lf 1843423) (lf 1843423)) (lf 3178841) (lf 117653516222488))) (node (node (node (lf 9739988966106397196292) (lf 981894675969933358) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 112713432342661) (lf 103359999082504) (lf 112713432342661) (lf 112713432342661)) (lf 16040943823) (lf 112163272884248)) (node (node (lf 3691192343) (lf 119852807913536) (lf 3691192343) (lf 3691192343)) (node (lf 130306960629957) (lf 81369766330388) (lf 130306960629957) (lf 130306960629957)) (lf 974959) (lf 1008918477656555596)) (node (node (lf 1564833) (lf 14965587976) (lf 1564833) (lf 1564833)) (node (lf 121510733439179) (lf 720932) (lf 121510733439179) (lf 121510733439179)) (lf 3309867) (lf 123151745450000)) (node (node (lf 169328817618980) (lf 12819333180) (lf 169328817618980) (lf 169328817618980)) (node (lf 843811) (lf 108864805060676) (lf 843811) (lf 843811)) (lf 3539297) (lf 85767544487964))) (node (node (node (lf 15944059559941) (lf 1008926169741606958) (lf 15944059559941) (lf 15944059559941)) (node (lf 8486466157489704943750) (lf 666609713215078412) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16846315699) (lf 981874339434151964)) (node (node (lf 6107144219) (lf 963880277192114248) (lf 6107144219) (lf 6107144219)) (node (lf 1071978770998018190) (lf 7231970434992514236436) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 3285391) (lf 3087204368)) (node (node (lf 4362346513) (lf 1004410478438940684) (lf 4362346513) (lf 4362346513)) (node (lf 68725718605853) (lf 12616957990) (lf 68725718605853) (lf 68725718605853)) (lf 3506497) (lf 112155286683672)) (node (node (lf 103916399648939) (lf 1564760) (lf 103916399648939) (lf 103916399648939)) (node (lf 1876069) (lf 8707854102468317904964) (lf 1876069) (lf 1876069)) (lf 3375473) (lf 85767544635420)))) (node (node (node (node (lf 1335443) (lf 8265123215508996046876) (lf 1335443) (lf 1335443)) (node (lf 139100906021021) (lf 990868890009567240) (lf 139100906021021) (lf 139100906021021)) (lf 8255283307) (lf 10939293742)) (node (node (lf 1204243) (lf 1135009369000771642) (lf 1204243) (lf 1204243)) (node (lf 99740291233317385855918146) (lf 801717705391882252) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (lf 16980598971) (lf 117658683621430)) (node (node (lf 85837127663780156267462668) (lf 8265123241897275113548) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 51133264076821) (lf 81370840498196) (lf 51133264076821) (lf 51133264076821)) (lf 3293461) (lf 4295344144)) (node (node (lf 10994736874783047434250) (lf 122609103093796) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 123709890863261) (lf 8707709977384637136946) (lf 123709890863261) (lf 123709890863261)) (lf 3391821) (lf 918844280247222296))) (node (node (node (lf 13221666949) (lf 1135009369000722478) (lf 13221666949) (lf 13221666949)) (node (lf 680003) (lf 6979616776) (lf 680003) (lf 680003)) (lf 13429734148749317144652) (lf 10939662352)) (node (node (lf 5704458261) (lf 109958679560256) (lf 5704458261) (lf 5704458261)) (node (lf 59929625469003) (lf 9396092940) (lf 59929625469003) (lf 59929625469003)) (lf 16980599005) (lf 5637693504)) (node (node (lf 8117414157133615939724) (lf 138546787516500) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 48934106505241) (lf 103359999082532) (lf 48934106505241) (lf 48934106505241)) (lf 3195173) (lf 5637668880)) (node (node (lf 3959873587) (lf 1826854) (lf 3959873587) (lf 3959873587)) (node (lf 1843297) (lf 882808886963765308) (lf 1843297) (lf 1843297)) (lf 3490139) (lf 138546787287064))) (node (node (node (lf 1138699) (lf 981896874993221678) (lf 1138699) (lf 1138699)) (node (lf 1630279) (lf 945863679390810120) (lf 1630279) (lf 1630279)) (lf 1657395039200723048) (lf 123156241842200)) (node (node (lf 14429642899) (lf 981902372551442496) (lf 14429642899) (lf 14429642899)) (node (lf 8707854107422429315212) (lf 882786895388786708) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 137454927200446) (lf 1135020366734786638)) (node (node (lf 1564827) (lf 122608700391432) (lf 1564827) (lf 1564827)) (node (lf 9224371956933029609626) (lf 115454627168292) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3522863) (lf 85766202163224)) (node (node (lf 65424633258023) (lf 13154902084) (lf 65424633258023) (lf 65424633258023)) (node (lf 1990885) (lf 8117477227315245695044) (lf 1990885) (lf 1990885)) (lf 3309923) (lf 1134992876326207516))) (node (node (node (lf 10537246859) (lf 1135030259721961518) (lf 10537246859) (lf 10537246859)) (node (lf 57730333745223) (lf 7748299120674179547148) (lf 57730333745223) (lf 57730333745223)) (lf 16913416420) (lf 10939187246)) (node (node (lf 12550643867) (lf 1135017065582329928) (lf 12550643867) (lf 12550643867)) (node (lf 102158438020456222141603906) (lf 7453367392674450538516) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 3350935) (lf 113254932348944)) (node (node (lf 1335331) (lf 14966423564) (lf 1335331) (lf 1335331)) (node (lf 68725987057741) (lf 107758045659174) (lf 68725987057741) (lf 68725987057741)) (lf 3195205) (lf 7516569624)) (node (node (lf 9224227824150620029082) (lf 14764728412) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7315693637) (lf 13556711498) (lf 7315693637) (lf 7315693637)) (lf 3506545) (lf 7527172387765978988572))))) (node (node (node (node (node (lf 155655) (lf 918820091528314908) (lf 155655) (lf 155655)) (node (lf 35738222026781) (lf 15839256684) (lf 35738222026781) (lf 35738222026781)) (node (lf 1876165) (lf 8707854105766852788298) (lf 1876165) (lf 1876165)) (lf 3187075)) (node (node (lf 1140973575) (lf 112155823800374) (lf 1140973575) (lf 1140973575)) (node (lf 57729259970569) (lf 882782497342259212) (lf 57729259970569) (lf 57729259970569)) (lf 8389615731) (lf 112161125400622)) (node (node (lf 14698373275) (lf 9298140907827865796680) (lf 14698373275) (lf 14698373275)) (node (lf 1089990970954113218) (lf 8707745989688981749780) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 3326217) (lf 7516389392)) (node (node (lf 1400995) (lf 860285395295158292) (lf 1400995) (lf 1400995)) (node (lf 68725718556701) (lf 103365502009386) (lf 68725718556701) (lf 68725718556701)) (lf 3162439) (lf 102260219002904))) (node (node (node (lf 1409359877) (lf 4295409710) (lf 1409359877) (lf 1409359877)) (node (lf 516151) (lf 882786895388639240) (lf 516151) (lf 516151)) (lf 16040943819) (lf 4496490512)) (node (node (lf 10403094675) (lf 918836584202731578) (lf 10403094675) (lf 10403094675)) (node (lf 120410416455883) (lf 882782498684698636) (lf 120410416455883) (lf 120410416455883)) (lf 16846119099) (lf 918836589504331834)) (node (node (lf 121508719730843) (lf 113257214541902) (lf 121508719730843) (lf 121508719730843)) (node (lf 65426915254343) (lf 5905891364) (lf 65426915254343) (lf 65426915254343)) (lf 3375389) (lf 123151745138704)) (node (node (lf 1400973) (lf 122609640030244) (lf 1400973) (lf 1400973)) (node (lf 9298167940976811278492) (lf 909824987169898546) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 3539279) (lf 1135017065582231576))) (node (node (node (lf 4765048839) (lf 119852807749678) (lf 4765048839) (lf 4765048839)) (node (lf 1613893) (lf 882803388063301640) (lf 1613893) (lf 1613893)) (lf 16980484301) (lf 4295254040)) (node (node (lf 10470203538) (lf 981896874993221696) (lf 10470203538) (lf 10470203538)) (node (lf 59928551661581) (lf 8707854071681992327180) (lf 59928551661581) (lf 59928551661581)) (lf 1139548160517701820) (lf 109964249694280)) (node (node (lf 221207) (lf 9298167939321234718810) (lf 221207) (lf 221207)) (node (lf 103971162662587912732344344) (lf 107758045659172) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3211559) (lf 981894675969933328)) (node (node (lf 133052920774802) (lf 14966669354) (lf 133052920774802) (lf 133052920774802)) (node (lf 15101313244) (lf 12617187388) (lf 15101313244) (lf 15101313244)) (lf 3318163) (lf 123152819290136))) (node (node (node (lf 5033517067) (lf 117653516222510) (lf 5033517067) (lf 5033517067)) (node (lf 118211393167559) (lf 108857557303304) (lf 118211393167559) (lf 118211393167559)) (lf 8255332403) (lf 918820090991108124)) (node (node (lf 10330320810210796666888) (lf 138546787516480) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 12322920488879339913230) (lf 6936741465019331723284) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 8657969217) (lf 138549404860500)) (node (node (lf 2214830105) (lf 129755190755336) (lf 2214830105) (lf 2214830105)) (node (lf 68725987057755) (lf 846770192460890150) (lf 68725987057755) (lf 68725987057755)) (lf 3440955) (lf 963856087935844376)) (node (node (lf 1531963) (lf 1062972120760156228) (lf 1531963) (lf 1531963)) (node (lf 1892515) (lf 129755526299716) (lf 1892515) (lf 1892515)) (lf 3342697) (lf 7600896313666168111132)))) (node (node (node (node (lf 1204357) (lf 918820093407363100) (lf 1204357) (lf 1204357)) (node (lf 68723570860061) (lf 1062972121699680338) (lf 68723570860061) (lf 68723570860061)) (node (lf 7047274535) (lf 15838576728) (lf 7047274535) (lf 7047274535)) (lf 3506557)) (node (node (lf 3154239495) (lf 138546787287094) (lf 3154239495) (lf 3154239495)) (node (lf 13490503876) (lf 801717702841647116) (lf 13490503876) (lf 13490503876)) (lf 8255332443) (lf 123151745310766)) (node (node (lf 51129237020685) (lf 927853679062138956) (lf 51129237020685) (lf 51129237020685)) (node (lf 8929206034056095482002) (lf 9932832788) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 3326221) (lf 918820090991050768)) (node (node (lf 56628540203047) (lf 12819005460) (lf 56628540203047) (lf 56628540203047)) (node (lf 105181121517887267174711324) (lf 7748515309948968140842) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (lf 3408201) (lf 113254932676632))) (node (node (node (lf 2483134469) (lf 138546787041326) (lf 2483134469) (lf 2483134469)) (node (lf 1441222253865320508) (lf 81370839941128) (lf 1441222253865320508) (lf 1441222253865320508)) (lf 15772246187) (lf 102265520603152)) (node (node (lf 12013756563) (lf 102262098264122) (lf 12013756563) (lf 12013756563)) (node (lf 8634004080183119200394) (lf 111060070252556) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 14020102025499227553884) (lf 112155286831139)) (node (node (lf 121508719763613) (lf 117655261069396) (lf 121508719763613) (lf 121508719763613)) (node (lf 122060220809366) (lf 846774590507466788) (lf 122060220809366) (lf 122060220809366)) (lf 3522845) (lf 5637586960)) (node (node (lf 1941645) (lf 122606955348006) (lf 1941645) (lf 1941645)) (node (lf 778331) (lf 11946229810) (lf 778331) (lf 778331)) (lf 3391829) (lf 112157702848536))) (node (node (node (lf 40133315338247) (lf 918844280247222318) (lf 40133315338247) (lf 40133315338247)) (node (lf 97926681115941660810297348) (lf 1062947375842476040) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 7584211023) (lf 112155286593560)) (node (node (lf 1237015) (lf 113255335444544) (lf 1237015) (lf 1237015)) (node (lf 130305886871749) (lf 882786895388770324) (lf 130305886871749) (lf 130305886871749)) (lf 1056863) (lf 1135017065582231619)) (node (node (lf 1319067) (lf 122605478772744) (lf 1319067) (lf 1319067)) (node (lf 51133398212635) (lf 108858631045156) (lf 51133398212635) (lf 51133398212635)) (lf 3162411) (lf 112155823800336)) (node (node (lf 3422855189) (lf 122607492595762) (lf 3422855189) (lf 3422855189)) (node (lf 876645) (lf 945859281747066940) (lf 876645) (lf 876645)) (lf 3473761) (lf 85766202310684))) (node (node (node (lf 13624500363) (lf 138546787287086) (lf 13624500363) (lf 13624500363)) (node (lf 8486466157489772093634) (lf 6980042760) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 1990867) (lf 85767544397852)) (node (node (lf 1269787) (lf 9298077857433082495048) (lf 1269787) (lf 1269787)) (node (lf 1071978770998051014) (lf 801722103438393364) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 3195139) (lf 123156241973344)) (node (node (lf 2214797329) (lf 122604942049292) (lf 2214797329) (lf 2214797329)) (node (lf 51133398294557) (lf 97862440861734) (lf 51133398294557) (lf 51133398294557)) (lf 3408193) (lf 1134992876326060056)) (node (node (lf 94905178124558541550665770) (lf 1062960575552520266) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1990851) (lf 107759119564868) (lf 1990851) (lf 1990851)) (lf 3309933) (lf 900805692213428252)))) (node (node (node (node (lf 1335431) (lf 1008892084881096732) (lf 1335431) (lf 1335431)) (node (lf 8389107741) (lf 801717702841434120) (lf 8389107741) (lf 8389107741)) (node (lf 16040911047) (lf 1062970465587003480) (lf 16040911047) (lf 16040911047)) (lf 3506559)) (node (node (lf 1224996691971784716) (lf 102260219052090) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 50033081294923) (lf 990868890009780236) (lf 50033081294923) (lf 50033081294923)) (lf 16980599027) (lf 10939269174)) (node (node (lf 85837127537679366701088780) (lf 1008918473160163404) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 51132995625029) (lf 8117513229723985657876) (lf 51132995625029) (lf 51132995625029)) (lf 3490065) (lf 1008892084880637968)) (node (node (lf 1400875) (lf 122607492284452) (lf 1400875) (lf 1400875)) (node (lf 121510733389981) (lf 846774592386596914) (lf 121510733389981) (lf 121510733389981)) (lf 3260747) (lf 123151745286168))) (node (node (node (lf 4630814725) (lf 981886979388424238) (lf 4630814725) (lf 4630814725)) (node (lf 565315) (lf 108856349065224) (lf 565315) (lf 565315)) (lf 68727060930661) (lf 10939432976)) (node (node (lf 1946361877) (lf 918844280247222336) (lf 1946361877) (lf 1946361877)) (node (lf 51132458688581) (lf 115458116829196) (lf 51132458688581) (lf 51132458688581)) (lf 14020088513050138345532) (lf 113260637044800)) (node (node (lf 121508719730829) (lf 1135026961187029076) (lf 121508719730829) (lf 121508719730829)) (node (lf 48934106603545) (lf 97863514603556) (lf 48934106603545) (lf 48934106603545)) (lf 3490079) (lf 981886979388424208)) (node (node (lf 11142328850567594852366) (lf 122608834625574) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1827035) (lf 1062947375842918450) (lf 1827035) (lf 1827035)) (lf 3211609) (lf 119852807913496))) (node (node (node (lf 9740205138888510980100) (lf 1008916274136809518) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1026932878649893058) (lf 103361072824328) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 16040911055) (lf 13086916632)) (node (node (lf 5838675991) (lf 123151745450048) (lf 5838675991) (lf 5838675991)) (node (lf 121509793800333) (lf 81370840072212) (lf 121509793800333) (lf 121509793800333)) (lf 115457138689183988937637950) (lf 112161125695564)) (node (node (lf 1826977) (lf 105015306240008) (lf 1826977) (lf 1826977)) (node (lf 9224371956933029675210) (lf 14764703780) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3326251) (lf 7516880912)) (node (node (lf 169328817618964) (lf 12617244732) (lf 169328817618964) (lf 169328817618964)) (node (lf 106994141370981130044981282) (lf 891820484265033796) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3162467) (lf 981870486713909276))) (node (node (node (lf 42333143965709) (lf 119854284357678) (lf 42333143965709) (lf 42333143965709)) (node (lf 1646665) (lf 7231790286609372577804) (lf 1646665) (lf 1646665)) (lf 16309182643) (lf 1008895937198424092)) (node (node (lf 3959644179) (lf 981894675970031688) (lf 3959644179) (lf 3959644179)) (node (lf 1728595) (lf 103364025614356) (lf 1728595) (lf 1728595)) (lf 3293443) (lf 102258473893904)) (node (node (lf 6509830161) (lf 909832137485139980) (lf 6509830161) (lf 6509830161)) (node (lf 53332555767885) (lf 103359999082534) (lf 53332555767885) (lf 53332555767885)) (lf 3522881) (lf 5637521432)) (node (node (lf 138001394393267) (lf 778328) (lf 138001394393267) (lf 138001394393267)) (node (lf 7315726437) (lf 1062957271447568452) (lf 7315726437) (lf 7315726437)) (lf 3408241) (lf 981870486714056732)))) (node (node (node (node (lf 1597587) (lf 981870488190664732) (lf 1597587) (lf 1597587)) (node (lf 16980091037) (lf 1062926485121237000) (lf 16980091037) (lf 16980091037)) (lf 7315742795) (lf 10939293760)) (node (node (lf 3422724115) (lf 900822185693216826) (lf 3422724115) (lf 3422724115)) (node (lf 99739700883462732043010058) (lf 801717706465624076) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 16846315739) (lf 123156241842230)) (node (node (lf 85837127663781805736230924) (lf 9298140910026889052236) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 48933972254741) (lf 1062930883168370708) (lf 48933972254741) (lf 48933972254741)) (lf 3326229) (lf 109955994992656)) (node (node (lf 10994736881380117200906) (lf 1564708) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 139103322218653) (lf 107764085456946) (lf 139103322218653) (lf 139103322218653)) (lf 3359055) (lf 109956800512024))) (node (node (node (lf 1105927) (lf 109955995140142) (lf 1105927) (lf 1105927)) (node (lf 1614019) (lf 129749620129800) (lf 1614019) (lf 1614019)) (lf 13429788191944845590604) (lf 138549404860432)) (node (node (lf 5704491029) (lf 1135017065582231616) (lf 5704491029) (lf 5704491029)) (node (lf 51132458688525) (lf 129751768203276) (lf 51132458688525) (lf 51132458688525)) (lf 16980598973) (lf 119857706909760)) (node (node (lf 8117414155484147122316) (lf 8265123247394833252438) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 53332287332425) (lf 103361072824356) (lf 53332287332425) (lf 53332287332425)) (lf 3227941) (lf 117653516058640)) (node (node (lf 3691405331) (lf 122609640030246) (lf 3691405331) (lf 3691405331)) (node (lf 12986944728738600517664) (lf 882808888037507132) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3178845) (lf 1008923970718318616))) (node (node (node (lf 2885787659) (lf 112157702848558) (lf 2885787659) (lf 2885787659)) (node (lf 47834058006599) (lf 107758045659144) (lf 47834058006599) (lf 47834058006599)) (lf 1990771) (lf 89620667023388)) (node (node (lf 14429642887) (lf 1008923970718318656) (lf 14429642887) (lf 14429642887)) (node (lf 1062970472097415308) (lf 909808493555662868) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 8658067569) (lf 117660831105108)) (node (node (lf 1826971) (lf 1564680) (lf 1826971) (lf 1826971)) (node (lf 9224371956382669815962) (lf 120952453791780) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3424565) (lf 900805692213133336)) (node (node (lf 65424633159703) (lf 13154115652) (lf 65424633159703) (lf 65424633159703)) (node (lf 1876163) (lf 8707773037675025088580) (lf 1876163) (lf 1876163)) (lf 3342691) (lf 918820090991263772))) (node (node (node (lf 10537246853) (lf 138546787516462) (lf 10537246853) (lf 10537246853)) (node (lf 48933166964745) (lf 666609716570521612) (lf 48933166964745) (lf 48933166964745)) (lf 7986896983) (lf 102265520603182)) (node (node (lf 14698127515) (lf 8265105225299742343240) (lf 14698127515) (lf 14698127515)) (node (lf 102157552558725185994768402) (lf 7748515297854340235284) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 3178761) (lf 5637341200)) (node (node (lf 303139) (lf 1004418175020449804) (lf 303139) (lf 303139)) (node (lf 53332555702301) (lf 1062957271447273510) (lf 53332555702301) (lf 53332555702301)) (lf 3227973) (lf 138546786975768)) (node (node (lf 9224227824150619963546) (lf 14967079004) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7315693605) (lf 120959835799626) (lf 7315693605) (lf 7315693605)) (lf 3539313) (lf 900805693018800156))))))
set_option maxRecDepth 524288 in
private def p17485 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x150a287c56b0a1d141e2b5850689ef171c27b450d8b8e14322efc5fb0bf1168e2fd85a28b6318142d8455f8c0a157a2eec60d0c1516ee30685ba8b5f18342d7459d8c1a16722ecc6150bb113ee30a84fa8b7318542dc45b38c2a16ca2cfc6150b3d159630a85648ac318542b045c38be6170a2e0c6030b81165630185948b6f18242db44eb8c0e13aa2d4c6070b51135e30b84d68bb3184c26b446b8c0211aa1ebc5d907ad14e62ef83d68a6f17741eb414d8a6e053229ac535029914c629c814c89f714c40a6400989f6002227bc4f7001113ce279800889df13bc00444eb89d6002264ac03d09d907c611281f083e708940f94351875e0d42195c3b106550b8e1d982e285cf0ecc173429f84760a7a151c23b05450a7611d829c87830eb41e043bf875a0efa58bc31f162d32261db8c88990305e46404c838456320a066c3b701990b5e11f82d698eb08ac63a4c7b848a31ea649c17718d131262748c48943f108c50f406b848601aa187c477061d31461218c50988f08946234c458472311260dc24318350d5e1db835684af08fc12b42b384860aca156c24305590aae12182aa85e30eec17842ef87760bba17ac3bb05e90c1e1228306840308ac10041fb845607ea0fcc22b03f1071e0c481c6861309141844273848209ca198c3b906610cbe1dc832e838b06240e241c9831207220d1c187034509d6120827484e30904138426f848209ba157c243055d0ac612182b0861b0914186432d87720cb21afc3b706bd0d6e1db835a86b30edc1ac435d876e0d721e3c3b5078d0f261da83c898f3091463c414183120502648c03d1861323e09a80c6991b03ac645c5cd0a47181429145338a6605322b1c6050ac5322608280cc849f08dc1274c81875a13a41e04c5389d20d041bd80b91902314c643c16b040e03cc08c4c8582da175408c852f8af214ba63ec17918f9320e24e81fa878b0eb41e24c81875a05b41bd83c098ff0ee4135833098fb0eb427483c1189608ca16bc03b05ad07f611581fc8aaf15ac2ab425b859a096a63dc0ab06192d165a2831706222d1a5a2cb5d06362d1263cc3b707720c1a63bc3150632297a185c24501560c2a63ac49d03f930f6122830a97f71034021841b00b217962f285058b8e14122accc3d0ab113f604481b888c7104c23181dd07ae065427e85de83ff08ac0ff4bd7845612740ff4ac781fa04f2559c3f90835092e11b824a955b060c02f819e95532aa45f7828117ad2aa6143827b17f52a8e5518aad15520ae45634aad95462acc15b8aac956b0a1c1fc824e95670af4551cab515660b0c5514c7389be12ca638c22b08da11c41004bf5857e0aec5fa4c6f8062176a636c22b08da11c40fd4a1f8306019c0cf45db87fa09422c1c5c70b0514762e3851c8a3f16142b5851e8aa70b0c1628a1e8a9302fc08c451582ee13941d68451045202240f385c90b9e18542fd85310ab2184c28a85f918d606e404b809908b611740cb840f0082017c012842107ee067c2aa85530b8e180c27b85db0a9200241eb819501b212040a684d701de12140ff4c6b88a208a404481b68bef137c245843b06e212d422d860b0c1a17da118c4e3046131a61d684e50785319e24c84dc98cb09041dd83b904e9318e1f9847908910c3e058830e83c7089c0f145018a0215f2624c22318913186015824c98bf0ccc19d87bc80d701ac1564923860a248a62ec56d18b718542ac4c538b9614a630685289807117461e859e8933126424b83f297cf109c22c4abf957e2f9c6298bd8957f300c15d82b9157d300e60182c7155d31660a4809698af126c1cc84c698ab03d41a94c5385820ae45524c5180d60ac2627cc4f17ce0b1455f4c4f85860b245524c139576304c1638be2989b0eb40bc8c490786312e2ba85d18ba61742624c1790469311e24a80fb03e1050623b80b1038d04fe09f814f0281175e1eb85d7087d311620a804704c9310e29e85018c121402620c0390262032a61cc0050af5175e2f486070bad17b630185ec89f3160c27c8c378a82062a2c8c5910c0e15ea16bc2d704b5146e2f9851a985f01ec2c886070a11033624d835a818f033400780c687970ed41e54b2d84862cb260fc41f057a10fa596c42f00de0aba001c0a7014a058a000c001185e30dc0148c39047e008c12d8029080a2d6a000c089185e307c0148b2d000600045924c1f80522d622a6c189183d0bce1dd82f289fb13f42a6458d8b8e163261fc4d708ba184c61ec6150be9161e303859089db08fc12d400198560002002c4ed0b0d00060028001081e064a61dc5870c0e178261cc2d916b530c611f8c308a9f181c2a74c358b12164a2d6c4211869000e00280030842067227ac4f50b59178e20d84f189e2178a2c4c4f10b112cb60d38b2c84b308fc12c4c37805600a45a14c358bd210fa619c5910c0e17a22a3c6090a8d30c6203825a985f00a40128a88985b02a4065459989f21662615c5470c1215422a2c6070a8930a605580ca984f173c612c5fb0a29308e06e80df0041308604480988467088c1194c1f815211c40e34c1d82a2056409e4a6784f20a1c1418a66831705fc0c54c1b8076306a60bc03901952c5e189831b162d29ce60b8c1d004a00a45394c1d982e28840178a12982f009c016803314292b065608ac3058a305a560c2c705862b0260dc2d104b5) (ReplayFast.packedGroup 6 0xedc1dd8db9884a0aaa669c4e10971046e1c4807702d2137c10a8cd3023536de40d8367102907fe253810703fd36d610a820f0f05337e271848b19bd36ce02381929b2b018415f8d94986f143461b4db1869624526d7c3fb031536b621282ae9b5710bc158435f81fe0d7a6d4c40f0082064a150c061083e0a826d3c40f1a6136462068d9089df151c27742a185820a8263dc2c70499261e0178029143125c6237835518f525ae4c3899f1b2e06ac4b881cf12d5260e15c898293ab05ac08d4987930e27526d2c4c11b47100c23e4da18572107c21f4987933e365c4c34d9f81ca01624c3c1d10396261a6b0c4031ac1174e16185d29b3b15140c946138876184a6cdc04100b1366600780190105365e1158d689b2b0d2c151443d887a364e6be85f09b230a0420d4d8f80f633fc60f4d8d8aaa14346b34d8b88de30f26c4c0370056254250fc46f07e5015e015824f0a02015a2abc4230aae287a559c57d09e22aca6c3c8910ab213f2183c355060d361602180589b07002c00a80c89b03130c23e4d7f89f209326bec543031535ee217806f034535e6621818a9aef0ecc048814c9aeb16242774261881a09826b9c06708460a8a6b8c06100f535be20382d685b30b642764d6d884a11226b5c03b09d935a623881c49acf017c03d4d6588422ab26b1c133182d358623784c108f9357e140840d04cb010c1324d5d815603226adc46f18f52246228845a844b089424685d88ac30834109889081b7082406d8483037a078c11885610ad935662738cc382ea330a67bc47509b933960488cf698270d9c24584e102da339410b8c129aaf0a0c559424b808200ac02c85010495355608384a706b5329665282349aa703cc24681f09aa30e6c223821b098d353e2708367078535360bd83c89a97169c2bb8c489a9313a46a24d4782ee343a6a2c177078930862b18566980f0dd41b7893a980b122c6104bdd954617e45ee82c7180d2fb66028ac305762fc2560cac117d9350e245836d18e535060b88d3f842608c2154c0ff05520d72686c0531a1931f61bc834118f9348606d8d209a7b04ac0014d3b807a0322681c21d1a05328e0bc8ca29a7303f463a4d3782ea31ac2738c5b0ada08d269ac0f506de1522682c5d91a0931660b485170a5a3162699cc27012d14d629a80969a6301040ca4d2f80a603b2696c0b702ce0462695c16d19c912d624584b48b47168c2e74d29810208645634d27837a311a692c1bd03e1304e60984b2984313846104d2382960262690c48303c5342e22785110a2e167c2fe8d0a9a3f00540614d1d8a62169a62acc550131185e020840f0c2d346e0ad835c8b330b9c172840d0b320a8a663c19f008213dc2aa40b5816a331a68cc41b1a2f13c42be41a1894a06840ff4d158a4615c411a4d1381fe0e5409e411b8466046c688c52d0ae9343e04580969a1b03540764d0b85ce09f422e4d0988de0c2a29acc250a69341e2dd85a09a0b17d422d4d0381fa2f5a680c43f19ff143c2f84cfd834606c267dc2970b3e0b9267cc29719ef114c1724cf588a606da679c41b0a7b13c429e4cf18aea17441e245998b3214da677c03100f533b624d8393098d33ae04484510c2533a610a823099cf022404b4ce5870213841e14ccb842a332a671c40704b133862718cdf846612d466ec5dd0add336e02980988a1701ec20d84f10a1533660bc8ca098df31bc22d4cd789e217aa66ac29505c932fe2738cbe8a27148c2894cd38292330a668cc270789333e62d851086a7125414b8352999b02441734ccb82d60e046504cc9894e0d7a663c0f1023132762278c9c998b0224661c233194a025a660c451197f32a42ff845a996b10ec26f838901ea122c14b84b5196a0d4a299c5290a6514be29786108a57046c2958096984330841e14c5998b2046a65ec40504ad0e7e0bd839f079132ee0bd839d079132e607f835c996f113c1724cb58ad6183a659c5fd08b932c61538caf820e129c1ae4cad81720462655c16d078532a60b58ca789ce08ca652c5170ae9328e2748232994313a464fc23318960f0a64ec08b05c9326e61280989933177c22e4c9789360d722ffc5770bfd31be63083c48a4b14942ba4c63878631862e885fc98ab167c2884c4f88a606e2295cc250a5531362458350984312d4609c5dd0b952fee6498bf5984e02622abc5570a712ad606b80ea8c2f13dc29b4615829a135a309c09708b614642ff460d84ce0cc2305c08b0131182605884770391181e2ee84b88a2b08ac28a46058806318a231c18108c5180e1408bfa8c03088c62645fb989e304a2fcc2c117e917ce1638c6e8bb700ac55a425b8486096a27ec22909f908c611182308ba708dc2ed45c7846e31822dec3af18a908d61118234836f08a40db419f8306067a0cec18303390a9611d82a48af305d461043c3875a0f0a130c23904c1099611c826483cb089c0f24195830206520c9c181032506460c08190837308a40dc42a184760a820f0c22703c107be11281ee845f088c117422d844608b2126c2370499094611b825084c708e413142fd847a0bf2180c23d06010bfe11e82fe86a70ebc1a942e587660b92298c5790a6115de2bc85768abb15e42ae45198af214620a6c5d3029914b62e9852c8b4b174c2d2456b8ba616f228bc5d30a2d14962e98524801315ac00445438ad6)) (q (ReplayFast.packedGroup 6 0xefe0b980d5077d372e24580f50a5f12cc297811883df12340f74dc98ac6078a165c2490595371e06b80e8997302e408e4c8d873232e21dfcc8d077d36de05b80bd1031321664283c299a717746694d878b1a361a61ec0dd06190d5e1ae8357020630f264fc37f193d36ce292865a955313941e24a5f9552297a497c33b125d36c601b825080b700a402d4daf84ce1162303c6070add04060838101061936766ce853a9b430d146a24d93843a131a6bfc0371afd361e20a8db29b0305441984ae395c6073c5b74b1d963a073c5da45bb8b7615ba518ca31039e293a517c0b701cd050e6c08a2e823b04740a1811e9b03073c5264a6f828e0462533c1070401297e5378a6714bd171e15c85c6985730ac0c9458d8a9616346224d7985820b926bbc02714690cae12f832a80ab00a402a460387f2180a2abc23b0aad30161b38c049ad711446c34d0d82de3432660c4e7198133160ba8cc4935f05dc4d74d538062374a6a8c0311b8d34ce1fe8da09a2708a46bb4c0786d2301a67cc09119f10d4e07d835299cf05d46734ca182ee3282632c3851bc5261e01b8986841f083c6a94c41893a3542154c39705512fe60b58ce88be705ec6894237846e17ca2edc2370bb52f561fc8dea95df0a1418f824e94cb0d541584135826a032a52cc0030195168e1e185a305cd03fe07f835a8607127c18149c982b2054409d430381fe0c0c1cb835a8567109c15949c38092058a4e0c08b05c526fe3de890b12760d0c3e447bd8f7a23f41a087a68f7b0cfc1a287bc937326e457781cb15a926e60e881cd166909ee4df89b904f60a045f249b99372296a4dfc9bf137229624dfcbd504f70a1c13d8bf8937329ac13c8a6480ab35e402a465b82e203aa32cc6590cb60fca4dbc16b02ea05c437949b5936a02fc05b8790936b1d7405e87f4936706f40eb442f885e01bc1d083990561115622a83f293630e4415383c9029e054c1ae84d905e526be0448d331925180627486009333022c22782e6932b113c6e0496f880e35aa4aac8f5067623e227fcdb7102d1026204899703a22722204c1cf039a26621eac133018d0f4e63c89f285a303943cf41f5805236ba0e4cde90bcd00fe2078955081e00fc4d881c9039e26520e4c409081e10344db8c65002a00fc4d8805d132625bc4ca81cb188100fe6c98471007e07444ca403f881e10346e489bf1b2602844e080e5004e0f4c1ea8409136e31946c082d1136600fc00a84ff12de13ac0e4805f03ea26ba168c40f1b9226fc05089c101ca009c4e183d307aa10246328d81136600fc00a84ff0a0e13ac0e4858503ea176c4d789b500ce0b444dc4d938a9a264a4e0c40f1381270e2078c79138626fc18989b49387103c63c89bf062a0c4402e89c31ade25ba6c0c3b9077609bc6328277007e0162620cc411365345e01480411af2016261bc039019127962018d8089f313e412749d3862e0adc6d849cb80760962168c3b707760b4403549c781d61494119405d80ba268a3dbc3811265180e1418d571a2e09321d3c0250c05017602e83a7141514fe00c80c2874f271c3db89d3140a0e9c16482c713fe373c4f043a7884200bc1fd83b5076e272c2a0853f0a1a17b46b3843f021212a41d389e493a70ad44e3802f140a0fec4e98c371acd274e3db89c7140a274c15a8a0513cb00bc1fd89ff1b2610841da83b7087e0dd41c083871265274e15a802f07f60b344f084f91bdd271e3db8dd1138d272e0178df09337100c2618cf480bb1edc6dd82b5005e28141fd899b0b0a37bc02e499b805e37a4502405d876e1edc1dd8425056601746dd82cf1bba00bc50283fb13ca30dc15a802f00f6044c0d689d28f6f1edc4cd8a0b140a0fdc4e589ed00c2107c1608dcb1be6268a6e5c3b5076e150429f850d1b9537ce5028a0b139637c61fb818a9bd70a1c2e34dcb8bda01ec21f81091b95373608483a4939700bc4d149c5808227124cec135076a0edc6e6499b8f6e264c6ea8a05139637ac4ce83f9133537ae018899a933b1edc4c989cb1bd6161428783b5076e13046f883a5056a042403d8061133937c61da83b71be137ae1da83b71bd60ad46f8c4c1074537ae4e58dd5140a37bc4cd49cb9bce375450283b5076e0fec01784c107460e9415a81351bd616146f789cb0396274a6f7c24d1bdb0a1c4b14deb805e37a61fd8d7c932b103c4ca4de788e23692640c17909d208d46258c809373103c4dc4d1d9a3a0b926f2c5a505c933466688098936b103c4da49c3881e270a6f1c3b5076e0dbc1bd891c8f6f27b44ff8c7913e61edc6f0c31113f11ede1a583b5076e24cc1dc892b13f20cec3db4ddf805e062a6eec2d31b750b6601d840505b1376e27985950541376608480c69baf32341e04c2f985e0a8a6eac2d5192b101464a4dd3857609426e8c3b7077601bc21782b29b9f0b341564dcd898a0e926e5c4a907491ede1da83b70f8a0ccc3db42ad876e0eec15682ab001a0f6c2764765876a0edc3b24dc987720edc1874dc7858a09426e2c0a901911d963db87b906d21d9267ac47108f916de0488cf48a3f147c060457d868e16dc2be4dc389ce113c0ba8c99046937062728c9318c3318422e4c99993215ca6dfc17909d2122c1b382131a7e36f666e84b280b735e402d430987720edc1844c7988de31e2184c0ab06110c3e122830e9b77) (ReplayFast.packedGroup 6 0x2e961cd83c68a7f01f429f4b9f85a635b2559c16d06d20f0a2f2c28715662f5217dcd8d1ac908f610681bd1a4e3084690405b808608f400284eb05f6357a003c2c7000e2e7a016c5e50835001e15a800719222bb2003c2b5000e003c6184007805a292402d827716662eac0728007175d1476203847c80b70ad468d402d975600b416082c9062a2ea45d68df3174900b615a82c105920fa41ee84ed001a2eac0168315175a2e945328ba8805b2ebc52480e5056a0f7412b82771666001e1fb802d03ea150402d851d0a0a01dc02c8007018139662378df386aa0c32619c08b02d6088c1d98e131b8615d46f985730bbe15d42d2851709ce05d4715844f01160fdc1728097083e01cc21f8c330545395e0b4807719d539561038ca89ca70f6c1f4847c9b3b10fc72185f09aff1fb43fd87e299ab020409e407b80c2044c15f807a8c2715d42d2844f0116335404585750ae6145c2ef80971c5601c421882da828b137c309409b843a07f4250847c812b02540a2809a8b97089c06a85308b5f0f0419185af0b95275627180f506ea275268ac08b1ab131560458c551331318626881f080af0a1c02b43e387b20f8c23e4c15868a0f1235ac45109ca31846a246558d6a1ac401046518caa19440104beb82e2345258fc187036113be1638b5a832713bc0c94b1996322c7c5f8831918292c6658c831f062a2faa615c17102ea1c121e8c421087d0c961928d5e879f10041428d7e879b0f441e783cd185606721e8c18b1b3a14ec1e8854f033914f61fd81f50a7a36426cecd9d03152a8e5518566989735146258e129ca3014c074410587260f1a081c1050205393e6f184b08aff15fc1c54e4d8442128c6aa82a70755392e08384a703f9378e30885770465112620184489a37101c12b42f5880e096400883f284db0f8c1f3826d05e9040e081802085eb115417a8161066133266f183ca85e30bbc17884d91a35128e0838cc8893f127c25183f29c9300f412c40c580220074062453f801a14fa723c5c307153916018829f0b220932494c3b3075e0ec41d6893f04ce24a2721c5431a710a7e1d983af053d39061d883ad01ca0c541a38e3d0b5216d214ec3b3075e107c14e426187660ec4130429f80c20a7a71fc10f071538f61d783b101420bfa63fc23f04a631fa131c04304c5067e234830081ef153c031819f01ee13aa151c41f054538ee2a181f49b5711e423d845480df01bc6d54cf799ee071271cc16702d21bea71bc46d09b938d624e8200895f122c1b684ae989f02446274cf189d233c2719c5290ade08b2678c17919e134360ba8d151a19111622084449c57113c22d4ca582ea3292697c3610c01329665280988a4b05bc69744998a4a384a24bc49b092e11ec61e826b093135162728d448ac315847154e3182ea36b2717c20d0426225a716c175046538ae45f8205114938a665280969c4f084c2718dbd1a81051e2b8856d0ac615940a381e29c3b16dc67285a50ab5239e1208e2689c3139427088e69c170dec1b187f695df009c5774ddf88023872666c16f1c15114e2298ccc9a730ffc6ef4c8d89363232154c4a30551087610e8d389a3b0ecc68e4e27882e0fca645c17319150aae21382aa9c4b23641a08798925f24bc49c4e2391ae1fd41b488d49c4303b470fc525045915fe2e0857e955f0adc5574c6386e60dfc499492f925e1eec3e0c3330f8124be1a0892e94af1394631845a8bff17fc7094a5594ae29526d6cca70bff17fc7074c89991236b270ec3fd07f22d9270dc3fb07fe10045fb4e178f160d0445c48ff91fe0cdc3d14be7840e385a23bc2e917cd02c623b80b09a0300cc51340798842017c68080789933139c64c8ca89c330da448a4e1781e62752137c80706821d8206fc41701be09ba70ac17902e21e8a709c4e7046938462008d7e9c1f139c22d4cf199e23122637c4e518dd36be0bc84e9078a312c6514bdf8bfe329a146c241047e0a32303c2130c0e37a25eec4171b5d2a8e2af89b2828f051c0f845f995462f742fc82c9058a2f7a1a9c5bb06a537966f285748c0f0e243034745842e1d12706c047032932b61c38cac98ff31fc1f947fb841608343fd411f816e047a705c17102ce1c32704c0fd043207f2222c44507e5327e2748c9e816302c41864e079b020f2a38cc21304221c62702c17b0795380e420843b1099380620f85d68107004400d80829bff0aec5834dfd88e2071a58ecb1d16c1295e52b82830512294252bcbbf050a295a52acbd3177a0a1c52a4c0d8852068a534ca6917c20a1c606426f882e09ba22cc3d908b1302e3ae82170f351fb6102821104261fb2604cbfd17c230244e98c0a823f08446f48d11023d11661ed84589bf7084410987dc9bf306f46904df7817e1daa6fac18703121afc53386a29be703d40a648b3891622ca3f0c0b7017a1f826f8c2111a6929be2708a6e9bdf16942ba4deb8152358a6f4c16b042208ca118c3e307d21162075c0b902e208541c382310ae215d4291852d01d5378e0a8832e9baf046408a82bf19c914be1c3852e8a9303cc105854894df05cc1a080bd06f2375a22bc267065903ae53780ea88ab115c22a4c8b991603a258ccb1906262c1a06fc32f065a037c1384ddd848a09041964dd382da1c3264fc1790422327a6e8c2c9154d30f61988c3d0659373e1a98d0719f1))) (q (q (ReplayFast.packedGroup 6 0x1c40d884470daa01dc31d45378312061c0b28c830a6e1a9c07986688a6f06240c381651906191427481490a8e330c66c8077059214da322c6a301e619922f6c4e9198601dc29b45478a8e03cc31445478312061c0b28c830c5d13ce591818916d20594254817d030e0ad422381b116f201c421083ff022a186421f809f006617b4279453782f2000433c849388a236b20f9c001011208a40c48a911532076c29a41c38a6e070c3608677000218ec3778c6b18ba39520e1c5370002061c0e186310cca1b0c044816909ca31ac2ad8c5b0a2e17d404b86451121070e000818702f2070c314867901121144635855b18b6145c2fa80970c8a383a0e1c001040e03cc651856d18b615940f984d3092612440db8089011e023430c81c28a6f06240c381651906000433186ab0d4605b431780890d5a1144635855b0cea174428b8ca31926044c04b41c3830e2cac0c48b8316ce05f45c48a41081e0fec014853707ae13dc2a381c31a61156622884e518d6156422d467d88a219d233dc3751a5919d62b985df0aea145c00081871c1e1914673452f8a5e1aea32fc485091612346fa464d89c638b45fc862888c707c423181f28c8b10c403881b088c7066c23146158c2a1922171c29505c518561a086ba844f089c0c48187172a2e1c5ba81e903bb07ac0ed81dd0c2918ae1bb86368c3b0de431b45f9811632922d9c3770d75154666c837b0dc91336318862f040e18a225cccd906f21b9221ac4b90dd210d433b44b9897219d41b1867089730da41bd86e0886b0dbc37143ed82ea384a0a2c1870362080c1f6801b055e051431e86db0d8619e4045817500ee025c6618511099a138c2cf86f105ca10d414b86ea828b061c0d8820307da006c1578353086a051431a863f0c5218c4227843b197d05160a2866d0cf6199421d84b782ea19320a2c07702d212dc227808b1a2a051436244b78dba046c35b435384060d4c10d8551096e01dc0b484b90dba1b644ea86b68aa318d431f8639196a18a21a9c5510c6a18e431486310c5e0dcc5858353194d154625b807702d212e436c86b70d520dcc2738be68973113c0458d15012e1afc67d8510896f19b433a8665089e022c14b81751bca329a21ac3e100220e4c27685f8833b082471641918312061c10d8c82800300040b2c3f107c211f2043c37505490006340869102ca000432f816b010e086c262867f07921a3472a85750a5a2b54344409586fe3362043c0010d2218ac32f8189030e320c33f80f30d0205ac25c84e71c5a15d429680870d0e020c03b8a851532073c08a40878d0212e42738e2d0aea14b40c48187190619fc079816b088e2c7c0388115096e1912000c691043e0004042c44701022c7a000c6810c5612e42738e2d0aea145c0c4821d0cfe087c30e817d030e1a1c2d98b1f00e2356404a8085010e000433e8439086a23d429d818b16462cac597819d0aaa154427b8547032123d60c4817d030e153c2a284eb033a2d9c5c181918386064233ec18716f22d041e68b8a8b671a1c25c821f098206bc09f8c911bbd12e63408189030e080c64182050cfd059634884b90d1a059434086450c56312c1a08688897306240c3814f1c6a19fc340869102f6191432f82071caa15c42af84b7136619f225bc0b90d110f1663081e2820f041c59a432b82e60d041e242e78972132425b425f84be167c2d982e709aa0caa44fca5f1a911b1e19d86c68a3f103c1fd841a814300d4050851f049d220e47b889f11fa23d411e888297d3138c6de822e97b70dbc1c3837b128d2eee5508bc9021e2bda5aec16d02d605a43a14b358312061c2538200961705ac0b486309037084c108881a95ff014c652428d82e2126432d4013851a004a56ac37b0a912ac60458cd094bf309c2bc46df82e2384a364cc3b1b211b1e06b865a8cb305dc5fa45679b92159a32bc31517d119362278dac87df0c4457f43eb842a27521f2c4e319490f7e273845c851b0f7c14683e50c9a0cd432b43e5866e0cf436343df9bba1b7c1f783df07d60f9432c8343051a1b22365c43b16311a9618a831f17751a6603b89ae887b03d4696430182d603d408c42a58916138c259424581fa07e2121c3b1075e0c02120c0090b360a9211fc5090b0e365200fcbed003e2f6c1608aa6803f0ae400f413580520ffc21e401f858e2ac2009c23f0482297c14683ef003e08fc121824516162d445ae8699038e2cd40de86cb0d4a0d2c5af8e5f167a004c56a86c68027007c00981349cbf397c4dc4b0b851a0fbc00f81c717560fbc34c83df048609140e581cf037a1b2c7308b0b15f22c541a58e0d1635398634c81bd0d4a0fbc00f81c71cbf0fbc00f83df002611f410e80ca9c1b131423e45c787fa171a20ac4151c19341e0bb809699d301c404b4cd3832e06c2299c0d5044e14cc69646cb8486091435284a30d9532de65b8d070b7914be05f852e999f351c66785b693df10ec52b436586ca0dfc1bb881485170b1c15d89ee849309241454a1f870233a410a8cd30add09ae120826b143e0cba27cc40109f139762018e5b88de11f270dcdb7017e1db26efcbc917720b145504ad5968e2d7418c8ad492870d044a14d8d81ba0cba6b6c46f06192d2e70d8ddf16960fdc5a44c2188f211ec1f944f9806e13e25eac79b041a1e0a44ec21711392ea656b81cd166d) (ReplayFast.packedGroup 6 0xe7404082da811f0114101822e80f3000425c8451011e041c31a862f00f218fc26f80f3000202441d9804504062c2c31882330aea15b46898c5b044a06e40ef862c80f303cc30c8109000211440228203031205f42548b0b0c62031464c84e7198208cc0c783f70aea15b429685a518b604546eb8ce508a616dc211840d00f2175c01781c11595041e00080890972114402282030312005c1f381070952051464c84e71c62356471683f700ee15d42b6851718b615e463581b9008210841e8840f0bd217c42f5854f0a8a150c2788aad032a34e420d8277050209c40de8b30828b01140d581ad020e042400e8017003600443608ba5028a1952083c08f02120884022408f89720114101808f020e06442a886c509ce38b42ba852d00aa1b9a083c045043618fa047c4b909be041c0f3810900021144022820304522c2c1a9852f0c6a18e431883b3012203d4245837519be08cc65b84370aea15b42b585a518b6176462684530b6e1044047452f89be041c02282030a5e0d841ba86bf0db21b4c3098e2c8a5f137c08381e7008a080c2aa86bf0cbe03d4297408f88c2023a2aac0010112137c2288045040605f47188d591c5a10cc03980750aea15b429685170b4a316c05a857918d606e40208aad0aaa13dc11c89990c4518de351810703221afc60986c48aa3041c0c886ec8a0f339422985b7189e09fc6b9859b0b26141c2c48d850676311225cc6370aa219e436186ef0c8a1bc402282030971191610f80448aa318dc37780450406154436146378c6e19143788679008a080c11086c3020e138c32686eb0ade122c1ba85dd09651916022863d898a0f1a31bc045043e0592315c04b138518862728caa8c3701dc62c46159546349a303c14b01d9181603f807d087117b6262846f020231d22d9c17717f512d626f843b0969163605e833701ae36cc1164557866636ba2a3c37d13dd14de10f813e8a6700f46ae44158b1a1052279c0271b3d13ae20b84dc8027004c61044458026111217ac01305e9127e009849e84db004c13641038026040a24bc013092d13860098daa88ab004c22a44cf8026319a266c0130c0910e60098c228043004c01043f380260fca1efc21517f2337417343c58ae215b42b185650789089e324866501721aea0f9c01d002203220f6c1711c4107ae0ba8234833b138c0ce4087842a021a0f4c45107bd07760b98c1483b70aec72241c382f2312a0dac179185506ce27484e08337138c303419982da32120c6c3751b95061e0b38cac823f05c408f408f8306155a042c38518c5020e10287fa80ab05ac6f84045831a021402286310c66023c31d862b19b10116022805502ca020c04286d7073e06343778cd906ee1b92041c175031a020a022c0850d8601140bb8198810b01540428164808b000422881870d6201140d88431011e1b042d98a56808b1ac4000808902ca01c40d780970a2215940d98439033601141d683af0d8233b435f419b8336063402a81650312311c35f839919da2e642d986c0808b00042288c5b09fa31ac2b2861f0112066c0c6822903d207ac27d804508c6176404784e50d8106ce00084510112025c2888c5b09fa31ac0cd818d045206244ed8b9d03d213ec0ed8696831b0634102819b831a06240c381651906000431786ad02ea114433a8e12831b1b0c0b2863100aa0e7c360818d0c2a1b020ccc08f0d8106360bb800108a202240c38d4518de173c2188c2519d206c2047c055073e059202ac0550c520634000867908a219940ba808e831b06240c381651906015433182050cc9015602a8189030e0594641862f0c7a18c472a856d0002139c266845101e618640c780c50319063e05f8636831b159400082290312061c573898915d22b6c5668afb144a07ac1fd804108c61762047c675194d01560c6808f02ca06240c38c83003a004402a8431031e1ab435086e5019606f405f8ae8831f33040004083994e19f4000405580aa061c0b281b1174a020a0c6c08f02d20004044816500aa06240c38c830c8a1b0c0c681af01060e6c263849b0d7e0ebc34b86490d760dbc299418d82d205940008187036210c422386b11cae01dc26781f30d2d023e0c4818702ca320c10582110d4502360e58ad880ab023433280550312061c0b28c8304161a8a046c0550312061c0b28c83011a0814331408d842201562a380550cc21a5c27481650002061c04a869b088e06c40388cc50c5901562a38681038606240c3816519060154331818d0d46000404681b309d206240c38165190602543538447036201c4661862e811b06240c3816519060004651809501b215d435381490112023c046852d09e506360c4818702ca320c00084510d5901560c48055037a2da206ccca318ba06e202ac1c3000206640cd85470d020eb40b284a9045206240be81b50366063c0ee8b2f044e13a4651856d00aa14dc07981ed056a111c30d85d9173a12041ff85d680ab328c2ba8189165e00040c68681075a0594114817d029a035406c867f0862111c0d78a99005e2e6c52283fb03ea015429d85ed0c4213aa33fc189165e2e741ff8187036201c42748a4519860152113c681075a1b0c272822683bb00040d981b5075a08a40f4867f03b91a060bc816d0cc919fe27484e50d85151e33b854700021b0431d86ef011235622a3c165030e)) (q (ReplayFast.packedGroup 6 0xed44a384e3061202cc02d8311047b01744bf405b81660edc1da83b9127e1f140b8805a828f036c13883b706f20d8c11e8147043e238a11ec3b9076e087c4a0414781b609c4101855681b709c40358361076a0ee40ab83b7028e24cc4958d29043e22ac46a893702f2036c444414784e2080c0358361076a0ee40ab823d05320a6c4988d291162236c24a817909d2051c447429b843e09c214cc21f127508f60358361076a0ee40ab8367125a34a4456823d111509c6035836102ae057c66a4225876a0ee41db8945128e0be449d406b86c2136c1db83bb053601ac2638db9044a31e413882988537089410f806a828f120c0de8147046509c60ab815f05b2325409d406b80d60ed41db8271123a24841b68916853327b44f989d313c109c6138837906c6247a138c91b06ce245211fc9cf039e26a2112c06b076e0894113c22706f63862113c80b06c6201a035c06b13da0adc4f0822700d627b415f82d912f901ae6dd806a845f01044de422780d6282c15e89ec80d70edc1dd806b055a089c4f382c912e9089e16182c5130908961da83b7044a205c406836b103908961da83b718ca021448b41df86fa18020cdc38709650656040813e832336d43ad82090eb9063e19f83430f59062621d819a823f138c1c48077023d01ee211823f00f505f63648d5e820f15cc2ef84df08a2332c448810708b905962428200822b0df466c410b89be10ec44840958a12359a03cccf303e9016e06b89c6808f03d433d401d96362c5c581401b89ca117200bc3f107c211f4023810b008a080c10f8191002e006c35d80950ce1006e022820306ee336411386970c920d041df4017803a005c00d80110cd21944368865518a61a9a023c05b00f201140d6804707e2062400e83e1002211f406481ab043e0b6c1538435175a2d5c0e78b10821701e41f883e10d3e11f432e8189003a004406486e3017a2bb40de81910d55036604485b280f30f1c02dc04507e20f847064047808a080c00084b908a201e402381150112016402d8e311ab233646d78ca301b20b242ba856d0ae6145c62d85df0af231ac0f4842107ee103c1448225087d01660bb808909ca0eb422885a70b3e157428c85c90bea31ac0dc8099012e35141e1889108ba010401282c908420fdc144843f0bd217bc2a785450a0a14346b28da700b2359c07985ca80b712e402381150d6e01e40bb800109ca0eb42288c9d1332042c67c805b14ae31bc1a6834f0329016e00081df05320a6c11d808902fa059464985b3135e26542e4802500860fdc20685b9087e175c2f4848f01ee016c1a841658002077c0bb8369069a0d3c0c78d4702ca30942e78aa8831f08ec0bb8001011213941d68451008a080c114818f0d6a2aa455883f70b9200940218c5b0aca176417d84630371063e12e84e5075a00042288229045e117461f85fd0bea0c9c6898c5b019e063c0dc422f87ee103413e8c1f044b178c2f541df853605dc04484e508a231ac667855b18b6174428b85f507862acc04c889108ba00941fb8d8e832b09740008451045235ac22d8d050bfa0c9c68980cf031f077c198869c82cb05dc000808909ca0eb422882291a8e14d42888d0b0652316c2ec81b903be1052085c1150972011c35b8c9d00f2000427284510216156c2fe8c6b112211741fb808f057a0b044d7414586fe1a62085c0010d6e05dc0448517012e026427285d1078635141d68229193a266403082bf04fe05141948333029a042c1c785bf0b0e0a8c6b98558828b022422881450bea316c63581b91ae630d4622414588a2224422e82a3186a357a08ac631008e18fc31a8079000212e422880450406336465181791b5a15d42b685730b4a316c2ef8ce50b6e07a415e83f70c8a18a41b4808f9ae6161c2d6404780f2011410180470c62187466c404780f212e4047817709ca00040238ceb0112114422d85fd0a2e026401285f518b616940228203180a31bc2a385070d6d011e35b80010112011c1c085b308a234ac2e48c5b037201042b2817709ca174421b83ad008a080c11485a30472197c26b863701e6118a023c00108a205dc2a3808909ca1adc08a8cb30002022422881770a8e04542ad81b918d610cc21b84e5075a011c2d385190132025c020861f0289011e000808908a205dc2a381150ab606e46358433086e13941d6822902fa32744cc823b00ce011c0b28281028a351c4d7851106ce12ac2ec8599090211fc20a41658002156c6358c9d1332022422881b9081e10dc0bb854709ca2ac42d9827d06ce35cc2f18592828b15a40228203000208a40be802505f6359c246850909ae03dc2314115886605dc2e885170b4a353c04c8097004a32740308c2e820f10dc22881770a8e02242ba856d0ba2145c62d8d450132025c63581b9004a0a2402f840f0a15023e00084b908a201e40bb8547011213941d68045040608a46658e311ab233646d78ca301b210dc25585750ada15cc2ec851718b6177c209857918d607a4012828900be142a03cc16500f20114083808f043e19b2083c045043e19da047c001011e022425c807908a2011410186450cca139c7188d591c5a10c403885750b4a327414a82c10cd20e6c16d408f80f212e402286290c6a18ec047821f0c7d023e31884df0002114404785750ae616942ef8ce51c1e0a54218843b0c66) (q (ReplayFast.packedGroup 6 0x7440e5837715e117ae6448db8825b27744fa828505062592092c12d024a017211fc00d047d17a64ee84f9133d06461a181908bc708245f445bf90321fd438984b710210d9671788db040a22c2106c20d0426081445a4085844e02141b2454586ce23da239c159065d07ee46b85bf040a340c45641f98a8a235a080c1ff016207ec0fc847302010e1622885fe86d70d941b583851039175e412836d103916fe46b8211102d16ce05881ff0c1116b67088bb88b1b16342d685928b1b07442c6407b83962a745c28ba717662ec4017807a8b5b073c7088b928b272b347088af48b1b072c7088aea8ad723e447488b9193e1ffa2b4c445089115764dc855b977a384459e45538aa6298c1648a188ab308246d745578e5a1d1c30a873289d70b1c53043b58e321d1438642079b32305a02bc05709d506460c883b50f36081c3c4428194760a045a64335866a1ee22aac45118dd15460ff8c508a8f071c0a08d8c85df115417743b997b60de41dc451f8a3e22fc10b87ee87df0fbc5804545842624ea1f7cb47039e2e8200ecb17003a0c741f7401d962e195c00e431796022c5418b8b1a856f0adc5de43a58442146c1d245039aaa140a29ac8eb190222da297cbaf039e2d6228fc2130422200a28dc381034a392a0b6c16d0ffd083644d820d11c9135e1b18379120d0f765ca81cf15ed0afe26b83dd057d146619983410f8514364a283370f91021604288168a1702fc05e8760888b111420b83f08a1324ec62f89308a0f11d459f44b1959a0c7c59c43dd858a2aba1a6c15907b9049e097812700b903160228131018902b605684b08007000c064432986520d3416082c715f912d625a892e87d312fc23e432794ca0fa46f942b1864e0ac2281c0ff0441137666684dc89df2d0c2778a888a031e7c05b87fe884f004c1d2423188fa08c40a34327884e0c9a275c9550f3d0afe55282bf17b107260e4851e8893394c224442d885a10a405444dd816e063226dca8f000e2dc2256c4d319c104365e48abb021a2c42222c47908890e661cc813e831f063c2568345122d12d625a87c10f8d12d619b894282ab055409c447588ea07440e58af288eb2e6c0e78afa87bb054409c419b842e066a050c31901410f6e1b884b484db0f6413641f788ea07da186c355059a0f6c158801907ba0c32120c23b048109ae1358330832706040c9409b81fa026a07bc18301ed05b60b68a1e89b32b740e78b6a899f03cc69644bb8976084c267403f867e00fa26bcbff15760aec5f144cf842e1fe225dc8250422239225cc81b11b6085c3fa44b1815e0172256c18f0f5112ae25582110416226a255c7f9040a1faa24ac90b1176228470a848d0869123e688811c891726e457c8b3d039e2e5a231c93b115a082446b443589c6393a041c083113910ae21c832e82e705cc3c64415868a0cfc3c8406d80da068a204c4c300890fc625d80a883ef07dc0e243e789b2131a1f0c1710b190f4e27184b119ba3502081c10306b10dbe7058e2286cb089c48e891706de2032113c365044d0efe16289fa8777011400943b986c620821dbcb5501ca2b4a1dac1910edd0e3e05e80bf0eb1080625082008703129c53343539b6e386c3dd4351804e09ca02dc05b0f22234c19d88d680b7016c1a0833711bd0d3e0b986f8869b37fc586432994ee2a0c15c8a78864f10ac054430f99160772184ca3b16c20a1c5a342b7962e2f441908af8855b101c72d42a3854602f405f86f285471bfc05b871282ff05fc0c08b2485372d6c5ab84ad16750a665878b55039e2eaa138c34519e109461c983c8849710046d8423f8032032209dc13b0242017211ec32f01ba0322117c16b145d009e013862a82c7009c2754157804e33da0a3c0271c6d04ee0138a5881b7009c69e40c1804e133a001c027000502a601384dc80bb009c0b1405582d60844719805480b71e5c199879280af23fc01fc33306821e82013c9a3140a009c02b8ded0275009e50283fb007e016c4ff84c5133a009c203847d08e2273c117895880af02a4013805b13fe31e401f899d00ba28144de81ad07f6030402b894b130203945778501028d015e1fd813701b625a458c8a11138a039402b80a100ee092a09bc2c71c2103064ae897513c6279c0728d391886051a054c05b13fe0edc01f84c5076a04dc1d2405d82ae00fe013805b13fe00fc4ad895312b207444a780a91ac601744a5403f807e009c02d89ff1352030402e8993139e37ac4c040c183a2276201fca05004e016c4ff803f132e030423880b31b4a08bc1fb89ac807f28141fd8289007e01e2117ca05051208bc01f8993005b00b4279422586260a1427c41478052366a013c027039a072c060c05b13fe264c02e83d512d9009e0dd81470812051c0e7809f0376016c4ff83b5076e281463c84c5137a08fc4d3831512a6009c020828901ca13cc281851b1b9a03020a3c14702af055c4c9415f8016347a0abc05b133a27fa0a3c98b00b627fc02e83d512e504ee4f1828912b9036e1dc83b713a20c3c507406b87f200d4128405b81b6264c4fc805b01ca258a02dc06b00b61d9206dc05b018d01ae6f083d280b7016c035836102ae057c040813a80b709c410f830904e204c405980db00b60db40a382250479016e0a380db04e2080c0358361076a055c0af83b70102087c09d88e1076e) (ReplayFast.packedGroup 6 0x7160e28c0717b61edc49b44a182de336a057c0af190511060ba844f011611041f64093825a360c04980028933042405b850b0f510c16182832e846304b4118430d844608a442141f582de126429241a98aa206c2096c12d133d0186030841f0c2d04b60fa8d97025a06a4177894d039e255a0fac12d035228040fa85410a0a26ec02082ef131e0c344fa43d580520a240e4428b97d6196a115c23b00c2376a0d4c95f137609dc500834d133d059e0b38ccd03510036166800c825b0a2c115812d035a259a096c28b12a20f544ee812d026d0f56145896b07aa2522145c4a113ba08ac50089bb081e06b414589ab058e1792145c287026e281a115c0ff140227742508071045606c46bd828b13ba36244dd840f0c0627d2250c97907aa25aa24ac8eb11d21e741a08534888b0bac16d43278942127428e431788e21472186c28909e501be1aa806e857b01cc0268008837311440dc42b9816e08440ec41d3837a074a13ec40d04fa106a006c30d09da003400783268483090460082b917ca35bc60082bd1821071e6c681c68483125455e413b87aa04ea056c14f0159048e12083bd02450b960bc844483f7085c26e41f983f607e200ec01d062d045e04580f5052e045c293859f0b720b9426985bc896300f4614416782ce05a40b586f8845f05c41088e1f045d010e0218d751abd12561608c0087ab12544fa82ef13ba04b41ea85e8892b12c42038495018d12c613b89dd0bd227d41eac31b062600e41ea8d5d141903ae1a180ea810b02145f440c38eaa336439e40a7814e030a247c2cd16bd00be01781c88203040410882050fc90fae0388cd2873302e4247434d881e01e2179c0611a6633fc677415d865e0114302834c82ab03fc0a9c15300f605720a9c153080e12520a9c21f0962055409f83eb0362101c276800d008a054c68d842f05e60e640078d6d001612f41a6829102c60cbc13a42f3880e0bcc22a8c0d08e20872258c21f192200f404083a11b8a087416d8d7b036106d60da823482bb111c65e415582ba055224ac08100fe13b223bc49d1b250f466b38cff07a1095e148825688eb0a5c288859f193911262e7814b1935110e1b083c684bf022c305825f0a2111062ff85750a2e16946bc80968847099c7034417976a072c5e9418f831e23a2202cbdf03d105ce0b988c902e21eb20b9c17902e50a2e145898312ed0b0e56082c31ba22fc2161c2c505862b0a1ffc3951a990fee11083a909462cb41c043eb874204fa08bc16900ee045a13fc26904fe28f2182c30507510e7620b847681c322f4400890507d62432025c04b01c109fe13f8b4e800f285c0038a4e86cb0ffc6ce434f82c609ca1a5c285050628f2177c4071c910b3e24d835683330dec0cc42af88ea2ea42834281946a0a245a4426b84d62aac56482c3158909ae1358bf7058a3062135c2c9058e2fca056c15d02b602b46fe426985020a2413e8a3683230dac59981911675048e0da8122848306d4120816f0e8509060da81230f2d083659082c71501073657282c714e906be13382ee824705dc1a740c38246030a0d4c9b70eb901ee0d6807a832b056463a417f839a0d92042c48d116501ee07f808504aa0b3c16a8443088e10140d781a9055a368c2388c6d052201ec06380830be901ee00b83e3078e30740ca826b0192027400a827505c205fc03d8b3b14a62dd45508b87178a2f0c5e480290082017c211834b048101ee1b281cd00f62d52042c01701fe1014224844109da00340d78c91041a04fc2668291078e0e74134815d13f60abc64b8084841b1304224407987f601e20e6c20d068207321e9c1690a550c3e1a2830e827700e409d43b984260f4a0e2c4ff0772175a088c5150c410436088810c815f071c0e280af17ad11160bb8dd2886301dc3e7440997ba0cb21f8ccbd01fd0f763e5876d042a1e6218acaf7062a2f12088c11117750efe1bc85ae82f72c140e78ba2827305ec09c439d881211121c2cd8107910446088811314f50dae1ee81d103962bb209ec17b073a34a2036c17b027a2b1c036435f805600d451042278a8a23f2042c22706d60212168c20510690afe44b820b0fe9054e0ad815302710ade53482b705060a2452d42b797ca0a14535426d917a243410a8800839b2f5410282130f1106460e68ad2810735fc3f6808282db2f2c5298b3b0a7a2f02080c7f10416224a07fc101035206b407f8a5514d2368c636816d1c0a064425c416d841a0cfc1b240ff8202112415a8293080606a40d6843101fe2e7c72e8da308da31b4238856102da38141c88cc9018e16342ae84b1110505b6149856102da16342ae859309620b44519416d852615841b080b3018e12541af855b0aae26fc173860f0c2217442bb8c931892389207fc1af0202112414981a9035a10c41e38e5d1b4631b42b080ff027e05b400e82b682db23e445c816d11f903fe1498c6d0ac211b41e382b5018e307407f832f1106015c2d685f082030a4c15f810104d90afe22381ad008a04b42b4827a84db13041e38447086222dc476884f11d605e41c24101835a011422084c1088e06a40d782bf04da15a41f8827b09c204042f5426d93ba0efc4bc410185260f1c15f8045002604042d9826d0a6e15ac2f785f587ba2cea2f7c4ab0bde0ddc5ab426d9a1209b411f82ae8be32d145af45ef8956))))) (q (q (q (ReplayFast.packedGroup 6 0x2cc10f8012801f30c40078d8a8027004c68181a718ae004c10e80b108f2071c23b83a11a0610bc24e847b073e12a4084802102c6095c14982b7003d004e6b48c57008a0e7c254810902a601ac0d8842d034635ec0098019047e35b409f815d097a058c149827b003f015c00f406b80d604cc0c8406b8102315c03e82b100fe054c1cf81911ab608f414982b700ae302200fc01f181e2ae45fe82f317c1001600285ca80d300140a6405d800a13ea024c0050a6100ee00285d8804310b41dd4011881e3462002c9f71406001400880e512c100460028011063e00d41d883ad050615f4154401193be001400883b1075a35bc203803b13fa0c74051827712c203941a385b509da0b6460d8587056a282414e89ea800b264400280110252031a002c021000a004401c80491852277c6b7840705de306c1e48929018a057c0814049800a004401c8121026635744ef8011080e0bbc60d83c906b224a2002c00513d100860358991002202ac010805d0252305a010c011002e02ac01c800500d2008402489e880bb004402e815902750176008846f0616005c01c805d0a7e10e2035c9911406258414183f9005601ac127857b0b52032c00883af0762269417f809d186d032e1fc802b049e38ec2c2406b862627c2002ca0300d627dc20681ef000a17846ab406b93be01ac051c40713960042035c277002200ec203896104c60b646188c1b0b16282415a82a113d500460358991002215344e6401192f6028c50480cb014628240358991022600444bd897113e2090c27a858102aa08da051c3b1020a27c41d781610226379c4e680a305fe13d42c0897b002200c44fb82a9140504160898105140505860088155862627da089c011048e0ebc1d8826102aa28240b0811313ae130c0cf89a113e2092c2bd85a905fa117c6d1411382c227f4008824704c225ec1d783ad02260e2c2e18581049626820cfc46f13c905864fe8161002105564fe801102aa058618d89f682ab004412389fd04c201ac4c8897b075e0eb411b85810b8637641c5406b92f6004401883af075a055450482c700d627f419082710ba501ae008815514120ff403589f108de25ec1d983af140605844f489f7063e0a0c13289eb1cb20c1c1aa892304ce23da0b0c97b002200c413c816082ab280c03589f10022091c4bd83af075a0fe4082826113fa0c84087857f1aa1041600883f912f604144f581db050627da082c2d3084a299400c8e5880d725ec00883191c7a13d42c082371412100c08284c100d60aec5cf89ea80d701ac501410580220c6471e85ab0b82091c4bd83af075a098471f89fc802300444fb89610512280a065c9eb02aa2682008c0cb12f6277c4c8819f002225ec4fe83c7021e0eb43b580bd102d004600882b5059a0b544f58a09053e166c2a1825a8023101c4c88c311a36003c00889f712c239044f8846f001a35b46c589eb035e09f408282ac84fb0ecc1d683ab122213041608a08833f067c4fb425b9a7226820cfc99112f60ebc1d6819f13fa258472089f1001a358415689eb141232341d0839f058224720cfc96106c235344c8831d075a03943dc40cb92f6277c64882b512c2280c4fb80cb13fa26840638109058a38ec2e240cb804a324415a803d080e375412d8a0913d60a742cd85970a1e13d413e803d075e0ec42588c2d019627c44e6809d033d0b161d783ad07160e3418884a9055a27c2121c4690146090a154c28307f2093a150c5950539098e1d983b104c509f60848d7083e300142f0827c82c307c40b042718b02043c723426585760a7c2c88d5284c325ec4fe82c513bd07c661c826083df09e413041d3806205861fe8c7a82ab0ecc1508e430b3503a602984a10a2603a208ac3d708a2162427882650836300c22940f9868a0ce43da40ed82ea38a2059c07b088e0fc2000c0011085008e029816f0b9a173c2918c2501da000e0a584a080030004391877702de0554116856f0bba15d4221877700061f5429687230c36216c1e38391087a21a2001c39f19760ffc437885b10d20f6c43640018eee1c8c435827110a605bc0aa822d0ae2157c000807b05a220d41e0833b10ce000c437821f092e34bc26340038eee1c8c13888530676219c03d816f02aa08b42b685650aea16942b885630abe148c08a885b0102328424687230eee05bc1b0836710d20aa4067815102c2272441480b3000606f40e980e7004607c40f781e1009a03e41e6433b8eee055419d8dae85530aa4391800106060cc43068c7f04ba218c16e829513810f0641a87770faa02dc4d9882885a321ac3bb815505a21f5406380b715ee086c665886e85a31ddc391886b04e2214c03d816f02aa08b42ba85a50ae2148c10c83c110de045442d808105a21ddc391813f183a02cc363886706621834436825d1332218a1e0c47705a30d8465041558e461ddc0b78203099a15d42e882d10422084c3ea886f02aa0e7c10e8c5708ee21ac23880b106c213a40e38c93096a0f02266c7770dbe21b225cc295195d102e20581e4825b082c2674003825a000a1a7c12d069d04960968124856304b41584127825a049a216c12d08590d460968350804f04b40134163825a058a0abc12d02ad051e096814681b704b406d40c1825a0302054c12d01510176096805c866b015c19a8343067a24b219ac3350f7d) (ReplayFast.packedGroup 6 0x135c113403f866a00fc07c805680ff01fc50d8ab9050a2a2420080e51a2e2a52072cab91436039453d8a1b01662a2403f8247079e08942fd8abf12e22ada03fca8902622a94203807f14f604540f44131951201fc53d81d1154101fe552807f154204cc09841e9839e2a6a0f0c0771a1d024e11f809283bf101c06581471ca60f8c1f940d38a5e2c4a068c0d101a613da0eec0cd15ed0756110808315ed06e6227845110c906d628485190a1906b61a08068833b09a413f8b6082fb014c0d64133807a3712098ca8903962a6a053c2ef00f101fe03c8c910a66101c01e80a7018e323c69d81f3047e04c403f80db002611f423680b301520b6c17582b280f32f945a18a5b16f6103c15b8078823f02a41ce835c81db02240f580ed03c215b201fc03f0669042e05e8df6806b00d456740bb944e073c5234047808e004c08540478f72235c3aa8047115a24ec231810b00e204cc05d811f033a15bc2ee856d0aca15c42af848d0212139c1dc84b3086e05f462381d5071635f42e2417d837a222a099c19d0ae2157c4d9888a823f12340ba843b0869042e46b8047115a205c445814b0f71011e038875511ae139c3dc81b50ada316c0008c6b032e07e42ba852d0216205c06380b715ee086c49d804712660e040dd881700e2235c27381b50aea14b449d80471266031c05b8af70ae2158c44581411a423934099410b823e01ec038875511ae139c0da856d18b6000463581970ae6177c68182191276042c0348081036104ce03888d709ce1d540da85750b4a04cc49284b70bf205964cc83f702f9047e03888d70eaa000404488f909ce2bfc3dc407191b2047c49e87bb00e220640638353111a08440a58af7043622ba08fc7bb00e220643ab84a917f205942b789390bba021c08f8935035e01a20b2c93d00e2332c40c40718f76236403888fb0eae004c49e84e31a8215d42e88da102c901c603881659c0a24e2038c7570372249c04583bd11b213a40ee80690c0203b4678836100e212d46a58165051e02cc12e82e305b906e60dc806911b207760ef81dc837323640dc81dd802624f20dcc1b91b7e24d20dcc3bd072e32c40c788af096a15620d6c17703ba1124187418f84ce0a9c1784165880e004c49e836706fa24d4034830308f9052e079816b042203540de83c5046613242658567016103fe26484d308b902ce03d80b31b4603fc23882ef035a0642055c337161d01a646182230e9e05d448c800109ce0fb404484511a6e15c42ba856d032e158c062888701aa01a407780ab090634846fc803b0376059445340ab829623a448980ab029623a4062874f0002022448c88c307da15b462d81b90ae6177c2ba85a50a2e17444cc890f04ce108c22b828f122e14cc6a281e90af20f540728ad0829724643a788c309ce0314029818f00ca32940a5822e831f063c1cf891b0e9e014c46181ef07c9063e3a78917018a230c13b818f00a6227c0004027804e0bb413a41ef811200020f0cc5b07d606da0edc48d0bc506fe1c4861a835f0e441e341a386e20a920b6c38f000104a627e8cc7036d04862a981a2807304a401c813100260f8c6ae80c91b1a371409081a7010209146488293056e0d442b0816c834728742758a70833f2efc5b9834d14a1064e0c981e4804b00941e84133927224946e188d68163082c0994047842e011a01bc33d016100a601b8028830f04240fd40438472010a08bc373022d01ae035830882e710ec1c18163895a36b20b0c05307ca052c0fa414d97f208546888186818b05843d8878d02c608243c28775040603140a681730f5a1ebc327865318d2145437d40c582c21ec40a680c50f59058e0a686fb02c21ec43c687ad018a32820a6c1610f62058c032878d17f215d429685710abe085471c814d04421ea424c8d3503ae1eac0ccc1bb0a3505360b087b102c601943c682150299058e3c686fb02ea05843d882131a9a0ffc1b0813b0f5505860098065018e12640b08af704221e320b0c16104361e120b0c16100261ebc3d684e500ca03cc24c87a9041606620b0c065018e1264105863d15ed057e2dd8bf882bb0de466c41558a2a324a036c1a500d903061768017028e030423e402b8056261c51a8025150d054e06380131ca5053603280c709322bda06bc0d7051904fe11d806080470d140118da08277138c6f182a4826703cc692411588e2007c23e4061804a0fdc03040cd819a1402089c2e516ba1fe2082c03706bd00d601a80331aed040e03b8d58806307c4192402b806200ac01b8a14819b02f405f875e819712f405440c586f21ea2058c0d702de014c12f40ab84ba0a42032c06504de1c3c032880f03861fc2032c80f101a1fc427387610cce19ac38780ab0ffa1b7c3ef85710aea15cc06a85630b4a177c0328d2103c6078440484130902108c4028dc3193a266471585f9083e361c1fb811480cb20343b0880f0fe21b7c2ba85a50ae2148c3ef80d50e1e02ac3fe81710446199c33581bf0162201c05e833701ce20240288423100a022c6e18c9d133201a4032804281631fc43b0828d017a201a055c7610fe2139c3ef8d0d0686201a051c0a318ee297418f8a6c8147289c5168313145501fe1ad80cd07c6127a03ec32d08de30f2035c34b050101162478b46805300a46804021816217b200fc21b1ad100666138d448027)) (q (ReplayFast.packedGroup 6 0xd8402c403798de168c1fb83a6804311e423d80cb037e112c012801302ce011c10880bf041601841cd839300e20cdc04780370e3a1d0439d873f0e6208a407a82970122008419780cf1a3900de01280bf042211ec23c80cb037e131401b8097004201f4468408f898a11e40098101011e231204bc025017e084423d8479019606fc2628117006e2374047c02100fb0cbc0e3819480e31e3c37c80c5022e1e52030c047041608440098167098a0d8403080590f310186023821100b6004c23c847b019613140128341095602bc2a384290bda077419640598f2e1be43b986470c961e0c2728110808f004c23c84bd098a0d84012804700b201843ae86410c861bcc3b5875902aa006a030c3410ff212ac38b87d9008634da02cc76d0682208a023c01308f611e406581bf018e0e6c1c980650556011c40f881306a60a5c584404780260e6c032839308f211ec0658167037e011c38587150e221c3467c8def1c25011e23d8479019606fc00984c5008e1fcc3e982051a6e010c3f3404780260e6c0328393098a0d8423c84410fee1f3c14b8dcf1c3a1f8c021c197015d00de1058899022e2252012c0b1015211e423d8013037e010c1b08025008e1cf43fa88cf0f220164288859f0226097403088b9006e0e14469406188f211ec03880470e7a06fc467802500261fd4021836100b214442cf8c9d052a044c12e80b1174a01f4034835706e6235202cc73d02b60182023c01300860d84012816708f611e40df80b30162131c00f820300e2000427382330ada316c02387130ea61bfc2db81970792053c71a873502961cba023c04306c2009405980b1098e080c03880010112011c0818060808f009423d8479037e02cc058804306c2131c1018071002620442df8d1505920182012c47b08f206fc05980b100860d84263820300e200042258013095203b402384e500b2023c1198493080a1c4c2ba856d07ee02246ac851718b602640db82c90049023e1018daf06d20dfc6548c99198215d42b683f70b4a316c04b875319ca023c2db4097995215b462d85750a2e15c42af8c99011235642bc84fd021e0f540ec405988f211ec038804709ca010c1b08001037e004c254873d06de233c02c8c9d13320a5412e82cf00fa26d43c8817d1171010e23c847b00e200040df844b002612a405b8165008603b40238cd9018601640a280d91b82295c4678c9d13320fdc20f8d9119ae10fa021c165016e11e423d8071000206fc021873d119e05a404480ef012e0f4c28880f301ea167c44b88d5193a0e4c25c40ef80861cf40b2807700c32e94034404382ca02dc23c847b00e200040df801302d632a42ba856d0a5a316c02187530b6e065c06382a315ee0464643801f01de38d439a404382ca02dc23c847b00e232a42ba852d00020c340df844b0086316403b8069188222a409687b2808732a42b68c5b18d6060c27e808902d615d429680b50b4a145c2bb84e7096e34543058c9d13323264210807500e608ec0308043025211fc24881c101f211aa0b2c0b708f211ec03881bf00261c4c3fa88110b7e05d465084e70466345440b85750b4a2e9464e82c100d102de23c847b00e200040df8013040602dc389866f0ce61fd4408817502ca139c08888171882110403441118a2a0f0a05bc20308f211ec0388001037e02cc00982110d720afc35e873d119e02dc0888046816f1cf46208ced00d2235423a815a816302c42b2856d093a12fc0098167031e01c40b28ca68163126c24e84bf090a004c063818f02ca2bdc05b80b10fc21e020c7c0c703bd02de3c380b70fd1059610282110fd102c60588d271029006e00984e902f233c419f8333068207841198cd90aea15cc1b0837b06c60ddc28b85a50bbe1bcc3b3875f0ed201940c780a90eda1d8c225801b1b5a059430541e1840a08443ad415b82d20782013c15b004d06c605981b0830300e4103406183020182074c16f01d107be02882bc80db069c03640dd81ba0c120f1c4411865044e0008453119d006600c8d0681db2d7417280ed022500be5538b4717de00bc5be41998cb235120acc46d07d101f619881e302b20d7403e413988da12940cc411f875204e41d141058a3e047a076c1750e2d00d622880ec80530414014803483bf26d415f8af6802f005c0ef41eb802e109a0f4c0170855078e00b849683bb005c47341bf802e11520ccc01707e504fe701884a826b0a0c708405780ae240c47c836d1215047e06381dc82130de400040e1866e2ad202ac055121222f462485750ba213a4038832b0f49015645e87a50212080c09f880102d608b42b785dd0ae2157c038805507c2241448080e1121a0e4c24d8251029e054408f833081c3200403884e3070e03840a6819b07be052415c841d0e9604d41f2413f873e08643d2890d117a228c2468e2706c23532098c19903ad0386400813101c104263d288bd00e202f40848801037e2bdc01c813e837f084c009890c827f05c40388109100208b42ba85d1027e2424274832a827f01c42f9839f120a24341b6813a8213042410888bc8213042403880bf018e2bda070c80102e2138c254826d046615d43a581bf11da330c070808b11e104ce1c38cb8826301dc3a540e1895209b407089b1121231f4038411581aa120401d846703c503e62308465007503960c0813e80af) (ReplayFast.packedGroup 6 0x88c211823107ea11640548485010e1a54349882f10ca06e42208e2b1332327408a803b08223802043c2131c4e2bdc1b08d4d018d01c603b8001017a013400684e7051603544178213178d01be0e1807680bb003402e87270e56025c030405d801a1cac02e8e050e15017603b84e71bd215bc2ee80870e4a06bc0c48720809b0134044872700020034395820300ee139c02e82190e1605ac1c380bf07be063421d8725035e1c8202ec04d011200343958727012208842468d4d00c20d84713404d801a080c03b84e71c5a15bc2ee809f009a0864048848d18e60d846a680890002013410c809100ee139c1018e2d0ae2157c3bd80bd136620b2026c00d009a000404f80770406017411084e71c5a15bc2ee8d4300de21742b8855f02da04c2037c001001a027c101807709ce38b42b785dd009a350c0d787d7035e003404f807709ce080c71685710a4605d400080490ef202e4070887105260ab4664404d811220b4044800d013e000410182770fb21a2c347807709ce38b42b985df0aea14b42b885630a4605d43bd80b90266053406a80e700e601d4078804d03de01bc27b85e71932152c038409f80ee139c1018e2d0ada15942ba852d0112000443e882f013e01743ee8861078e06bc1b088790efe02e4180409f840608641ff80911a4e21e2044c001040602246508daf06f20d04006877e81130224006872a81130004101815c80bb01dc0ba805d0fba10ec221816280bb01dc2738e2d00ba15d203bc077001a21fa03bc09f00ee1f6c254872902ea34fc044856f0bba32ec1ff885f034621da04fc77d10f6025e04f800080ef1df410a8077012e21ea03bc77d0e52000403b80ab10bd01de1c1821500ee0e645fc40ab89c61ca40ba8cbb035e1f6c3be8877042a02e40c6409f842631f204bcc7d000102564d8885081230254006809110790256006883d012e02543e640978e3620ec418811b106605d40d788370092000204ac0950122004c41e4095906220ec006883d0ee200041098d410ade17746a183ff106d024641c88310426042466c408f817a0002045c77f0eb2046c0624049842a0e1c09d404781661d2402a88bb0042215a002c0c50406048c002804919e2011c0298750811321fc109884a80ff105470b407d839e292a03dc4310e39000e0b78003003101c6037845b07ee36a4205841a80df1354226819280db073c52440678082027c0c2822a80c70a1c14483ee80c3018c00687090df2018403680670e061bcc07a815f1899018e03186ff00ce1c0c17b82f919921c02031c0630e0901b6033870300c21bcc1ba800d0e11019e03086f3001a1c2410b80630e0a1c1c37a84510692189431386f902ce2fe466084050aea15b421b843b0866169462d8565018a0e444d886fd012216dc672829500ce32bc2cc86f70382083a031c00d0e1201843798ccb0df10186009870900c61bfc00687090df2084c03083ff0e060db45f44061801a1c24246806080c7018c37f40618dee018437f406599760312030c0610e0e1bd42288063027a031403285f70e05019607e821903420e5403681fe80c7018437c815d0e09018610986f880bb110c30d40519c2201e2021c7a70e9a015445f83ed0ae6177c2ba851709ce221406a88591a6e0174452805111e615e467388910882078c021405d910a03543a68055117e0fb42b6816f04462164044805d00c2242c0a580fb10060ffc483405180c2242c0f380511c0a200a028c0550e9a22fc42c8d37110a03541f6856d02de088c044805d00c6114462d84e700c2242c36786cd045e03d40788051120e04a44d884211cae23ba030c8bf0f7a33c202fc171046a15c429186071949016605e833701ad00b6144840f008200b2024cdaf11d5011e11685750a2e33c40f68d230ea100de147827b00a900d60028e0500ca1ce4420808911020014034800f116e031406a80b9068603a200cc3431ca1001642088c9018a1ce435986af119606b42288089045205dc55481990aaa1ad400c85c90baa01340288c5b18d613f4210805f000a03dc01a8094800b001402e8da701a2152a01ac08901e603c4094400f801e0f1a012ca7f14ee0ca4189835514f9003e01280c7136a00341d481d5094e02a4149800f062e128c72583fb05d20a42012c9b5004a108c063807b001a0ea40ea80dd1bfa392c1c081ab07f601bc1568328804b019405f80c7018a009405588c4804b031c03280bf07962c3c21188cb0e72230404580c5004a02fc0b4815106620cbc4c6825d133231542d085a701c614a4024854901ea0504449851b118d00961c3800d1199006e10c8e4a801b00341e3801a8043139c01a401b801a02cc00d84c7093a0f9c01081570321006e25f80210436006c5878ad3162628a41ea8ae08043004c063401b804a004c4da801b0215003601084c1098a009423d80130952031c57b8bcd006e0c5418f807905ae003403f8bc3083e0b041b28b3a806f13145e38021804a00dc05e80210026031c587404380a20bea01bc013006e1bcc10886f8806f11e423d80cb037e009401b839b072603140218211017e01c2021c47908f606fc262836100261d643b187691b9e0a5c3ad80431c3900de010847908f6032c0df844b06c2004c023876b0eda1d643b1817709ca03644d786b5011200da023c2110f3205a41058211098a))) (q (q (ReplayFast.packedGroup 6 0x25bc149401180062d840088b26802b0054149401980d202f406240158012005412a825300260a4400c85331b0603240528d8d07c611f413a814705d2030409282da80330a4400a80091976004c12983e31ca6003c67a847d08be11b40a3801d072e0b340128409003100960018cf51676122c04d817e8033000c1b08203025e009c09380011c120094025809d005e048c25a805b036a384c09d808503b6041c39b40159922000c5aa8ad3164a28e45ad8b5907ee00b2004c0c7052600240d381ab001a000c59d8407010631b423e40098006006459d81b100120034203801501060f8c72983270a3607f402f81ea8013065c000810d000e002200cc407034a00d400c84c519ea0e9200cc00f001a000c00c8b56805f2d8c5938a3b151603945a8402980062a3451e8ad716522cdc0338b52804b000c5ac401f88762d6a004c0610eba34dc3b64007800628e41db80038012009400380290006294c00f81cb0302291c5258a4d056a04d2001c00900060abc5e5818103960ad45d183cf1769000e017800303020ad41a68e11006100a60d58007804a02cc00480290066294c0e58a47000e292c09a8a4c806702cc00480331796072c54f8ba3176a2edc1428136806700bc02480b300120d3401883cf09b6072c548813716f100c6004819f03962daa017c00914aa0a1c14481cb174100a60128029191e00bc0598121056e0142017c0250052323c01880b304d60adc01783cf00f100c60128029191e02cc15b802f130e2d2c0c5834d0a82160c01885db06362a5c09b8b808063009403c402f81660b0c0178e1117dd00be708834d16f900a60598009006200dc0198029026e00ea014c033005e0a0c0144033801202ea018c0310066261c0598b4b0012062c2a08505007201041ea84f302f608341e74039930e062c2a08583001213641e78aef039900ce0048285051205ea018c009163a018c0194025804a01340188039018d01360d58025804a00c420380b30012031c0a9823f013633f2024c00900920d3420b404980122ddc0e58b6e806300241b54003869a002400181d10119000e0048002804b101c0598025192200f40ac8c8f1a76031c09580db015211140494025804a00c201dca13039e285a01bc0091461009601280330012034c1ea800916da073c5704035801a0f2c702814f0a3a31c4110403380122c741a68ae2804b09dc1778025006300240368a28805f00240a14029801201f4516402584ee0bbc00480d304ee0a2400482ef0531007e0048a5303a2072c511401d873a0b6a004c4710012003428e4019844235540e24015801a33d2004c54d056e00640598b4b0052050458c8009003e062c2a0858303a200740518d69015a005470881d30b8e0ad40d08029001a00940d381a90482072456f4025856a009408f401f95ee1a9405f80bd177a02845e740198a9a0adc00484f9033e074400acadd160a0d3451340098a9a0694238801f133637f46b4814103ee151c00a81e705260d3c13d8037008600640d58008803313e43658e10801300a45a5818b0a76153c13d8019005e00246b28b8d171e290c0188b9080371e2c66c87a280332aac50c834d1525003e00682ac80132c1c5fb8b7f00660722001caf7039e2da2000c003009a002400c801b001e000200dce050011006600d804f000620fc000858f0a42000c38e804d006a00ec0b78053068600641248049019e09741988844809f013c1b08003107e212c02680350012003409f884d09be16742ee8001059601ec1ca84af108d013e1e38008809b000c0048cbb0f9e212c006884d09be1dcc0d78187108d01260b780531b8d00ee047801b80061dca004c0090036000c3b9882701aa29bc000401b8006003442640099092000e03b800302f201340048c690baa15dc1098d4119420182004c00302120132001c00300b2006c00488571976213a004c07700ba0134004877b00020d0c0b0400980060164032800100ee017427380530075000e03b805d02ea006c0068dfb194e15c42ba85230a2e00243e8875902da000c00040098002002403b805d02ea006c0068dfb194e15cc2ef856f0bba15d42d285170a5a15c42d88059009a139c05f819b070e01241738489090e047408c843700e6052426980ff0132013c42786830d0a21542cc8094809f0a241438322801301dc02e8175003600346fd8ca70ae6177c2b785dd0aea145c296804d09ce1a3c34588570fb2000405f819b070e0b9c244848701fe316405a8119086e10640398075029214e404c804f0011017e0a783ca80bb0164390872700361c7c026806100ba32ec385405d81d6000202cc04d00b201dc21d800100c20e0c0b8821302c50166026807702ea00041098172809b006c00680430e561dfc029807709ce000401dc34300bd006e02e8001003600ec1bc8213194100ee006801b000201743bf834100dd006e02e800d00ee006c3bd803b1c0a022a01dc00d0efe000402e8175197606bc3ac80490ef1006e000807700ba013400680bd07da15c42b7855f0bba01c401d887d04262bdc0eb8d43018e06ec43a801b012206f4416403b80ba01dc1f685710ac6157c291800100b202f40ba804d001a00ec439882b0426021c06a8bcb03b2134407383d503c900ee02e807707da15cc2ef85750b4a15c42b1856d000202f4026800d09ce) (ReplayFast.packedGroup 3 0x9ca002c00d0012000410181ab000a0d84647800700350016010801500320b7c053849500d20c6c00240198006005416f801915a500861778003048e004c4e484071a36003c197815905b6140c01f80570089003670280018006009c0068009005a2cec000802f076a12ec0d98023181600841ee402f800601ac203800f033a003459d8083064e0964664800b069d00b6013800d00120412013c0c7004e00240068221034a000c006806b033a338c1f18e5305ea003c203800b027211c41008473069d009e0018009019a2b4a008c003168e0044126401d800628fc5b2828916c5005600184ee8013002400a8081002a)) (q (ReplayFast.packedGroup 2 0x10c00280030535001e001812300aa137c1238b3b04261e2c45d88b9017a01fc1df4005800a0004004801d000601ac0ce800b002606ac5398007002e0c5c68d800f01be0b34170802916aa000c1448a38801708fc6c18e49007a14cc1ec81e904e5001e00181ab033a01ac00989c919c60f8c007800b065e) (q (ReplayFast.packedGroup 1 0x381400584070049001e00480010026010c002800d000e2d2c0078361002a0ad4040802b0022011c300807e802b000c02a801f0929003e00480010026) (ReplayFast.packedGroup 0 0x166000c003800500020024035819d0026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17485 : (runProg 6 (evenMask 217) (s17485,get4 s17485 0) p17485).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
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
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4331 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4365 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4367 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6141 := (m.poolC false [9, 39] [30] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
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
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h26 h40 h84 h86 h88 h92 h104 h106 h122 h124
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u92 (R u88 (R u84 Z1001 84) 88) 92)
  have u82 := (R u92 (R u88 (R u84 Z1007 84) 88) 92)
  have u68 := (R u92 (R u88 (R u84 Z1013 84) 88) 92)
  have u116 := (R u92 (R u88 (R u84 Z1014 84) 88) 92)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u90 := (R u26 Z1288 26)
  have u28 := (R u92 Z1394 92)
  have u91 := (R u124 (R u92 (R u84 Z1429 84) 92) 124)
  have u76 := (R u124 (R u92 (R u84 Z1440 84) 92) 124)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u60 := (R u124 Z3071 124)
  have u123 := (R u124 (R u122 (R u92 Z3101 92) 122) 124)
  have u128 := (R u124 (R u122 (R u92 Z3110 92) 122) 124)
  have u108 := (R u124 (R u122 (R u92 Z3113 92) 122) 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s17485 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5154 u120 120),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1499,(R (R (R Z6642 u40 40) u104 104) u116 116),Z1499,Z1499⟩,⟨(R u49 Z2551 49),(R (R (R Z7800 u40 40) u104 104) u116 116),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3841⟩,⟨⟨(R u86 Z293 86),(R (R Z5599 u91 91) u96 96),(R u86 Z293 86),(R u86 Z293 86)⟩,⟨Z1828,(R Z6898 u116 116),Z1828,Z1828⟩,(R u63 Z3031 63),(R (R Z4326 u87 87) u96 96)⟩,⟨⟨(R u79 Z656 79),(R Z5776 u120 120),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z2109,(R Z7132 u108 108),Z2109,Z2109⟩,Z3352,(R (R Z4745 u72 72) u76 76)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z6084 u108 108),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2364,(R Z7393 u83 83),Z2364,Z2364⟩,Z3637,(R (R (R Z4984 u76 76) u91 91) u106 106)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5186,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1549 u90 90) u96 96),(R (R Z6731 u68 68) u82 82),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,(R u49 Z2707 49),Z3939⟩,⟨⟨(R u1 Z415 1),Z5668,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1894,(R (R Z6985 u40 40) u104 104),Z1894,Z1894⟩,(R u127 Z3163 127),(R (R Z4458 u91 91) u120 120)⟩,⟨⟨Z702,Z5813,Z702,Z702⟩,⟨Z2154,(R Z7170 u116 116),Z2154,Z2154⟩,Z3433,(R (R Z4804 u72 72) u87 87)⟩,⟨⟨(R u86 Z1058 86),(R (R (R Z6207 u40 40) u82 82) u104 104),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2394,(R Z7592 u108 108),Z2394,Z2394⟩,Z3682,(R Z5015 u76 76)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5455 u87 87) u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6782 u68 68),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u86 Z2788 86),(R Z4049 u76 76)⟩,⟨⟨Z481,(R Z5717 u96 96),Z481,Z481⟩,⟨Z1934,(R Z7027 u108 108),Z1934,Z1934⟩,(R u122 Z3220 122),(R Z4538 u96 96)⟩,⟨⟨Z723,Z5856,Z723,Z723⟩,⟨Z2255,(R Z7246 u82 82),Z2255,Z2255⟩,Z3495,(R (R Z4854 u72 72) u96 96)⟩,⟨⟨(R u26 Z1242 26),(R (R Z6276 u83 83) u108 108),(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨Z2477,(R (R Z7698 u40 40) u104 104),Z2477,Z2477⟩,Z3745,(R (R Z5044 u76 76) u120 120)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z5480 u87 87),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1786,(R Z6844 u68 68),Z1786,Z1786⟩,(R u49 Z2926 49),(R Z4138 u91 91)⟩,⟨⟨(R (R Z562 u76 76) u91 91),(R Z5743 u96 96),(R (R Z562 u76 76) u91 91),(R (R Z562 u76 76) u91 91)⟩,⟨Z1977,(R (R (R Z7061 u40 40) u83 83) u104 104),Z1977,Z1977⟩,(R u63 Z3267 63),(R Z4654 u106 106)⟩,⟨⟨(R u79 Z751 79),(R (R (R Z6003 u40 40) u68 68) u104 104),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2348,(R (R (R Z7284 u82 82) u108 108) u116 116),Z2348,Z2348⟩,Z3572,(R Z4912 u76 76)⟩,⟨⟨(R Z1362 u28 28),(R (R Z6544 u40 40) u104 104),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u113 Z2529 113),(R (R (R Z7749 u40 40) u104 104) u108 108),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3793,(R (R Z5120 u91 91) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5159,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1504,(R (R Z6647 u40 40) u104 104),Z1504,Z1504⟩,⟨Z2594,(R (R (R Z7818 u40 40) u104 104) u108 108),Z2594,Z2594⟩,Z3868⟩,⟨⟨(R u15 Z308 15),(R (R Z5633 u91 91) u106 106),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1838,(R (R (R Z6910 u40 40) u82 82) u104 104),Z1838,Z1838⟩,(R u63 Z3126 63),(R (R Z4342 u87 87) u106 106)⟩,⟨⟨Z671,(R Z5783 u120 120),Z671,Z671⟩,⟨(R Z2131 u106 106),(R (R Z7145 u40 40) u104 104),(R Z2131 u106 106),(R Z2131 u106 106)⟩,Z3372,(R (R Z4750 u72 72) u76 76)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z6127,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2368,(R Z7441 u116 116),Z2368,Z2368⟩,Z3644,(R Z5001 u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z5436 u87 87) u91 91) u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z6741 u40 40) u68 68) u104 104),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u113 Z2739 113),(R Z3978 u72 72)⟩,⟨⟨(R u65 Z440 65),(R Z5680 u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1905,Z6997,Z1905,Z1905⟩,Z3177,Z4482⟩,⟨⟨Z708,Z5828,Z708,Z708⟩,⟨Z2198,(R (R (R Z7185 u82 82) u83 83) u116 116),Z2198,Z2198⟩,Z3452,(R (R (R Z4810 u72 72) u87 87) u120 120)⟩,⟨⟨(R u88 (R u86 Z1106 86) 88),(R (R Z6216 u82 82) u108 108),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R Z2399 u106 106),(R (R Z7612 u40 40) u104 104),(R Z2399 u106 106),(R Z2399 u106 106)⟩,Z3697,(R (R Z5022 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5460 u87 87) u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1723,(R (R (R Z6811 u40 40) u68 68) u104 104),Z1723,Z1723⟩,(R Z2800 u120 120),(R (R Z4078 u76 76) u96 96)⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),(R Z5721 u96 96),(R (R (R Z509 u76 76) u90 90) u106 106),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨Z1944,(R Z7034 u116 116),Z1944,Z1944⟩,(R u63 Z3232 63),Z4568⟩,⟨⟨(R u15 Z732 15),(R Z5954 u68 68),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2295,(R (R Z7254 u82 82) u116 116),Z2295,Z2295⟩,Z3501,(R Z4864 u72 72)⟩,⟨⟨(R Z1286 u90 90),Z6408,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R (R Z2504 u104 104) u128 128),(R (R Z7714 u40 40) u104 104),(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,Z3758,(R Z5053 u76 76)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5489 u87 87) u106 106),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1797,(R (R (R (R Z6864 u40 40) u68 68) u104 104) u108 108),Z1797,Z1797⟩,(R u49 Z2932 49),Z4154⟩,⟨⟨Z587,(R Z5754 u106 106),Z587,Z587⟩,⟨Z2015,Z7096,Z2015,Z2015⟩,(R u63 Z3274 63),Z4694⟩,⟨⟨(R u15 Z760 15),(R Z6024 u68 68),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2352,(R Z7321 u83 83),Z2352,Z2352⟩,Z3595,(R Z4916 u76 76)⟩,⟨⟨Z1464,(R (R Z6575 u40 40) u104 104),Z1464,Z1464⟩,⟨(R u113 Z2534 113),Z7755,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3810,(R Z5131 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5165 u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u26 Z1512 26),(R Z6684 u108 108),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u49 Z2608 49),(R (R (R Z7827 u40 40) u104 104) u116 116),(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3879⟩,⟨⟨(R u15 Z320 15),(R Z5653 u96 96),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R (R (R Z1869 u68 68) u104 104) u108 108) u116 116),(R Z6921 u83 83),(R (R (R (R Z1869 u68 68) u104 104) u108 108) u116 116),(R (R (R (R Z1869 u68 68) u104 104) u108 108) u116 116)⟩,(R u63 Z3137 63),(R (R Z4358 u87 87) u120 120)⟩,⟨⟨Z690,Z5792,Z690,Z690⟩,⟨Z2137,(R (R Z7154 u40 40) u104 104),Z2137,Z2137⟩,Z3392,(R Z4760 u72 72)⟩,⟨⟨(R Z938 u20 20),(R (R Z6143 u40 40) u104 104),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2376,(R Z7450 u116 116),Z2376,Z2376⟩,Z3661,(R (R (R Z5005 u76 76) u96 96) u106 106)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5443 u87 87) u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1629 u28 28),(R Z6746 u68 68),(R Z1629 u28 28),(R Z1629 u28 28)⟩,Z2753,(R (R Z4006 u72 72) u96 96)⟩,⟨⟨(R u65 Z452 65),(R Z5692 u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1922,(R Z7011 u108 108),Z1922,Z1922⟩,(R Z3199 u58 58),(R Z4518 u96 96)⟩,⟨⟨Z714,(R Z5842 u106 106),Z714,Z714⟩,⟨(R (R Z2240 u108 108) u123 123),(R Z7218 u82 82),(R (R Z2240 u108 108) u123 123),(R (R Z2240 u108 108) u123 123)⟩,Z3460,(R (R Z4838 u72 72) u96 96)⟩,⟨⟨(R u86 (R Z1127 u82 82) 86),(R Z6244 u83 83),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7618 u108 108),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3710,(R Z5028 u76 76)⟩⟩,⟨⟨⟨Z152,(R Z5465 u87 87),Z152,Z152⟩,⟨Z1737,(R Z6829 u68 68),Z1737,Z1737⟩,(R u63 Z2815 63),(R Z4086 u76 76)⟩,⟨⟨(R u15 Z513 15),(R Z5726 u96 96),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1957,(R Z7044 u82 82),Z1957,Z1957⟩,(R u63 Z3237 63),(R Z4594 u106 106)⟩,⟨⟨(R u79 Z743 79),(R (R Z5962 u68 68) u82 82),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2318,(R (R Z7267 u82 82) u108 108),Z2318,Z2318⟩,Z3519,(R Z4872 u72 72)⟩,⟨⟨(R u26 Z1305 26),Z6444,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R u49 Z2514 49),(R Z7723 u108 108),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3762,(R Z5092 u87 87)⟩⟩,⟨⟨⟨Z247,(R Z5494 u87 87),Z247,Z247⟩,⟨Z1814,(R Z6879 u68 68),Z1814,Z1814⟩,(R u122 (R u113 Z2947 113) 122),(R Z4162 u106 106)⟩,⟨⟨(R u15 Z619 15),(R Z5765 u120 120),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z2025 u104 104),Z7103,(R Z2025 u104 104),(R Z2025 u104 104)⟩,Z3320,(R Z4726 u120 120)⟩,⟨⟨(R u15 Z764 15),Z6050,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2356,(R Z7330 u83 83),Z2356,Z2356⟩,Z3616,(R (R Z4954 u76 76) u87 87)⟩,⟨⟨Z1470,(R (R Z6631 u40 40) u104 104),Z1470,Z1470⟩,⟨(R u113 Z2538 113),(R Z7761 u108 108),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3817,(R Z5139 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5175 u106 106) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u86 Z1534 86),(R Z6721 u68 68),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2653,(R Z7849 u116 116),Z2653,Z2653⟩,(R Z3895 u72 72)⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z5658 u96 96),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1885,Z6960,Z1885,Z1885⟩,(R u127 Z3152 127),(R Z4432 u91 91)⟩,⟨⟨Z694,(R (R Z5799 u106 106) u120 120),Z694,Z694⟩,⟨Z2145,Z7161,Z2145,Z2145⟩,Z3399,(R Z4767 u72 72)⟩,⟨⟨Z1037,(R Z6192 u82 82),Z1037,Z1037⟩,⟨Z2384,Z7584,Z2384,Z2384⟩,Z3668,(R (R (R Z5009 u76 76) u96 96) u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5450 u87 87),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R (R Z6757 u40 40) u68 68) u82 82) u104 104),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2765,(R Z4030 u72 72)⟩,⟨⟨Z472,(R (R Z5710 u96 96) u106 106),Z472,Z472⟩,⟨Z1930,(R (R (R Z7017 u40 40) u104 104) u108 108),Z1930,Z1930⟩,(R Z3203 u58 58),(R (R Z4525 u96 96) u106 106)⟩,⟨⟨Z718,(R (R Z5847 u106 106) u120 120),Z718,Z718⟩,⟨Z2247,(R Z7238 u82 82),Z2247,Z2247⟩,Z3467,(R (R Z4850 u72 72) u96 96)⟩,⟨⟨(R Z1154 u24 24),(R Z6264 u83 83),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7690 u40 40) u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3733,(R (R Z5038 u76 76) u106 106)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z5472 u87 87),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z1762 u106 106),(R Z6839 u68 68),(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R (R Z2855 u87 87) u120 120),(R Z4098 u76 76)⟩,⟨⟨(R u15 Z524 15),(R (R (R Z5735 u96 96) u106 106) u120 120),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1969,(R Z7055 u83 83),Z1969,Z1969⟩,(R u127 Z3254 127),Z4630⟩,⟨⟨(R u79 Z747 79),(R Z5980 u68 68),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2343,(R (R (R (R Z7275 u40 40) u82 82) u104 104) u116 116),Z2343,Z2343⟩,Z3536,(R (R Z4906 u76 76) u87 87)⟩,⟨⟨(R (R (R u26 Z1314 26) u28 28) u58 58),(R Z6516 u108 108),(R (R (R u26 Z1314 26) u28 28) u58 58),(R (R (R u26 Z1314 26) u28 28) u58 58)⟩,⟨(R u113 Z2525 113),(R (R Z7741 u40 40) u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3767,(R Z5098 u87 87)⟩⟩,⟨⟨⟨(R Z270 u22 22),(R Z5502 u87 87),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1821,Z6893,Z1821,Z1821⟩,(R u124 (R u122 Z2992 122) 124),(R Z4178 u120 120)⟩,⟨⟨(R u15 Z632 15),(R Z5770 u106 106),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z2084,(R Z7123 u108 108),Z2084,Z2084⟩,Z3326,(R (R (R Z4740 u72 72) u76 76) u96 96)⟩,⟨⟨(R u15 Z768 15),(R (R Z6074 u40 40) u104 104),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2360,(R Z7351 u83 83),Z2360,Z2360⟩,Z3620,(R (R Z4961 u76 76) u87 87)⟩,⟨⟨Z1494,(R (R (R Z6636 u40 40) u104 104) u108 108),Z1494,Z1494⟩,⟨(R u49 Z2544 49),(R (R (R Z7779 u40 40) u104 104) u116 116),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3829,(R Z5144 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z5156,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1500,(R (R (R Z6643 u40 40) u104 104) u116 116),Z1500,Z1500⟩,⟨(R u122 (R u113 Z2572 113) 122),(R (R Z7801 u40 40) u104 104),(R u122 (R u113 Z2572 113) 122),(R u122 (R u113 Z2572 113) 122)⟩,Z3854⟩,⟨⟨(R Z295 u72 72),(R (R Z5610 u91 91) u106 106),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1832,Z6899,Z1832,Z1832⟩,(R u63 Z3037 63),(R Z4329 u87 87)⟩,⟨⟨(R u79 Z657 79),Z5779,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z2121,Z7133,Z2121,Z2121⟩,Z3355,(R (R Z4746 u72 72) u76 76)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z6094,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2365,Z7412,Z2365,Z2365⟩,Z3639,(R (R Z4991 u76 76) u96 96)⟩⟩,⟨⟨⟨Z35,(R Z5187 u120 120),Z35,Z35⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6735 u68 68),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u49 Z2719 49),Z3943⟩,⟨⟨(R u1 Z426 1),(R Z5669 u120 120),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1896,Z6993,Z1896,Z1896⟩,(R u127 Z3164 127),(R Z4470 u96 96)⟩,⟨⟨Z703,(R Z5818 u106 106),Z703,Z703⟩,⟨(R Z2162 u58 58),(R (R Z7177 u82 82) u83 83),(R Z2162 u58 58),(R Z2162 u58 58)⟩,Z3434,(R (R (R Z4806 u72 72) u87 87) u106 106)⟩,⟨⟨(R Z1075 u87 87),(R (R (R Z6208 u40 40) u82 82) u104 104),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R Z2395 u106 106),(R Z7594 u116 116),(R Z2395 u106 106),(R Z2395 u106 106)⟩,Z3684,(R Z5017 u76 76)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z5457 u87 87) u96 96) u106 106),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6783 u68 68),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u86 Z2789 86),(R Z4051 u76 76)⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z5718 u96 96) u106 106),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1941,(R Z7029 u108 108),Z1941,Z1941⟩,(R u122 Z3221 122),(R (R Z4542 u96 96) u120 120)⟩,⟨⟨(R u15 Z726 15),(R Z5857 u120 120),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z2257,(R (R (R Z7250 u40 40) u82 82) u104 104),Z2257,Z2257⟩,Z3496,(R (R Z4855 u72 72) u96 96)⟩,⟨⟨Z1247,(R Z6280 u83 83),Z1247,Z1247⟩,⟨(R Z2478 u40 40),(R (R Z7705 u40 40) u104 104),(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3746,(R Z5046 u76 76)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z5481 u87 87) u106 106),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1787,(R Z6846 u68 68),Z1787,Z1787⟩,(R u49 Z2927 49),Z4142⟩,⟨⟨Z574,(R Z5746 u96 96),Z574,Z574⟩,⟨(R Z1999 u40 40),(R (R Z7063 u83 83) u108 108),(R Z1999 u40 40),(R Z1999 u40 40)⟩,(R u63 Z3268 63),(R Z4658 u106 106)⟩,⟨⟨(R u79 Z757 79),(R (R (R Z6004 u40 40) u68 68) u104 104),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2349,(R (R Z7285 u82 82) u108 108),Z2349,Z2349⟩,Z3575,(R Z4913 u76 76)⟩,⟨⟨(R Z1364 u28 28),(R Z6552 u108 108),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u113 Z2531 113),(R (R Z7750 u40 40) u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3794,(R Z5127 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5160,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u26 Z1506 26),(R (R Z6648 u40 40) u104 104),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u49 Z2596 49),(R (R (R Z7823 u40 40) u104 104) u108 108),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3874⟩,⟨⟨(R u15 Z309 15),(R (R Z5634 u91 91) u106 106),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1840 u40 40),(R (R Z6912 u82 82) u108 108),(R Z1840 u40 40),(R Z1840 u40 40)⟩,(R u63 Z3127 63),(R Z4353 u87 87)⟩,⟨⟨Z680,Z5785,Z680,Z680⟩,⟨(R Z2133 u106 106),(R Z7147 u108 108),(R Z2133 u106 106),(R Z2133 u106 106)⟩,Z3373,(R (R Z4753 u72 72) u87 87)⟩,⟨⟨(R (R Z887 u20 20) u22 22),Z6128,(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z2370,Z7442,Z2370,Z2370⟩,Z3645,(R (R Z5002 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5437 u87 87) u91 91),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6742 u68 68),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u113 Z2743 113),(R (R Z3990 u72 72) u87 87)⟩,⟨⟨(R u65 Z441 65),(R Z5688 u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1918,(R Z6998 u116 116),Z1918,Z1918⟩,Z3185,Z4498⟩,⟨⟨Z709,(R Z5838 u106 106),Z709,Z709⟩,⟨Z2214,(R Z7191 u82 82),Z2214,Z2214⟩,Z3455,(R (R Z4812 u72 72) u87 87)⟩,⟨⟨(R u88 (R u86 Z1116 86) 88),(R Z6226 u82 82),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨(R Z2400 u106 106),(R (R (R Z7613 u40 40) u104 104) u108 108),(R Z2400 u106 106),(R Z2400 u106 106)⟩,Z3701,(R Z5024 u76 76)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z5461 u87 87) u96 96) u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1734,(R (R Z6813 u68 68) u108 108),Z1734,Z1734⟩,Z2806,(R (R Z4079 u76 76) u96 96)⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R (R Z5722 u96 96) u120 120),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R Z1950 u40 40),(R Z7040 u82 82),(R Z1950 u40 40),(R Z1950 u40 40)⟩,(R u63 Z3233 63),Z4572⟩,⟨⟨(R u15 Z735 15),(R Z5956 u68 68),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2300,(R Z7255 u82 82),Z2300,Z2300⟩,Z3505,(R (R Z4865 u72 72) u120 120)⟩,⟨⟨(R u26 Z1293 26),Z6412,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R (R (R Z2505 u104 104) u108 108) u128 128),(R (R (R Z7715 u40 40) u104 104) u116 116),(R (R (R Z2505 u104 104) u108 108) u128 128),(R (R (R Z2505 u104 104) u108 108) u128 128)⟩,Z3759,(R (R Z5055 u76 76) u120 120)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z5490 u87 87) u106 106),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1799,(R (R (R (R Z6866 u40 40) u68 68) u104 104) u116 116),Z1799,Z1799⟩,(R Z2935 u58 58),Z4155⟩,⟨⟨(R Z588 u28 28),Z5757,(R Z588 u28 28),(R Z588 u28 28)⟩,⟨Z2019,Z7097,Z2019,Z2019⟩,Z3317,(R Z4698 u120 120)⟩,⟨⟨(R u15 Z761 15),Z6030,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2353,(R Z7322 u83 83),Z2353,Z2353⟩,Z3613,(R Z4917 u76 76)⟩,⟨⟨Z1465,(R (R Z6603 u40 40) u104 104),Z1465,Z1465⟩,⟨(R u113 Z2535 113),Z7757,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3811,Z5134⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5169 u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u26 Z1513 26),(R Z6713 u68 68),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u49 Z2609 49),(R (R Z7828 u40 40) u104 104),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3880⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z5654 u96 96),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R (R (R (R Z1870 u68 68) u104 104) u108 108) u116 116),(R Z6922 u83 83),(R (R (R (R Z1870 u68 68) u104 104) u108 108) u116 116),(R (R (R (R Z1870 u68 68) u104 104) u108 108) u116 116)⟩,(R u63 Z3139 63),(R Z4365 u87 87)⟩,⟨⟨Z691,(R Z5796 u106 106),Z691,Z691⟩,⟨Z2138,(R (R (R Z7155 u40 40) u104 104) u116 116),Z2138,Z2138⟩,Z3394,(R (R Z4761 u72 72) u106 106)⟩,⟨⟨(R Z940 u20 20),(R (R Z6144 u40 40) u104 104),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2377,Z7578,Z2377,Z2377⟩,Z3663,(R (R Z5006 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5445 u87 87),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1630 u24 24),(R (R Z6753 u68 68) u82 82),(R Z1630 u24 24),(R Z1630 u24 24)⟩,Z2755,(R Z4014 u72 72)⟩,⟨⟨Z459,Z5698,Z459,Z459⟩,⟨Z1923,Z7012,Z1923,Z1923⟩,(R Z3200 u58 58),(R Z4519 u96 96)⟩,⟨⟨Z715,(R Z5843 u106 106),Z715,Z715⟩,⟨Z2243,(R (R (R Z7220 u40 40) u82 82) u104 104),Z2243,Z2243⟩,Z3462,(R Z4839 u72 72)⟩,⟨⟨Z1141,(R Z6252 u83 83),Z1141,Z1141⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7623 u108 108),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3716,(R (R Z5029 u76 76) u106 106)⟩⟩,⟨⟨⟨Z159,(R (R Z5466 u87 87) u106 106),Z159,Z159⟩,⟨Z1750,(R (R (R Z6832 u40 40) u68 68) u104 104),Z1750,Z1750⟩,(R u63 Z2826 63),(R Z4087 u76 76)⟩,⟨⟨(R u15 Z517 15),(R (R Z5732 u96 96) u106 106),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1958,(R (R (R Z7046 u40 40) u82 82) u104 104),Z1958,Z1958⟩,(R u63 Z3238 63),Z4602⟩,⟨⟨(R u79 Z744 79),(R (R Z5964 u68 68) u82 82),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2319,(R (R Z7269 u82 82) u116 116),Z2319,Z2319⟩,Z3521,(R (R Z4876 u72 72) u106 106)⟩,⟨⟨(R (R u26 Z1309 26) u28 28),Z6496,(R (R u26 Z1309 26) u28 28),(R (R u26 Z1309 26) u28 28)⟩,⟨(R u49 Z2516 49),(R (R Z7724 u108 108) u116 116),(R u49 Z2516 49),(R u49 Z2516 49)⟩,Z3763,(R Z5094 u87 87)⟩⟩,⟨⟨⟨Z249,(R Z5498 u87 87),Z249,Z249⟩,⟨Z1815,(R Z6884 u82 82),Z1815,Z1815⟩,(R u113 Z2955 113),(R Z4163 u106 106)⟩,⟨⟨(R u15 Z621 15),Z5767,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z2027 u104 104),(R Z7104 u116 116),(R Z2027 u104 104),(R Z2027 u104 104)⟩,Z3321,(R (R Z4733 u72 72) u76 76)⟩,⟨⟨(R u15 Z765 15),Z6060,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2357,(R Z7343 u83 83),Z2357,Z2357⟩,Z3617,(R (R (R Z4955 u76 76) u87 87) u96 96)⟩,⟨⟨Z1471,(R (R Z6632 u40 40) u104 104),Z1471,Z1471⟩,⟨(R u113 Z2540 113),(R Z7763 u116 116),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3823,(R Z5140 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5177 u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u86 Z1535 86),(R (R (R Z6724 u40 40) u68 68) u104 104),(R u86 Z1535 86),(R u86 Z1535 86)⟩,(R (R Z2671 u20 20) u60 60),Z3903⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z5659 u96 96),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1886,(R (R Z6964 u40 40) u104 104),Z1886,Z1886⟩,(R u127 Z3153 127),(R Z4434 u91 91)⟩,⟨⟨Z695,(R Z5801 u106 106),Z695,Z695⟩,⟨Z2147,(R Z7163 u108 108),Z2147,Z2147⟩,Z3417,(R (R Z4801 u72 72) u87 87)⟩,⟨⟨Z1038,(R Z6196 u82 82),Z1038,Z1038⟩,⟨Z2388,(R Z7585 u116 116),Z2388,Z2388⟩,Z3670,(R (R Z5011 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5451 u87 87) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z6759 u68 68) u82 82) u108 108),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2767,(R Z4034 u72 72)⟩,⟨⟨(R u26 Z473 26),(R Z5713 u96 96),(R u26 Z473 26),(R u26 Z473 26)⟩,⟨Z1931,(R (R Z7018 u40 40) u104 104),Z1931,Z1931⟩,(R u122 Z3208 122),(R (R Z4526 u96 96) u106 106)⟩,⟨⟨Z719,(R Z5849 u106 106),Z719,Z719⟩,⟨Z2249,(R (R (R Z7241 u40 40) u82 82) u104 104),Z2249,Z2249⟩,Z3488,(R (R Z4851 u72 72) u96 96)⟩,⟨⟨Z1235,(R (R (R Z6266 u40 40) u83 83) u104 104),Z1235,Z1235⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7691,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3735,(R (R (R Z5039 u76 76) u106 106) u120 120)⟩⟩,⟨⟨⟨(R Z167 u20 20),(R (R Z5474 u87 87) u106 106),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R Z1763 u106 106),(R (R (R Z6841 u40 40) u68 68) u104 104),(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R (R Z2883 u24 24) u40 40),(R Z4100 u76 76)⟩,⟨⟨(R u15 Z531 15),(R (R Z5737 u96 96) u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1974 u104 104),(R Z7057 u83 83),(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u127 Z3255 127),(R Z4638 u120 120)⟩,⟨⟨(R u79 Z748 79),(R Z5988 u68 68),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2344,(R (R (R Z7276 u40 40) u82 82) u104 104),Z2344,Z2344⟩,Z3542,(R Z4909 u76 76)⟩,⟨⟨Z1355,Z6527,Z1355,Z1355⟩,⟨(R u113 Z2526 113),(R Z7743 u108 108),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3769,(R (R Z5099 u87 87) u120 120)⟩⟩,⟨⟨⟨(R Z272 u22 22),(R (R Z5503 u87 87) u120 120),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1822,(R (R Z6894 u40 40) u104 104),Z1822,Z1822⟩,(R u124 (R u122 Z3002 122) 124),Z4186⟩,⟨⟨(R u15 Z634 15),(R (R Z5771 u106 106) u120 120),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z2099,(R Z7125 u116 116),Z2099,Z2099⟩,Z3327,(R (R Z4742 u72 72) u76 76)⟩,⟨⟨(R u79 Z788 79),(R (R Z6075 u40 40) u104 104),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2361,(R (R (R Z7355 u40 40) u83 83) u104 104),Z2361,Z2361⟩,Z3632,(R (R Z4962 u76 76) u87 87)⟩,⟨⟨Z1495,(R (R Z6638 u40 40) u104 104),Z1495,Z1495⟩,⟨(R u49 Z2545 49),(R (R Z7788 u108 108) u116 116),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3830,(R Z5147 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5157,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u26 Z1501 26),(R (R (R Z6644 u40 40) u104 104) u116 116),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u113 Z2573 113),(R Z7810 u108 108),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3861⟩,⟨⟨(R u15 Z302 15),(R Z5616 u91 91),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1833,(R Z6906 u82 82),Z1833,Z1833⟩,Z3124,(R Z4331 u87 87)⟩,⟨⟨(R u79 Z659 79),(R Z5780 u120 120),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z2122,(R Z7134 u116 116),Z2122,Z2122⟩,Z3357,(R (R Z4747 u72 72) u76 76)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z6096,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2366,(R Z7418 u108 108),Z2366,Z2366⟩,Z3641,(R Z4993 u76 76)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5189,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6737 u68 68),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u113 Z2732 113),(R (R Z3973 u72 72) u76 76)⟩,⟨⟨(R u65 Z434 65),Z5671,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1897,(R (R Z6994 u40 40) u104 104),Z1897,Z1897⟩,(R u127 Z3165 127),Z4476⟩,⟨⟨Z704,(R Z5819 u106 106),Z704,Z704⟩,⟨Z2191,(R (R (R (R Z7181 u40 40) u82 82) u83 83) u104 104),Z2191,Z2191⟩,Z3437,(R (R Z4808 u72 72) u87 87)⟩,⟨⟨(R u88 (R u86 Z1104 86) 88),(R Z6211 u82 82),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨(R Z2397 u106 106),(R (R Z7605 u40 40) u104 104),(R Z2397 u106 106),(R Z2397 u106 106)⟩,Z3686,(R (R Z5018 u76 76) u120 120)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5458 u87 87) u96 96),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6807 u68 68),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u86 Z2797 86),(R (R Z4062 u76 76) u87 87)⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z5719 u96 96),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1942,(R Z7031 u116 116),Z1942,Z1942⟩,(R u122 Z3222 122),(R Z4550 u96 96)⟩,⟨⟨(R u15 Z728 15),Z5859,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2260,(R Z7251 u82 82),Z2260,Z2260⟩,Z3498,(R (R Z4858 u72 72) u96 96)⟩,⟨⟨(R (R Z1283 u90 90) u91 91),(R Z6288 u83 83),(R (R Z1283 u90 90) u91 91),(R (R Z1283 u90 90) u91 91)⟩,⟨(R Z2479 u40 40),(R (R Z7712 u40 40) u104 104),(R Z2479 u40 40),(R Z2479 u40 40)⟩,Z3749,(R Z5047 u76 76)⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z5487 u87 87),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1789,(R (R (R Z6849 u40 40) u68 68) u104 104),Z1789,Z1789⟩,(R u49 Z2929 49),(R Z4146 u96 96)⟩,⟨⟨Z580,(R Z5749 u96 96),Z580,Z580⟩,⟨(R Z2001 u40 40),(R Z7066 u83 83),(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R u63 Z3272 63),(R (R Z4662 u106 106) u120 120)⟩,⟨⟨Z758,(R (R Z6018 u68 68) u116 116),Z758,Z758⟩,⟨Z2350,(R (R Z7290 u82 82) u116 116),Z2350,Z2350⟩,Z3589,(R (R Z4914 u76 76) u106 106)⟩,⟨⟨(R Z1366 u28 28),Z6556,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u113 Z2532 113),(R (R (R Z7751 u40 40) u104 104) u116 116),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3799,Z5129⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5161,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u26 Z1507 26),Z6658,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u49 Z2597 49),(R (R (R (R Z7824 u40 40) u104 104) u108 108) u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3875⟩,⟨⟨(R u15 Z314 15),(R (R (R Z5635 u91 91) u106 106) u120 120),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R (R (R Z1866 u68 68) u104 104) u108 108),(R (R Z6914 u82 82) u116 116),(R (R (R Z1866 u68 68) u104 104) u108 108),(R (R (R Z1866 u68 68) u104 104) u108 108)⟩,(R u63 Z3128 63),(R Z4354 u87 87)⟩,⟨⟨Z688,(R Z5787 u120 120),Z688,Z688⟩,⟨(R Z2134 u106 106),Z7150,(R Z2134 u106 106),(R Z2134 u106 106)⟩,Z3378,(R (R Z4757 u72 72) u96 96)⟩,⟨⟨Z934,(R (R Z6141 u40 40) u104 104),Z934,Z934⟩,⟨Z2372,Z7444,Z2372,Z2372⟩,Z3649,(R (R Z5003 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5439 u87 87) u91 91),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1627 u24 24) u28 28),(R (R Z6743 u68 68) u108 108),(R (R Z1627 u24 24) u28 28),(R (R Z1627 u24 24) u28 28)⟩,(R u113 Z2744 113),(R (R Z3998 u72 72) u91 91)⟩,⟨⟨(R u65 Z446 65),(R Z5689 u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1919,Z6999,Z1919,Z1919⟩,Z3197,(R Z4502 u120 120)⟩,⟨⟨Z710,(R Z5839 u106 106),Z710,Z710⟩,⟨(R (R Z2236 u108 108) u123 123),(R (R (R Z7195 u40 40) u82 82) u104 104),(R (R Z2236 u108 108) u123 123),(R (R Z2236 u108 108) u123 123)⟩,Z3456,(R (R Z4828 u72 72) u91 91)⟩,⟨⟨(R u88 (R u86 Z1117 86) 88),(R Z6228 u82 82),(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z7614 u40 40) u104 104),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3703,(R Z5025 u76 76)⟩⟩,⟨⟨⟨Z146,(R (R Z5463 u87 87) u96 96),Z146,Z146⟩,⟨Z1735,(R (R Z6815 u68 68) u116 116),Z1735,Z1735⟩,(R u63 Z2811 63),(R Z4084 u76 76)⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),(R Z5724 u96 96),(R (R (R Z511 u76 76) u90 90) u106 106),(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨Z1955,(R Z7042 u82 82),Z1955,Z1955⟩,(R u63 Z3234 63),Z4585⟩,⟨⟨(R u15 Z741 15),(R Z5958 u68 68),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2303,(R (R Z7260 u82 82) u108 108),Z2303,Z2303⟩,Z3506,(R Z4867 u72 72)⟩,⟨⟨(R u26 Z1294 26),(R (R Z6423 u40 40) u104 104),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R u49 Z2509 49),(R (R Z7716 u40 40) u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3760,(R Z5090 u87 87)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R (R Z5491 u87 87) u106 106) u120 120),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1808,(R (R Z6869 u68 68) u108 108),Z1808,Z1808⟩,(R u122 (R u113 Z2943 113) 122),Z4158⟩,⟨⟨(R Z590 u28 28),(R Z5758 u120 120),(R Z590 u28 28),(R Z590 u28 28)⟩,⟨Z2022,(R (R Z7100 u40 40) u104 104),Z2022,Z2022⟩,Z3318,Z4706⟩,⟨⟨(R u15 Z762 15),(R Z6036 u82 82),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2354,(R (R (R Z7325 u40 40) u83 83) u104 104),Z2354,Z2354⟩,Z3614,(R (R Z4918 u76 76) u120 120)⟩,⟨⟨Z1467,(R (R Z6604 u40 40) u104 104),Z1467,Z1467⟩,⟨(R u113 Z2536 113),(R Z7759 u108 108),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3813,Z5137⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5173 u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1516,(R (R Z6714 u68 68) u82 82),Z1516,Z1516⟩,⟨(R u49 Z2610 49),(R Z7835 u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3881⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z5655 u96 96),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1871,(R (R (R Z6925 u40 40) u83 83) u104 104),Z1871,Z1871⟩,(R u63 Z3140 63),(R Z4367 u87 87)⟩,⟨⟨Z692,(R Z5797 u106 106),Z692,Z692⟩,⟨Z2140,(R Z7158 u108 108),Z2140,Z2140⟩,Z3395,(R Z4763 u72 72)⟩,⟨⟨(R Z941 u20 20),(R (R Z6172 u82 82) u83 83),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2378,(R (R Z7581 u40 40) u104 104),Z2378,Z2378⟩,Z3665,(R (R Z5007 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5447 u87 87) u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1631 u24 24) u28 28),(R (R Z6754 u68 68) u82 82),(R (R Z1631 u24 24) u28 28),(R (R Z1631 u24 24) u28 28)⟩,Z2756,(R Z4018 u72 72)⟩,⟨⟨(R u26 Z465 26),Z5704,(R u26 Z465 26),(R u26 Z465 26)⟩,⟨Z1924,Z7014,Z1924,Z1924⟩,Z3201,(R Z4520 u96 96)⟩,⟨⟨Z716,(R (R Z5844 u106 106) u120 120),Z716,Z716⟩,⟨Z2244,(R (R Z7222 u82 82) u108 108),Z2244,Z2244⟩,Z3464,(R (R Z4842 u72 72) u106 106)⟩,⟨⟨Z1142,(R Z6256 u83 83),Z1142,Z1142⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z7624 u108 108) u116 116),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3725,(R (R Z5036 u76 76) u106 106)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z5468 u87 87),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1751,(R (R Z6834 u68 68) u108 108),Z1751,Z1751⟩,(R u127 Z2846 127),(R Z4088 u76 76)⟩,⟨⟨(R u15 Z518 15),(R (R Z5733 u96 96) u106 106),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1967,(R (R Z7048 u82 82) u108 108),Z1967,Z1967⟩,(R u63 Z3241 63),Z4606⟩,⟨⟨(R u79 Z745 79),(R (R Z5968 u68 68) u83 83),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2326,(R (R (R (R Z7273 u40 40) u82 82) u104 104) u108 108),Z2326,Z2326⟩,Z3524,(R (R Z4885 u72 72) u106 106)⟩,⟨⟨(R (R (R u26 Z1310 26) u28 28) u58 58),(R (R Z6506 u40 40) u104 104),(R (R (R u26 Z1310 26) u28 28) u58 58),(R (R (R u26 Z1310 26) u28 28) u58 58)⟩,⟨(R u49 Z2517 49),(R (R Z7734 u40 40) u104 104),(R u49 Z2517 49),(R u49 Z2517 49)⟩,Z3764,(R (R Z5095 u87 87) u106 106)⟩⟩,⟨⟨⟨Z258,(R Z5499 u87 87),Z258,Z258⟩,⟨Z1817,(R Z6885 u83 83),Z1817,Z1817⟩,(R u113 Z2956 113),Z4170⟩,⟨⟨(R u15 Z622 15),(R Z5768 u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z2028 u104 104),Z7118,(R Z2028 u104 104),(R Z2028 u104 104)⟩,Z3324,(R (R (R Z4736 u72 72) u76 76) u87 87)⟩,⟨⟨(R u15 Z766 15),Z6064,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2358,(R (R (R Z7346 u40 40) u83 83) u104 104),Z2358,Z2358⟩,Z3618,(R (R Z4957 u76 76) u87 87)⟩,⟨⟨Z1478,(R (R (R Z6634 u40 40) u104 104) u108 108),Z1478,Z1478⟩,⟨Z2541,Z7764,Z2541,Z2541⟩,Z3826,(R (R Z5141 u96 96) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5183,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1536,(R Z6727 u68 68),Z1536,Z1536⟩,(R u49 Z2705 49),(R Z3915 u87 87)⟩,⟨⟨Z406,(R Z5662 u96 96),Z406,Z406⟩,⟨Z1892,(R Z6966 u108 108),Z1892,Z1892⟩,(R u127 Z3154 127),(R Z4446 u91 91)⟩,⟨⟨Z696,Z5807,Z696,Z696⟩,⟨Z2149,(R (R Z7164 u108 108) u116 116),Z2149,Z2149⟩,Z3418,(R (R (R Z4802 u72 72) u87 87) u96 96)⟩,⟨⟨(R Z1046 u22 22),(R Z6204 u82 82),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2389,Z7586,Z2389,Z2389⟩,Z3672,(R Z5012 u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5453 u87 87),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z6761 u68 68) u82 82) u116 116),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R Z2776 u22 22),(R (R Z4038 u72 72) u120 120)⟩,⟨⟨(R u26 Z475 26),(R (R Z5714 u96 96) u120 120),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1932,(R (R (R Z7019 u40 40) u104 104) u116 116),Z1932,Z1932⟩,(R u122 Z3209 122),(R (R Z4527 u96 96) u106 106)⟩,⟨⟨Z721,(R (R Z5851 u106 106) u120 120),Z721,Z721⟩,⟨Z2251,(R (R Z7243 u82 82) u108 108),Z2251,Z2251⟩,Z3489,(R (R (R Z4852 u72 72) u96 96) u106 106)⟩,⟨⟨(R u26 Z1236 26),(R (R (R Z6268 u40 40) u83 83) u104 104),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2454,(R Z7692 u108 108),Z2454,Z2454⟩,Z3739,(R (R Z5041 u76 76) u106 106)⟩⟩,⟨⟨⟨Z194,(R Z5476 u87 87),Z194,Z194⟩,⟨Z1765,(R Z6842 u68 68),Z1765,Z1765⟩,(R (R Z2884 u24 24) u40 40),(R Z4106 u76 76)⟩,⟨⟨(R u79 Z551 79),(R Z5738 u96 96),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1975,(R Z7058 u83 83),Z1975,Z1975⟩,(R (R u127 (R Z3263 u123 123) 127) u128 128),Z4646⟩,⟨⟨(R u79 Z749 79),(R Z5992 u68 68),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2345,(R (R Z7278 u82 82) u108 108),Z2345,Z2345⟩,Z3543,(R (R Z4910 u76 76) u96 96)⟩,⟨⟨Z1356,(R (R Z6542 u40 40) u104 104),Z1356,Z1356⟩,⟨(R u113 Z2527 113),Z7744,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3773,(R Z5101 u87 87)⟩⟩,⟨⟨⟨(R u86 Z281 86),(R Z5505 u87 87),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1826,Z6895,Z1826,Z1826⟩,(R u122 (R (R Z3016 u90 90) u106 106) 122),(R (R Z4318 u87 87) u91 91)⟩,⟨⟨(R u79 Z647 79),(R Z5773 u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z2104,Z7129,Z2104,Z2104⟩,Z3328,(R (R Z4743 u72 72) u76 76)⟩,⟨⟨Z811,(R (R Z6076 u40 40) u104 104),Z811,Z811⟩,⟨Z2362,(R (R Z7357 u83 83) u108 108),Z2362,Z2362⟩,Z3633,(R (R (R Z4963 u76 76) u87 87) u120 120)⟩,⟨⟨Z1496,(R (R Z6639 u40 40) u104 104),Z1496,Z1496⟩,⟨(R u49 Z2547 49),(R (R (R Z7798 u40 40) u104 104) u108 108),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3831,Z5148⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z5158 u106 106),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1503,(R (R Z6646 u40 40) u104 104),Z1503,Z1503⟩,⟨(R u122 (R u113 Z2575 113) 122),Z7813,(R u122 (R u113 Z2575 113) 122),(R u122 (R u113 Z2575 113) 122)⟩,Z3866⟩,⟨⟨(R u15 Z305 15),(R (R Z5618 u91 91) u106 106),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1834,(R Z6907 u82 82),Z1834,Z1834⟩,(R u63 Z3125 63),(R Z4334 u87 87)⟩,⟨⟨(R u79 Z660 79),Z5782,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z2130 u106 106),Z7135,(R Z2130 u106 106),(R Z2130 u106 106)⟩,Z3359,(R (R (R Z4748 u72 72) u76 76) u120 120)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z6118,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2367,(R (R Z7437 u40 40) u104 104),Z2367,Z2367⟩,Z3642,(R (R Z4995 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z5432 u87 87) u91 91) u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6738 u68 68),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u113 Z2738 113),(R (R Z3975 u72 72) u76 76)⟩,⟨⟨(R u65 Z437 65),(R Z5673 u106 106),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1899,(R Z6996 u108 108),Z1899,Z1899⟩,(R u127 Z3166 127),Z4478⟩,⟨⟨Z707,(R (R Z5820 u106 106) u120 120),Z707,Z707⟩,⟨Z2197,(R (R (R Z7183 u82 82) u83 83) u108 108),Z2197,Z2197⟩,Z3451,(R (R Z4809 u72 72) u87 87)⟩,⟨⟨(R u88 (R u86 Z1105 86) 88),(R Z6212 u82 82),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2398,(R Z7607 u108 108),Z2398,Z2398⟩,Z3688,(R Z5020 u76 76)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5459 u87 87) u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1712,(R Z6808 u68 68),Z1712,Z1712⟩,(R u86 Z2799 86),(R (R Z4077 u76 76) u96 96)⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),(R Z5720 u96 96),(R (R (R Z508 u76 76) u90 90) u106 106),(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨Z1943,Z7032,Z1943,Z1943⟩,(R Z3227 u128 128),(R Z4564 u106 106)⟩,⟨⟨(R u15 Z731 15),Z5865,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2264,(R (R Z7252 u82 82) u108 108),Z2264,Z2264⟩,Z3500,(R Z4863 u72 72)⟩,⟨⟨(R (R Z1285 u90 90) u91 91),(R (R Z6324 u40 40) u104 104),(R (R Z1285 u90 90) u91 91),(R (R Z1285 u90 90) u91 91)⟩,⟨(R (R (R Z2501 u104 104) u108 108) u128 128),(R (R (R Z7713 u40 40) u104 104) u108 108),(R (R (R Z2501 u104 104) u108 108) u128 128),(R (R (R Z2501 u104 104) u108 108) u128 128)⟩,Z3756,(R (R Z5051 u76 76) u120 120)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z5488 u87 87) u106 106),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1796,(R (R Z6851 u68 68) u108 108),Z1796,Z1796⟩,(R u49 Z2930 49),Z4153⟩,⟨⟨(R Z586 u28 28),(R (R Z5751 u96 96) u120 120),(R Z586 u28 28),(R Z586 u28 28)⟩,⟨(R Z2002 u40 40),Z7071,(R Z2002 u40 40),(R Z2002 u40 40)⟩,(R u63 Z3273 63),(R Z4670 u106 106)⟩,⟨⟨(R u15 Z759 15),(R Z6022 u68 68),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2351,(R Z7296 u83 83),Z2351,Z2351⟩,Z3593,(R Z4915 u76 76)⟩,⟨⟨Z1447,Z6564,Z1447,Z1447⟩,⟨(R u113 Z2533 113),(R (R Z7752 u40 40) u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3800,Z5130⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5162 u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1510,Z6668,Z1510,Z1510⟩,⟨(R u49 Z2598 49),(R (R (R Z7825 u40 40) u104 104) u108 108),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3878⟩,⟨⟨(R u15 Z317 15),(R (R Z5637 u91 91) u106 106),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R (R (R Z1868 u68 68) u108 108) u116 116),(R Z6919 u83 83),(R (R (R Z1868 u68 68) u108 108) u116 116),(R (R (R Z1868 u68 68) u108 108) u116 116)⟩,(R u63 Z3136 63),(R Z4355 u87 87)⟩,⟨⟨Z689,(R Z5789 u106 106),Z689,Z689⟩,⟨Z2135,(R (R (R Z7153 u40 40) u104 104) u108 108),Z2135,Z2135⟩,Z3380,(R Z4759 u72 72)⟩,⟨⟨Z935,(R (R Z6142 u40 40) u104 104),Z935,Z935⟩,⟨Z2373,Z7447,Z2373,Z2373⟩,Z3653,(R (R Z5004 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5442 u87 87) u91 91),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1628 u24 24) u28 28),(R (R Z6745 u68 68) u116 116),(R (R Z1628 u24 24) u28 28),(R (R Z1628 u24 24) u28 28)⟩,(R u113 Z2745 113),(R Z4002 u72 72)⟩,⟨⟨(R u65 Z449 65),(R (R Z5690 u106 106) u120 120),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1920,(R (R Z7009 u40 40) u104 104),Z1920,Z1920⟩,(R Z3198 u58 58),(R Z4517 u96 96)⟩,⟨⟨Z713,(R (R Z5840 u106 106) u120 120),Z713,Z713⟩,⟨(R (R Z2238 u108 108) u123 123),(R Z7216 u82 82),(R (R Z2238 u108 108) u123 123),(R (R Z2238 u108 108) u123 123)⟩,Z3458,(R (R (R Z4831 u72 72) u91 91) u106 106)⟩,⟨⟨(R u88 (R u86 Z1118 86) 88),(R Z6236 u83 83),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R (R Z7615 u40 40) u104 104) u116 116),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3708,(R (R Z5026 u76 76) u120 120)⟩⟩,⟨⟨⟨Z148,(R Z5464 u87 87),Z148,Z148⟩,⟨Z1736,(R Z6816 u68 68),Z1736,Z1736⟩,(R u63 Z2814 63),(R Z4085 u76 76)⟩,⟨⟨Z512,(R (R Z5725 u96 96) u106 106),Z512,Z512⟩,⟨Z1956,(R Z7043 u82 82),Z1956,Z1956⟩,(R u63 Z3235 63),Z4587⟩,⟨⟨(R u79 Z742 79),(R Z5960 u68 68),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2304,(R (R Z7262 u82 82) u116 116),Z2304,Z2304⟩,Z3517,(R (R Z4869 u72 72) u106 106)⟩,⟨⟨(R u26 Z1296 26),(R Z6432 u108 108),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u49 Z2510 49),(R Z7718 u108 108),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3761,(R (R Z5091 u87 87) u96 96)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z5493 u87 87) u106 106),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1812,(R (R (R Z6875 u68 68) u108 108) u116 116),Z1812,Z1812⟩,(R u122 (R u113 Z2946 113) 122),(R Z4161 u106 106)⟩,⟨⟨Z618,Z5760,Z618,Z618⟩,⟨(R Z2024 u104 104),(R Z7102 u108 108),(R Z2024 u104 104),(R Z2024 u104 104)⟩,Z3319,(R Z4710 u120 120)⟩,⟨⟨(R u15 Z763 15),(R Z6040 u83 83),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2355,(R (R Z7327 u83 83) u108 108),Z2355,Z2355⟩,Z3615,(R Z4920 u76 76)⟩,⟨⟨Z1469,Z6622,Z1469,Z1469⟩,⟨(R u113 Z2537 113),(R (R Z7760 u108 108) u116 116),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3816,(R Z5138 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5174 u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u26 Z1519 26),(R Z6718 u68 68),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2632 113),(R Z7844 u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3885⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z5656 u96 96) u106 106),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1873,(R Z6928 u83 83),Z1873,Z1873⟩,(R u127 Z3151 127),(R (R Z4426 u91 91) u96 96)⟩,⟨⟨Z693,(R Z5798 u106 106),Z693,Z693⟩,⟨Z2141,Z7159,Z2141,Z2141⟩,Z3397,(R Z4764 u72 72)⟩,⟨⟨Z1023,(R Z6184 u82 82),Z1023,Z1023⟩,⟨Z2383,(R Z7583 u108 108),Z2383,Z2383⟩,Z3666,(R (R Z5008 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5449 u87 87),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6755 u68 68) u82 82),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2764,(R (R Z4022 u72 72) u106 106)⟩,⟨⟨(R u26 Z471 26),(R Z5708 u96 96),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1929,(R (R Z7016 u40 40) u104 104),Z1929,Z1929⟩,(R Z3202 u58 58),(R Z4522 u96 96)⟩,⟨⟨Z717,(R Z5846 u106 106),Z717,Z717⟩,⟨Z2246,(R (R Z7224 u82 82) u116 116),Z2246,Z2246⟩,Z3465,(R Z4844 u72 72)⟩,⟨⟨(R Z1153 u24 24),(R Z6260 u83 83),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7630 u116 116),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3726,(R (R Z5037 u76 76) u106 106)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z5469 u87 87),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1759 u106 106),(R (R Z6836 u68 68) u116 116),(R Z1759 u106 106),(R Z1759 u106 106)⟩,(R u127 Z2849 127),(R (R Z4096 u76 76) u106 106)⟩,⟨⟨(R u15 Z519 15),(R (R Z5734 u96 96) u106 106),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1968,(R (R Z7050 u82 82) u116 116),Z1968,Z1968⟩,(R u63 Z3247 63),(R Z4610 u120 120)⟩,⟨⟨(R u79 Z746 79),(R Z5978 u68 68),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2342,(R (R (R Z7274 u40 40) u82 82) u104 104),Z2342,Z2342⟩,Z3525,(R (R (R Z4886 u72 72) u106 106) u120 120)⟩,⟨⟨(R (R (R u26 Z1311 26) u28 28) u58 58),(R (R Z6507 u40 40) u104 104),(R (R (R u26 Z1311 26) u28 28) u58 58),(R (R (R u26 Z1311 26) u28 28) u58 58)⟩,⟨(R u49 Z2524 49),(R Z7736 u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3765,(R Z5097 u87 87)⟩⟩,⟨⟨⟨Z262,(R (R Z5500 u87 87) u120 120),Z262,Z262⟩,⟨Z1818,Z6891,Z1818,Z1818⟩,(R u113 Z2958 113),Z4174⟩,⟨⟨(R u15 Z630 15),(R Z5769 u106 106),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z2083,(R (R Z7121 u40 40) u104 104),Z2083,Z2083⟩,Z3325,(R (R Z4739 u72 72) u76 76)⟩,⟨⟨(R u15 Z767 15),Z6070,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2359,(R (R Z7348 u83 83) u108 108),Z2359,Z2359⟩,Z3619,(R (R (R Z4959 u76 76) u87 87) u106 106)⟩,⟨⟨Z1480,(R (R (R Z6635 u40 40) u104 104) u108 108),Z1480,Z1480⟩,⟨(R u49 Z2542 49),(R Z7766 u116 116),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3827,(R Z5143 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5184 u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u86 Z1546 86),(R Z6729 u68 68),(R u86 Z1546 86),(R u86 Z1546 86)⟩,(R u49 Z2706 49),(R Z3931 u96 96)⟩,⟨⟨(R u1 Z414 1),(R Z5665 u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1893,(R Z6968 u116 116),Z1893,Z1893⟩,(R u127 Z3162 127),(R Z4454 u91 91)⟩,⟨⟨Z697,Z5810,Z697,Z697⟩,⟨Z2151,(R Z7165 u108 108),Z2151,Z2151⟩,Z3420,(R (R Z4803 u72 72) u87 87)⟩,⟨⟨(R Z1048 u22 22),(R (R (R Z6206 u40 40) u82 82) u104 104),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2390,(R (R Z7590 u40 40) u104 104),Z2390,Z2390⟩,Z3680,(R (R Z5014 u76 76) u106 106)⟩⟩,⟨⟨⟨Z88,(R (R Z5454 u87 87) u96 96),Z88,Z88⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6762 u68 68) u82 82),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R Z2778 u22 22),(R Z4046 u72 72)⟩,⟨⟨(R u26 Z478 26),(R Z5716 u96 96),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1933,(R (R Z7020 u40 40) u104 104),Z1933,Z1933⟩,(R u122 Z3210 122),(R Z4534 u96 96)⟩,⟨⟨Z722,Z5853,Z722,Z722⟩,⟨Z2253,(R (R Z7245 u82 82) u116 116),Z2253,Z2253⟩,Z3491,(R (R Z4853 u72 72) u96 96)⟩,⟨⟨(R u26 Z1238 26),(R Z6272 u83 83),(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨(R Z2476 u40 40),(R Z7694 u116 116),(R Z2476 u40 40),(R Z2476 u40 40)⟩,Z3742,(R Z5043 u76 76)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5478 u87 87) u120 120),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1770,(R (R Z6843 u68 68) u108 108),Z1770,Z1770⟩,Z2912,(R Z4130 u87 87)⟩,⟨⟨(R u79 Z556 79),(R Z5739 u96 96),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1976 u104 104),(R Z7060 u83 83),(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u63 Z3266 63),(R Z4652 u106 106)⟩,⟨⟨(R u79 Z750 79),(R (R (R Z6002 u40 40) u68 68) u104 104),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2347,(R (R Z7283 u82 82) u108 108),Z2347,Z2347⟩,Z3566,(R Z4911 u76 76)⟩,⟨⟨Z1361,(R (R Z6543 u40 40) u104 104),Z1361,Z1361⟩,⟨(R u113 Z2528 113),Z7746,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3774,(R Z5118 u91 91)⟩⟩,⟨⟨⟨(R u86 Z290 86),(R (R Z5507 u87 87) u120 120),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1827,(R Z6896 u108 108),Z1827,Z1827⟩,(R u63 Z3030 63),(R Z4322 u87 87)⟩,⟨⟨(R u79 Z648 79),Z5775,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z2105,Z7131,Z2105,Z2105⟩,Z3351,(R (R (R Z4744 u72 72) u76 76) u106 106)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z6080,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2363,(R Z7360 u83 83),Z2363,Z2363⟩,Z3635,(R (R Z4965 u76 76) u87 87)⟩,⟨⟨Z1497,(R (R Z6640 u40 40) u104 104),Z1497,Z1497⟩,⟨(R u49 Z2548 49),(R (R Z7799 u40 40) u104 104),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3832,(R Z5150 u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17485 ok17485)
