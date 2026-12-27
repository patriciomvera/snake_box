import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s37195 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326217) (lf 108863060230186) (lf 57349)) (node (lf 319523) (lf 864786796906020910) (lf 319523) (lf 319523)) (node (lf 119310502125705) (lf 136347495596056) (lf 119310502125705) (lf 119310502125705)) (node (lf 7449944167) (lf 103363220307976) (lf 7449944167) (lf 7449944167))) (node (node (lf 40133315338245) (lf 3547567) (lf 134153975529546) (lf 40133315338245)) (node (lf 1360147563759878158) (lf 1080966176089964602) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 113813078204559) (lf 1008923970718318636) (lf 113813078204559) (lf 113813078204559)) (node (lf 13429720636300764741676) (lf 97865930522636) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 11745222791) (lf 3178861) (lf 8117540277710028996676) (lf 11745222791)) (node (lf 1098981675319574692) (lf 123151745450051) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 972895731106496662) (lf 1080962874132299828) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 16712114419) (lf 115458653700116) (lf 16712114419) (lf 16712114419))) (node (node (lf 10330573015638421454868) (lf 1080953530431176720) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 565315) (lf 9150593946049359642640) (lf 565315) (lf 565315)) (node (lf 15101305051) (lf 8855446071655795523656) (lf 15101305051) (lf 15101305051)) (node (lf 16846332093) (lf 8117414159328276348964) (lf 16846332093) (lf 16846332093)))) (node (node (node (lf 1335431) (lf 3473689) (lf 1458226) (lf 1335431)) (node (lf 1368103) (lf 1008901984982138926) (lf 1368103) (lf 1368103)) (node (lf 120410416455883) (lf 1008901980485435436) (lf 120410416455883) (lf 120410416455883)) (node (lf 1908841) (lf 108860778528776) (lf 1908841) (lf 1908841))) (node (node (lf 1812045835) (lf 3244363) (lf 127558113624156) (lf 1812045835)) (node (lf 16174669969) (lf 963875884313002048) (lf 16174669969) (lf 16174669969)) (node (lf 102158438020456222074355730) (lf 837765193840148526) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16175194343) (lf 8560136003903971360780) (lf 16175194343) (lf 16175194343))) (node (node (lf 10805715081) (lf 3342709) (lf 8560262136579375169606) (lf 10805715081)) (node (lf 100617260679318) (lf 1117015865977405536) (lf 100617260679318) (lf 100617260679318)) (node (lf 66526963769429) (lf 864793388674187322) (lf 66526963769429) (lf 66526963769429)) (node (lf 7986667575) (lf 9002893894868871446548) (lf 7986667575) (lf 7986667575))) (node (node (lf 14698373275) (lf 112163272884248) (lf 14698373275) (lf 14698373275)) (node (lf 125907840344261) (lf 810743593928343576) (lf 125907840344261) (lf 125907840344261)) (node (lf 123709823844512) (lf 1008919572671791182) (lf 123709823844512) (lf 123709823844512)) (node (lf 1153058959936684220) (lf 118758262374436) (lf 1153058959936684220) (lf 1153058959936684220)))) (node (node (node (lf 2483200005) (lf 3211559) (lf 127555295051826) (lf 2483200005)) (node (lf 1908873) (lf 1080962877555081268) (lf 1908873) (lf 1908873)) (node (lf 59929625469003) (lf 100061195714604) (lf 59929625469003) (lf 59929625469003)) (node (lf 16175145189) (lf 9003056017858387312648) (lf 16175145189) (lf 16175145189))) (node (node (lf 13624500363) (lf 3359063) (lf 8707773033276978577468) (lf 13624500363)) (node (lf 133603213615283) (lf 981894683016511560) (lf 133603213615283) (lf 133603213615283)) (node (lf 51132995624981) (lf 819754093865517108) (lf 51132995624981) (lf 51132995624981)) (node (lf 1657395039200706664) (lf 118756651761676) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 14161436819) (lf 10939293740) (lf 118761349382226) (lf 14161436819)) (node (lf 103916399583387) (lf 918813493921415184) (lf 103916399583387) (lf 103916399583387)) (node (lf 136354006221000) (lf 7896125303430559924288) (lf 136354006221000) (lf 136354006221000)) (node (lf 70926621024345) (lf 9002956945263654748180) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 990879889287708812) (lf 107214463729708) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 98531217821732469624815622) (lf 1008906378532012056) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925351) (lf 9150593984532266614870) (lf 1925351) (lf 1925351)) (node (lf 140754267586798) (lf 93469628776486) (lf 140754267586798) (lf 140754267586798)))) (node (node (node (lf 2617319431) (lf 3195187) (lf 1605700) (lf 2617319431)) (node (lf 8633913991695749628042) (lf 1080971125167358006) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 130305886822541) (lf 1116998268757737516) (lf 130305886822541) (lf 130305886822541)) (node (lf 16846266603) (lf 8117306059743079727116) (lf 16846266603) (lf 16846266603))) (node (node (lf 112709673787525) (lf 3408225) (lf 8560181070686570725444) (lf 112709673787525)) (node (lf 64324987412501) (lf 113262784577614) (lf 64324987412501) (lf 64324987412501)) (node (lf 102762974726248130400518164) (lf 7600959377255090946100) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16443662547) (lf 6936714443421567451156) (lf 16443662547) (lf 16443662547))) (node (node (lf 1677910023) (lf 864780748316999696) (lf 8707836095766389784658) (lf 1677910023)) (node (lf 12685107381) (lf 7527136352371890192400) (lf 12685107381) (lf 12685107381)) (node (lf 138003407855819) (lf 9150666030031676768320) (lf 138003407855819) (lf 138003407855819)) (node (lf 1153058410180968664) (lf 97867541135396) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 87971266216078) (lf 13086916652) (lf 87971266216078) (lf 87971266216078)) (node (lf 1646665) (lf 1008916274136809496) (lf 1646665) (lf 1646665)) (node (lf 7315693637) (lf 8707529810309797806088) (lf 7315693637) (lf 7315693637)) (node (lf 17248821441) (lf 97867943788586) (lf 17248821441) (lf 17248821441))))) (node (node (node (node (lf 548869) (lf 3293453) (lf 8117477213021594533930) (lf 548869)) (node (lf 1368227) (lf 918829992434565166) (lf 1368227) (lf 1368227)) (node (lf 128107668906121) (lf 1008926169741606936) (lf 128107668906121) (lf 128107668906121)) (node (lf 7986798631) (lf 115457848393736) (lf 7986798631) (lf 7986798631))) (node (node (lf 9740205143286557491204) (lf 3260741) (lf 1900648) (lf 9740205143286557491204)) (node (lf 11745452175) (lf 900825489529700416) (lf 11745452175) (lf 11745452175)) (node (lf 130855776895118) (lf 1080987063388209196) (lf 130855776895118) (lf 130855776895118)) (node (lf 15906726093) (lf 1146892) (lf 15906726093) (lf 15906726093))) (node (node (lf 1187857) (lf 3342701) (lf 8707854102468317904964) (lf 1187857)) (node (lf 1098981675319459988) (lf 136350381572180) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1777753) (lf 9150566944242804670516) (lf 1777753) (lf 1777753)) (node (lf 16712114357) (lf 129752305074196) (lf 16712114357) (lf 16712114357))) (node (node (lf 1269787) (lf 10939105304) (lf 1269787) (lf 1269787)) (node (lf 1614019) (lf 100059182366744) (lf 1614019) (lf 1614019)) (node (lf 15101305037) (lf 9150512914241415659596) (lf 15101305037) (lf 15101305037)) (node (lf 17248985325) (lf 107763145932836) (lf 17248985325) (lf 17248985325)))) (node (node (node (lf 1597579) (lf 3408159) (lf 134152364916786) (lf 1597579)) (node (lf 11745419399) (lf 1116999921649516590) (lf 11745419399) (lf 11745419399)) (node (lf 120410282221707) (lf 864790088797028396) (lf 120410282221707) (lf 120410282221707)) (node (lf 66528037642313) (lf 111059801817096) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 5033287691) (lf 3408207) (lf 134155988795496) (lf 5033287691)) (node (lf 16174817425) (lf 1008911880586788928) (lf 16174817425) (lf 16174817425)) (node (lf 133605361344659) (lf 900815588623450158) (lf 133605361344659) (lf 133605361344659)) (node (lf 16040911055) (lf 7748515293456293724172) (lf 16040911055) (lf 16040911055))) (node (node (lf 3422724115) (lf 3449251) (lf 118760812511306) (lf 3422724115)) (node (lf 1107986125593821334) (lf 837748699420622864) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 66526426865689) (lf 8855337977568157040698) (lf 66526426865689) (lf 66526426865689)) (node (lf 16712130743) (lf 8560199058696801173524) (lf 16712130743) (lf 16712130743))) (node (node (lf 12684845197) (lf 117658683621400) (lf 12684845197) (lf 12684845197)) (node (lf 1026932878649893058) (lf 837768490630152216) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 843877) (lf 8265123242996786741326) (lf 843877) (lf 843877)) (node (lf 1056887) (lf 134151425392676) (lf 1056887) (lf 1056887)))) (node (node (node (lf 10000343173) (lf 3162411) (lf 9003056040948131495986) (lf 10000343173)) (node (lf 58827026571307) (lf 837769597188259894) (lf 58827026571307) (lf 58827026571307)) (node (lf 51132458639373) (lf 102260219002924) (lf 51132458639373) (lf 51132458639373)) (node (lf 136905372803273) (lf 81373255860236) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 42332338626571) (lf 3490135) (lf 127555966140476) (lf 42332338626571)) (node (lf 133603213598867) (lf 927853684363739212) (lf 133603213598867) (lf 133603213598867)) (node (lf 51133264076869) (lf 8264979113515059462196) (lf 51133264076869) (lf 51133264076869)) (node (lf 16175177961) (lf 134149814779916) (lf 16175177961) (lf 16175177961))) (node (node (lf 46730922074117) (lf 119859854393379) (lf 134154512400466) (lf 46730922074117)) (node (lf 1126003273486450858) (lf 6641611572038928285712) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 51133398278219) (lf 927847081992372288) (lf 51133398278219) (lf 51133398278219)) (node (lf 136905775554793) (lf 9003001981259928535060) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 990895282853150860) (lf 105564055535660) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 113812943986823) (lf 1080966172666970136) (lf 113812943986823) (lf 113812943986823)) (node (lf 1990891) (lf 6051162634893771505672) (lf 1990891) (lf 1990891)) (node (lf 8658034753) (lf 1359910) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 9597689991) (lf 3506487) (lf 127556503011396) (lf 9597689991)) (node (lf 33538124898317) (lf 900827140340645946) (lf 33538124898317) (lf 33538124898317)) (node (lf 1062962225558880396) (lf 1008916274136809516) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16040943787) (lf 91268860657676) (lf 16040943787) (lf 16040943787))) (node (node (lf 1171471) (lf 3514795) (lf 8707773037675025088580) (lf 1171471)) (node (lf 64324987297813) (lf 1008919572671741987) (lf 64324987297813) (lf 64324987297813)) (node (lf 12618104419557713788950) (lf 918833285667848244) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 16846315731) (lf 9002749779680795328532) (lf 16846315731) (lf 16846315731))) (node (node (lf 5838921751) (lf 927831143100301328) (lf 9003074072938827055186) (lf 5838921751)) (node (lf 1581245) (lf 8855301925681393827856) (lf 1581245) (lf 1581245)) (node (lf 1126020867820241050) (lf 8043699260418551283784) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 8255135803) (lf 103365099356196) (lf 8255135803) (lf 8255135803))) (node (node (lf 6509830169) (lf 119859854393388) (lf 6509830169) (lf 6509830169)) (node (lf 57730333745223) (lf 112155823800344) (lf 57730333745223) (lf 57730333745223)) (node (lf 6778560549) (lf 7969732104954111623176) (lf 6778560549) (lf 6778560549)) (node (lf 3219847) (lf 1392682) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457297) (lf 127554758180906) (lf 77978150488493595035746308)) (node (lf 10773132750418740527108) (lf 95663149137955) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8560262138234951729288) (lf 1117024657037197336) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638257863) (lf 7231970428395444469768) (lf 15638257863) (lf 15638257863))) (node (node (lf 110510650499207) (lf 3211591) (lf 120960372670546) (lf 110510650499207)) (node (lf 16040452239) (lf 918839882200670272) (lf 16040452239) (lf 16040452239)) (node (lf 50033618231379) (lf 7379508373079091216430) (lf 50033618231379) (lf 50033618231379)) (node (lf 1080994218402152652) (lf 127552744914956) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 1224988445433233416) (lf 3457393) (lf 9003074065242245660740) (lf 1224988445433233416)) (node (lf 1396146124410372118) (lf 1080981571400237142) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 48934106603545) (lf 837769591886659638) (lf 48934106603545) (lf 48934106603545)) (node (lf 2023543) (lf 9002857866071852417044) (lf 2023543) (lf 2023543))) (node (node (lf 1269907) (lf 107214061027352) (lf 1269907) (lf 1269907)) (node (lf 1613893) (lf 112155286667288) (lf 1613893) (lf 1613893)) (node (lf 1843297) (lf 1080976068271833164) (lf 1843297) (lf 1843297)) (node (lf 17248919741) (lf 8560172045895129923620) (lf 17248919741) (lf 17248919741)))) (node (node (node (lf 1089541) (lf 3522847) (lf 107764085456946) (lf 1089541)) (node (lf 15503515783) (lf 900827139937992756) (lf 15503515783) (lf 15503515783)) (node (lf 8043708269824413548682) (lf 98961684070444) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13282196226605860044872) (lf 118756383326216) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 9597722763) (lf 3539279) (lf 7969876248729490063420) (lf 9597722763)) (node (lf 63225610018867) (lf 1116998271643877440) (lf 63225610018867) (lf 63225610018867)) (node (lf 1089990970752647314) (lf 963865983540953134) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1974385) (lf 9002893890470824935436) (lf 1974385) (lf 1974385))) (node (node (lf 10134659219) (lf 3219847) (lf 134153975529546) (lf 10134659219)) (node (lf 67624059232307) (lf 981863889643962384) (lf 67624059232307) (lf 67624059232307)) (node (lf 66526426767385) (lf 1080966172667183162) (lf 66526426767385) (lf 66526426767385)) (node (lf 16577781943) (lf 120956211920916) (lf 16577781943) (lf 16577781943))) (node (node (lf 14832378005) (lf 123151745310744) (lf 14832378005) (lf 14832378005)) (node (lf 1026932878448541828) (lf 927840484519739416) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 942183) (lf 1080981565829988436) (lf 942183) (lf 942183)) (node (lf 974959) (lf 8560262117887677497380) (lf 974959) (lf 974959)))) (node (node (node (lf 11074117765) (lf 3375405) (lf 1540156) (lf 11074117765)) (node (lf 102816082649227) (lf 900827140072210486) (lf 102816082649227) (lf 102816082649227)) (node (lf 121509793849541) (lf 900825483422728236) (lf 121509793849541) (lf 121509793849541)) (node (lf 9150666052579048063176) (lf 6125057699778824273932) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 81000834017446539126980612) (lf 3473755) (lf 8117540273311982485564) (lf 81000834017446539126980612)) (node (lf 8929061900174174208146) (lf 963882483530252364) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 48933972254741) (lf 7600923348458071916596) (lf 48933972254741) (lf 48933972254741)) (node (lf 1990771) (lf 8560262104693537964044) (lf 1990771) (lf 1990771))) (node (node (lf 83418980840614172431630340) (lf 107212047745040) (lf 134154915053656) (lf 83418980840614172431630340)) (node (lf 35738222026805) (lf 7379508356586416799760) (lf 35738222026805) (lf 35738222026805)) (node (lf 67626072694811) (lf 8855365002464456196160) (lf 67626072694811) (lf 67626072694811)) (node (lf 141303956283609) (lf 6936741473815424745508) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 188431) (lf 109964249595948) (lf 188431) (lf 188431)) (node (lf 118211393151111) (lf 105558753935384) (lf 118211393151111) (lf 118211393151111)) (node (lf 1990819) (lf 7969624018563054534664) (lf 1990819) (lf 1990819)) (node (lf 2105593) (lf 7969840207837843128358) (lf 2105593) (lf 2105593)))) (node (node (node (lf 13355835527) (lf 3277117) (lf 115462009143366) (lf 13355835527)) (node (lf 59927477723173) (lf 927848738104918074) (lf 59927477723173) (lf 59927477723173)) (node (lf 1695823) (lf 1008918473160097836) (lf 1695823) (lf 1695823)) (node (lf 9224444023324234301610) (lf 93467883945996) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5301739535) (lf 3228003) (lf 120959433146436) (lf 5301739535)) (node (lf 99517816152213) (lf 1080977171206242382) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311441748119) (lf 8855355988668131672116) (lf 119311441748119) (lf 119311441748119)) (node (lf 2007157) (lf 97866467393556) (lf 2007157) (lf 2007157))) (node (node (lf 14429642887) (lf 963859940119330832) (lf 9003074076237361938520) (lf 14429642887)) (node (lf 175930450911292) (lf 918813494458548240) (lf 175930450911292) (lf 175930450911292)) (node (lf 53332555817045) (lf 927851480038883400) (lf 53332555817045) (lf 53332555817045)) (node (lf 2056379) (lf 115459727441956) (lf 2056379) (lf 2056379))) (node (node (lf 1319057) (lf 131954482479148) (lf 1319057) (lf 1319057)) (node (lf 48933166948361) (lf 1080976068271767576) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638241445) (lf 7231889363602151653384) (lf 15638241445) (lf 15638241445)) (node (lf 3326211) (lf 7231970447087142141994) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1335429) (lf 3293461) (lf 8707836073776157229098) (lf 1335429)) (node (lf 88255274414894044026257412) (lf 963865988708352046) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 50033081294923) (lf 918829986595848236) (lf 50033081294923) (lf 50033081294923)) (node (lf 16577781959) (lf 7305793433487435923464) (lf 16577781959) (lf 16577781959))) (node (node (lf 13490069641) (lf 3342663) (lf 120960775323736) (lf 13490069641)) (node (lf 1581231) (lf 927847081589628992) (lf 1581231) (lf 1581231)) (node (lf 102158438020456222141603906) (lf 7896017207143898185774) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7584211023) (lf 7453331359479384997900) (lf 7584211023) (lf 7584211023))) (node (node (lf 9731956877) (lf 3178869) (lf 120959567364166) (lf 9731956877)) (node (lf 100617327796375) (lf 1080983770423492698) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526426882121) (lf 8265069186607118663734) (lf 66526426882121) (lf 66526426882121)) (node (lf 7986896983) (lf 7969876226739257507860) (lf 7986896983) (lf 7986896983))) (node (node (lf 12550627475) (lf 105564055535640) (lf 12550627475) (lf 12550627475)) (node (lf 97926681115943860034904130) (lf 119852807585816) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1585337444088905760) (lf 8855446073854818779212) (lf 1585337444088905760) (lf 1585337444088905760)) (node (lf 16443482301) (lf 8560181053094384680996) (lf 16443482301) (lf 16443482301)))) (node (node (node (lf 4630585349) (lf 3260709) (lf 111062620389426) (lf 4630585349)) (node (lf 1908903) (lf 981883685752750132) (lf 1908903) (lf 1908903)) (node (lf 1679437) (lf 1080962874132037676) (lf 1679437) (lf 1679437)) (node (lf 136904835915977) (lf 134149546344456) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 11476787339) (lf 3293523) (lf 9002902924058358759484) (lf 11476787339)) (node (lf 102816619602099) (lf 927851487487967304) (lf 102816619602099) (lf 102816619602099)) (node (lf 64327403610195) (lf 1116988373153251374) (lf 64327403610195) (lf 64327403610195)) (node (lf 13577380161132323242088) (lf 8117477196528920117260) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 12013723795) (lf 3408255) (lf 8707854105766852788298) (lf 12013723795)) (node (lf 11585104750433446215706) (lf 783705503087034384) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 136903762043081) (lf 900825484228100160) (lf 136903762043081) (lf 136903762043081)) (node (lf 66528440393833) (lf 7969939277134040809492) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14832279693) (lf 95668450738220) (lf 14832279693) (lf 14832279693)) (node (lf 47834057990151) (lf 1080962874132037656) (lf 47834057990151) (lf 47834057990151)) (node (lf 1925349) (lf 1080987063388209236) (lf 1925349) (lf 1925349)) (node (lf 2105583) (lf 8707908128071660404772) (lf 2105583) (lf 2105583)))) (node (node (node (lf 13221798021) (lf 3440943) (lf 129754989428796) (lf 13221798021)) (node (lf 837765199679471754) (lf 107214598209590) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 121509793849485) (lf 963875879145439276) (lf 121509793849485) (lf 121509793849485)) (node (lf 7315742795) (lf 7231862344203410636812) (lf 7315742795) (lf 7315742795))) (node (node (lf 9731940491) (lf 3293533) (lf 7453376426261984362564) (lf 9731940491)) (node (lf 33538661834773) (lf 1008918479804039244) (lf 33538661834773) (lf 33538661834773)) (node (lf 64327672045589) (lf 8265006135112823734324) (lf 64327672045589) (lf 64327672045589)) (node (lf 7986896947) (lf 8707908114877520871436) (lf 7986896947) (lf 7986896947))) (node (node (lf 12147925125) (lf 878300893047848976) (lf 129757942218856) (lf 12147925125)) (node (lf 1423171021246464044) (lf 8264952072126085890064) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 138003542139091) (lf 1080969471202066496) (lf 138003542139091) (lf 138003542139091)) (node (lf 1153058410315284712) (lf 8117333094534983532580) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1319055) (lf 112163272884268) (lf 1319055) (lf 1319055)) (node (lf 7896134315035445444742) (lf 1116998268757737496) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7852597349) (lf 81372987424776) (lf 7852597349) (lf 7852597349)) (node (lf 17249018097) (lf 127554489745446) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 7305658333200028598407) (lf 3440961) (lf 1654858) (lf 7305658333200028598407)) (node (lf 1433647) (lf 963877535123947578) (lf 1433647) (lf 1433647)) (node (lf 1504245711217672206) (lf 117653516222508) (lf 1504245711217672206) (lf 1504245711217672206)) (node (lf 13429734148749317144652) (lf 93467883945996) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 11745239183) (lf 3178857) (lf 7969939303522319876164) (lf 11745239183)) (node (lf 134702859460773) (lf 119857706909780) (lf 134702859460773) (lf 134702859460773)) (node (lf 135804116164807) (lf 9150512901047276126260) (lf 135804116164807) (lf 135804116164807)) (node (lf 13724918087124272185396) (lf 9002812830075578630164) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 48929945346057) (lf 1008885487810928656) (lf 48929945346057) (lf 48929945346057)) (node (lf 12953559201) (lf 1116971880478834704) (lf 12953559201) (lf 12953559201)) (node (lf 1567305453124927572) (lf 1080973869248577608) (lf 1567305453124927572) (lf 1567305453124927572)) (node (lf 16846250171) (lf 129753378816036) (lf 16846250171) (lf 16846250171))) (node (node (lf 15100813457) (lf 878300895061114926) (lf 15100813457) (lf 15100813457)) (node (lf 119310502125765) (lf 1117005965339246616) (lf 119310502125765) (lf 119310502125765)) (node (lf 16443547845) (lf 8560054936911655288840) (lf 16443547845) (lf 16443547845)) (node (lf 3178761) (lf 8117414162626811232298) (lf 3178761) (lf 3178761)))))) (node (node (node (node (node (lf 90117) (lf 3178765) (lf 8560181056392919564330) (lf 90117)) (node (lf 352291) (lf 878307492130979886) (lf 352291) (lf 352291)) (node (lf 128107668906181) (lf 1008923970718318616) (lf 128107668906181) (lf 128107668906181)) (node (lf 7986815079) (lf 107761266884616) (lf 7986815079) (lf 7986815079))) (node (node (lf 40133852274697) (lf 3178821) (lf 1720402) (lf 40133852274697)) (node (lf 1360147563759845390) (lf 1080971125435793466) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 131405532717199) (lf 1080981565829988396) (lf 131405532717199) (lf 131405532717199)) (node (lf 13429734148748914294828) (lf 97865930522636) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 13892706439) (lf 3195245) (lf 8560262135479863541828) (lf 13892706439)) (node (lf 1098981675319574676) (lf 123158389325908) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1108004270019068054) (lf 1116991671688134708) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 136905641320629) (lf 118757188632596) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10330573011789929414664) (lf 1080971122617221136) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 581699) (lf 9150666003643397701648) (lf 581699) (lf 581699)) (node (lf 14832853197) (lf 9150593976835685220424) (lf 14832853197) (lf 14832853197)) (node (lf 16846266589) (lf 8560136017098110894116) (lf 16846266589) (lf 16846266589)))) (node (node (node (lf 1597575) (lf 3490073) (lf 120958225186866) (lf 1597575)) (node (lf 10847144907794593103878) (lf 1008913530592428078) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 129206509478091) (lf 1116988373152940076) (lf 129206509478091) (lf 129206509478091)) (node (lf 66528037642343) (lf 7969885227341442498568) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 2885787659) (lf 3342667) (lf 129757136912476) (lf 2885787659)) (node (lf 1581201) (lf 963877535526600768) (lf 1581201) (lf 1581201)) (node (lf 133605361377491) (lf 7527136368864564609070) (lf 133605361377491) (lf 133605361377491)) (node (lf 16175194319) (lf 8707709956493916209164) (lf 16175194319) (lf 16175194319))) (node (node (lf 720655664502898824) (lf 3252619) (lf 8707908146763358076998) (lf 720655664502898824)) (node (lf 135252212596902) (lf 1117024662070427760) (lf 135252212596902) (lf 135252212596902)) (node (lf 53332287332377) (lf 8043645209526441345082) (lf 53332287332377) (lf 53332287332377)) (node (lf 16712130803) (lf 108861583835156) (lf 16712130803) (lf 16712130803))) (node (node (lf 10403094669) (lf 113262784528408) (lf 10403094669) (lf 10403094669)) (node (lf 112713432342661) (lf 95663149137944) (lf 112713432342661) (lf 112713432342661)) (node (lf 1153045214430691488) (lf 1080977167783460942) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 1153058959399813308) (lf 120957285662756) (lf 1153058959399813308) (lf 1153058959399813308)))) (node (node (node (lf 4630683653) (lf 3227943) (lf 129754318340146) (lf 4630683653)) (node (lf 127554490237064) (lf 1080971125033140276) (lf 127554490237064) (lf 127554490237064)) (node (lf 51132458688525) (lf 963870381587218476) (lf 51132458688525) (lf 51132458688525)) (node (lf 136904835899593) (lf 6051198665889813790732) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 7453250302387237781643) (lf 3408215) (lf 115461338054716) (lf 7453250302387237781643)) (node (lf 133602810945683) (lf 1008916280780783688) (lf 133602810945683) (lf 133602810945683)) (node (lf 64327135158341) (lf 8264961099116549947444) (lf 64327135158341) (lf 64327135158341)) (node (lf 132507192107241) (lf 120955675049996) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 7748434236364146507923) (lf 107215269134371) (lf 120960372670546) (lf 7748434236364146507923)) (node (lf 138001394393259) (lf 927820693310373904) (lf 138001394393259) (lf 138001394393259)) (node (lf 1117015867454570696) (lf 8265060184905422045248) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 13872528070710259515496) (lf 8117540251321749930004) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 990895282853200020) (lf 100066497314860) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 98531217821735768159698950) (lf 918836583665713176) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1990887) (lf 9150593986731289870426) (lf 1990887) (lf 1990887)) (node (lf 2105473) (lf 7969759143044550311974) (lf 2105473) (lf 2105473)))) (node (node (node (lf 4764803079) (lf 3227955) (lf 115461874925636) (lf 4764803079)) (node (lf 33538124898341) (lf 864793393975787578) (lf 33538124898341) (lf 33538124898341)) (node (lf 130306960629901) (lf 918844280247222316) (lf 130306960629901) (lf 130306960629901)) (node (lf 15906726091) (lf 8560027917512914272268) (lf 15906726091) (lf 15906726091))) (node (node (lf 13758505101) (lf 3440993) (lf 111063828348996) (lf 13758505101)) (node (lf 33538661720085) (lf 963883583041880142) (lf 33538661720085) (lf 33538661720085)) (node (lf 1761367) (lf 8265042163909842763828) (lf 1761367) (lf 1761367)) (node (lf 16443662515) (lf 7231862348601457147924) (lf 16443662515) (lf 16443662515))) (node (node (lf 3691192343) (lf 878307490117713936) (lf 9002984000946279481426) (lf 3691192343)) (node (lf 1548475) (lf 864770298930003984) (lf 1548475) (lf 1548475)) (node (lf 138003407855771) (lf 7600977402648716738632) (lf 138003407855771) (lf 138003407855771)) (node (lf 2056315) (lf 7969795170742057713700) (lf 2056315) (lf 2056315))) (node (node (lf 1318945) (lf 117658683621420) (lf 1318945) (lf 1318945)) (node (lf 48933166964805) (lf 1080973869248479256) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315693605) (lf 90169080578056) (lf 7315693605) (lf 7315693605)) (node (lf 3162371) (lf 103365502009386) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 90119) (lf 3326221) (lf 115460130095146) (lf 90119)) (node (lf 1400995) (lf 918841538044854318) (lf 1400995) (lf 1400995)) (node (lf 1044953874296258756) (lf 1080983764853276696) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 6912794663) (lf 127552476479496) (lf 6912794663) (lf 6912794663))) (node (node (lf 9740205143287027277830) (lf 3293509) (lf 1933420) (lf 9740205143287027277830)) (node (lf 16040452267) (lf 900827140743299136) (lf 16040452267) (lf 16040452267)) (node (lf 130855776862350) (lf 1117015860944044076) (lf 130855776862350) (lf 130855776862350)) (node (lf 16175177957) (lf 115458116829196) (lf 16175177957) (lf 16175177957))) (node (node (lf 9346855575561) (lf 3285391) (lf 9003002007648207601732) (lf 9346855575561)) (node (lf 30239992635415) (lf 136352529055828) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332287348821) (lf 8855446060660679245876) (lf 53332287348821) (lf 53332287348821)) (node (lf 136905641205941) (lf 134150351650836) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 3959644179) (lf 4496654360) (lf 3959644179) (lf 3959644179)) (node (lf 1630403) (lf 102258474057752) (lf 1630403) (lf 1630403)) (node (lf 15101305037) (lf 963882476215369804) (lf 15101305037) (lf 15101305037)) (node (lf 17248985309) (lf 7748515306650433257508) (lf 17248985309) (lf 17248985309)))) (node (node (node (lf 1335443) (lf 3440927) (lf 103366038880306) (lf 1335443)) (node (lf 15503581351) (lf 837768497676632116) (lf 15503581351) (lf 15503581351)) (node (lf 129206375243915) (lf 900818886352863276) (lf 129206375243915) (lf 129206375243915)) (node (lf 13282196226605860044900) (lf 8560199052099731406856) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 2885902347) (lf 3440975) (lf 134156257230956) (lf 2885902347)) (node (lf 131954281660560) (lf 1008913531800387648) (lf 131954281660560) (lf 131954281660560)) (node (lf 1089990970954113218) (lf 8855337970971087274030) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16040911023) (lf 7969876222341210996748) (lf 16040911023) (lf 16040911023))) (node (node (lf 5570207763) (lf 3506553) (lf 120959835799626) (lf 5570207763)) (node (lf 1531963) (lf 864770297587499024) (lf 1531963) (lf 1531963)) (node (lf 66526963769417) (lf 927843783457488954) (lf 66526963769417) (lf 66526963769417)) (node (lf 16577880279) (lf 8707773011286746021908) (lf 16577880279) (lf 16577880279))) (node (node (lf 14832328845) (lf 117660831105048) (lf 14832328845) (lf 14832328845)) (node (lf 918844288368394372) (lf 864790088797028376) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 876645) (lf 8855446074954330406990) (lf 876645) (lf 876645)) (node (lf 1056879) (lf 7969939285930133831716) (lf 1056879) (lf 1056879)))) (node (node (node (lf 11074084997) (lf 3195179) (lf 107764756545596) (lf 11074084997)) (node (lf 58827831877675) (lf 878304194132918326) (lf 58827831877675) (lf 58827831877675)) (node (lf 59928551661581) (lf 981886979388424236) (lf 59928551661581) (lf 59928551661581)) (node (lf 16712081641) (lf 7969660049559096819724) (lf 16712081641) (lf 16712081641))) (node (node (lf 24740152582149) (lf 3178841) (lf 129754989428796) (lf 24740152582149)) (node (lf 6863008549520194945170) (lf 927853686511222860) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 64327672078421) (lf 9150422829054728552500) (lf 64327672078421) (lf 64327672078421)) (node (lf 17248952557) (lf 7969939272735994298380) (lf 17248952557) (lf 17248952557))) (node (node (lf 46732801155093) (lf 89619861536784) (lf 120960775323736) (lf 46732801155093)) (node (lf 1126003273486450842) (lf 783705505637187600) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 67626206978123) (lf 7896134310629814681664) (lf 67626206978123) (lf 67626206978123)) (node (lf 136905775554777) (lf 9003074038853966594068) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 270359) (lf 107215269134380) (lf 270359) (lf 270359)) (node (lf 127008023060679) (lf 900825483422728216) (lf 127008023060679) (lf 127008023060679)) (node (lf 1925315) (lf 76974940848136) (lf 1925315) (lf 1925315)) (node (lf 8657969249) (lf 120957419880486) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 10134560903) (lf 3359035) (lf 129755526299716) (lf 10134560903)) (node (lf 59927477723179) (lf 918836589504331834) (lf 59927477723179) (lf 59927477723179)) (node (lf 1062970472097464460) (lf 1080973869248479276) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16846250187) (lf 91268860657676) (lf 16846250187) (lf 16846250187))) (node (node (lf 1140973579) (lf 3539297) (lf 9002920942854914785348) (lf 1140973579)) (node (lf 103915996995749) (lf 1008919577168183374) (lf 103915996995749) (lf 103915996995749)) (node (lf 12618104419557713690646) (lf 7896125296833490157620) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 16846315699) (lf 91269397528596) (lf 16846315699) (lf 16846315699))) (node (node (lf 12282159251) (lf 927848735286345744) (lf 8560280160873489334360) (lf 12282159251)) (node (lf 1548469) (lf 9150449830861283524624) (lf 1548469) (lf 1548469)) (node (lf 1126020867820175514) (lf 8265060189303468556360) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 2056435) (lf 107763145932836) (lf 2056435) (lf 2056435))) (node (node (lf 4362346513) (lf 123156241842220) (lf 4362346513) (lf 4362346513)) (node (lf 48933166964745) (lf 963882476215304216) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906709733) (lf 8560027915313891016712) (lf 15906709733) (lf 15906709733)) (node (lf 3285391) (lf 118758665027626) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1106053) (lf 3490065) (lf 129753781469226) (lf 1106053)) (node (lf 10773348927599370608674) (lf 95668451049518) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1044953874296258696) (lf 810743593928343596) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 15638257831) (lf 103363220307976) (lf 15638257831) (lf 15638257831))) (node (node (lf 13490004103) (lf 3227975) (lf 127557442535506) (lf 13490004103)) (node (lf 96218744414351) (lf 918841539252813888) (lf 96218744414351) (lf 96218744414351)) (node (lf 47834460741651) (lf 7527082325669036064814) (lf 47834460741651) (lf 47834460741651)) (node (lf 1957999) (lf 129751768203276) (lf 1957999) (lf 1957999))) (node (node (lf 1224996691971784716) (lf 3482023) (lf 111063962566726) (lf 1224996691971784716)) (node (lf 1396180759362289702) (lf 1117010368419266646) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 53332287348809) (lf 8264979114614571089974) (lf 53332287348809) (lf 53332287348809)) (node (lf 8121147495) (lf 7453367392674450538516) (lf 8121147495) (lf 8121147495))) (node (node (lf 1269899) (lf 107214463729688) (lf 1269899) (lf 1269899)) (node (lf 46734412161093) (lf 113254932512792) (lf 46734412161093) (lf 46734412161093)) (node (lf 1585337444088905816) (lf 1117004865827668044) (lf 1585337444088905816) (lf 1585337444088905816)) (node (lf 17248788669) (lf 8707745998485074772004) (lf 17248788669) (lf 17248788669)))) (node (node (node (lf 872488965) (lf 3178789) (lf 7969876243231931924530) (lf 872488965)) (node (lf 8486322024707295297670) (lf 918833290969448500) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8634004080183119200394) (lf 963869282075574316) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13282196226605860028488) (lf 120955406614536) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 10403029131) (lf 3162451) (lf 8117450201319434911804) (lf 10403029131)) (node (lf 63225878437907) (lf 1116999922857476160) (lf 63225878437907) (lf 63225878437907)) (node (lf 8929206034056095482002) (lf 981880382318870574) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 62129856946281) (lf 108861046964236) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10403094675) (lf 3416479) (lf 8117513259410799607882) (lf 10403094675)) (node (lf 32439015923739) (lf 1008885487810838544) (lf 32439015923739) (lf 32439015923739)) (node (lf 103971162662587912732344344) (lf 1116994970223018042) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 16577650871) (lf 127553281785876) (lf 16577650871) (lf 16577650871))) (node (node (lf 12684894349) (lf 123158389325848) (lf 12684894349) (lf 12684894349)) (node (lf 1630279) (lf 98961684070424) (lf 1630279) (lf 1630279)) (node (lf 942187) (lf 1117010363385823316) (lf 942187) (lf 942187)) (node (lf 1720445434587955310) (lf 8707836070477622345764) (lf 1720445434587955310) (lf 1720445434587955310)))) (node (node (node (lf 13221601413) (lf 3457325) (lf 115461338054716) (lf 13221601413)) (node (lf 129205167055019) (lf 918841538581725238) (lf 129205167055019) (lf 129205167055019)) (node (lf 130305886871749) (lf 918839882200645676) (lf 130305886871749) (lf 130305886871749)) (node (lf 1925227) (lf 6272631652368769122316) (lf 1925227) (lf 1925227))) (node (node (lf 9887797121270329483274) (lf 3490139) (lf 8560262131081817030716) (lf 9887797121270329483274)) (node (lf 8929061901273685835922) (lf 981896879892283468) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 64327403610133) (lf 864790090139303988) (lf 64327403610133) (lf 64327403610133)) (node (lf 8255348851) (lf 8707836057283482812428) (lf 8255348851) (lf 8255348851))) (node (node (lf 10182981059645083369476) (lf 783715955024183312) (lf 127558113624156) (lf 10182981059645083369476)) (node (lf 35738222026797) (lf 7527082309176361648144) (lf 35738222026797) (lf 35738222026797)) (node (lf 12765696388745191374874) (lf 9150512907644345892928) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 136905641238745) (lf 7231889378995314442276) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1288047087359016974) (lf 112155286667299) (lf 1288047087359016974) (lf 1288047087359016974)) (node (lf 127007486173319) (lf 981890277923356696) (lf 127007486173319) (lf 127007486173319)) (node (lf 8929278100447367282850) (lf 8559919828922833928200) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2105585) (lf 107763280150566) (lf 2105585) (lf 2105585)))) (node (node (node (lf 11208417415) (lf 3350935) (lf 127556637229126) (lf 11208417415)) (node (lf 59926403915789) (lf 102265520816186) (lf 59926403915789) (lf 59926403915789)) (node (lf 61028197556295) (lf 1080976068271767596) (lf 61028197556295) (lf 61028197556295)) (node (lf 1941613) (lf 6936741460621285212172) (lf 1941613) (lf 1941613))) (node (node (lf 5301985295) (lf 3260771) (lf 127556503011396) (lf 5301985295)) (node (lf 134702322573477) (lf 1080977173353726030) (lf 134702322573477) (lf 134702322573477)) (node (lf 135804250415303) (lf 9150503893848021368884) (lf 135804250415303) (lf 135804250415303)) (node (lf 66528305913909) (lf 6936777493816350752788) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14429905047) (lf 963877532305375248) (lf 9003074085033454960744) (lf 14429905047)) (node (lf 1441222253865304096) (lf 9150503874056812068880) (lf 1441222253865304096) (lf 1441222253865304096)) (node (lf 53332555817037) (lf 8855365006862502707272) (lf 53332555817037) (lf 53332555817037)) (node (lf 16846315739) (lf 118758262374436) (lf 16846315739) (lf 16846315739))) (node (node (lf 1581217) (lf 136350381572140) (lf 1581217) (lf 1581217)) (node (lf 57729259970569) (lf 1117004865827602456) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443613413) (lf 7305676339897124077576) (lf 16443613413) (lf 16443613413)) (node (lf 3350935) (lf 103365502009386) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597573) (lf 3326229) (lf 8707854088174666743850) (lf 1597573)) (node (lf 12148056197) (lf 963877534318641198) (lf 12148056197) (lf 12148056197)) (node (lf 99740291233317385855918146) (lf 927837185984806956) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16577781927) (lf 107761266884616) (lf 16577781927) (lf 16577781927))) (node (node (lf 900799099506311300) (lf 3457353) (lf 127557845188696) (lf 900799099506311300)) (node (lf 1433745) (lf 927848738507571264) (lf 1433745) (lf 1433745)) (node (lf 102157552558725185994768402) (lf 8264952088618760306734) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7584210991) (lf 103363488743436) (lf 7584210991) (lf 7584210991))) (node (node (lf 9731956873) (lf 3195253) (lf 127556637229126) (lf 9731956873)) (node (lf 135801968418983) (lf 1117012567442522202) (lf 135801968418983) (lf 135801968418983)) (node (lf 48934106505241) (lf 1008906378532257846) (lf 48934106505241) (lf 48934106505241)) (node (lf 7986896951) (lf 8117450179329202356244) (lf 7986896951) (lf 7986896951))) (node (node (lf 14698111123) (lf 107215269134360) (lf 14698111123) (lf 14698111123)) (node (lf 97926681079912863791333380) (lf 123151745122328) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1585337444088872992) (lf 9150593979034708475980) (lf 1585337444088872992) (lf 1585337444088872992)) (node (lf 15906611389) (lf 111061680865316) (lf 15906611389) (lf 15906611389)))) (node (node (node (lf 1409392645) (lf 3309861) (lf 9002920932959310135346) (lf 1409392645)) (node (lf 1351817) (lf 1008905283517022260) (lf 1351817) (lf 1351817)) (node (lf 51132458688581) (lf 1116991671687872556) (lf 51132458688581) (lf 51132458688581)) (node (lf 16712016103) (lf 8560262102494514708488) (lf 16712016103) (lf 16712016103))) (node (node (lf 13624270987) (lf 3342675) (lf 111063291478076) (lf 13624270987)) (node (lf 100617462112403) (lf 109956800512035) (lf 100617462112403) (lf 100617462112403)) (node (lf 48933972369429) (lf 6863008549512073887796) (lf 48933972369429) (lf 48933972369429)) (node (lf 1657386792662171752) (lf 8707773006888699510796) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 14161207443) (lf 3473791) (lf 8707908148962381332554) (lf 14161207443)) (node (lf 103916399648939) (lf 810727101253910544) (lf 103916399648939) (lf 103916399648939)) (node (lf 136904298930377) (lf 8855337980866691924032) (lf 136904298930377) (lf 136904298930377)) (node (lf 66528440295513) (lf 8117513229723985657876) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 14832607381) (lf 98959536521251) (lf 14832607381) (lf 14832607381)) (node (lf 98531217821735768226848834) (lf 1116991671687872536) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1990885) (lf 1117015860944044116) (lf 1990885) (lf 1990885)) (node (lf 2056439) (lf 9003056033251550101540) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1105927) (lf 3457327) (lf 134153036005436) (lf 1105927)) (node (lf 1053944579064422562) (lf 981891933365026870) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 130305886871693) (lf 981890277923356716) (lf 130305886871693) (lf 130305886871693)) (node (lf 7315742763) (lf 7453223273088327909388) (lf 7315742763) (lf 7315742763))) (node (node (lf 112709673787531) (lf 3342685) (lf 108864805060676) (lf 112709673787531)) (node (lf 64325524299827) (lf 1080976073842098252) (lf 64325524299827) (lf 64325524299827)) (node (lf 64327135043605) (lf 8855301945472603127860) (lf 64327135043605) (lf 64327135043605)) (node (lf 7718199347) (lf 9003056020057410568204) (lf 7718199347) (lf 7718199347))) (node (node (lf 98966046916740) (lf 819744752043212816) (lf 134155988795496) (lf 98966046916740)) (node (lf 12953559227) (lf 9150395787665754980368) (lf 12953559227) (lf 12953559227)) (node (lf 121510733439131) (lf 1116998268757901376) (lf 121510733439131) (lf 121510733439131)) (node (lf 1153058410315284696) (lf 8707628904894762926116) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1269911) (lf 113260637044780) (lf 1269911) (lf 1269911)) (node (lf 8486430125394151096454) (lf 918844280247222296) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7047258181) (lf 7231790284410349322248) (lf 7047258181) (lf 7047258181)) (node (lf 17249018081) (lf 129753513033766) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1122313) (lf 3473729) (lf 115462277578826) (lf 1122313)) (node (lf 25841409253391) (lf 981891933633462330) (lf 25841409253391) (lf 25841409253391)) (node (lf 1504262753983479822) (lf 123151745450028) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 13429734148749317144620) (lf 7969759128750899150860) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 13892722831) (lf 3211625) (lf 8117513256112264724548) (lf 13892722831)) (node (lf 134702859460757) (lf 119859854393428) (lf 134702859460757) (lf 134702859460757)) (node (lf 118211661586583) (lf 963869282075836468) (lf 118211661586583) (lf 118211661586583)) (node (lf 112434528969722038816768052) (lf 103364025614356) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 18143619751945) (lf 1008895936393117712) (lf 18143619751945) (lf 18143619751945)) (node (lf 17248559293) (lf 8265105194513416765456) (lf 17248559293) (lf 17248559293)) (node (lf 1567303803656110156) (lf 1117002666804412488) (lf 1567303803656110156) (lf 1567303803656110156)) (node (lf 16846119099) (lf 134151425392676) (lf 16846119099) (lf 16846119099))) (node (node (lf 15101075617) (lf 819750800632234030) (lf 15101075617) (lf 15101075617)) (node (lf 128106595147973) (lf 117653516222488) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443547813) (lf 8707628889501600137224) (lf 16443547813) (lf 16443547813)) (node (lf 3211529) (lf 7305793452179133595690) (lf 3211529) (lf 3211529)))))) (node (node (node (node (node (lf 155653) (lf 3244301) (lf 9002902914162754109482) (lf 155653)) (node (lf 417827) (lf 900815593925050414) (lf 417827) (lf 417827)) (node (lf 119310502109321) (lf 1080981565829988376) (lf 119310502109321) (lf 119310502109321)) (node (lf 7047274567) (lf 108860778528776) (lf 7047274567) (lf 7047274567))) (node (node (lf 9739988966106397196292) (lf 3195205) (lf 1769560) (lf 9739988966106397196292)) (node (lf 11142328842320922066958) (lf 1116994973108994106) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 130855776895174) (lf 1117010363385823276) (lf 130855776895174) (lf 130855776895174)) (node (lf 16175177963) (lf 103363488743436) (lf 16175177963) (lf 16175177963))) (node (node (lf 13892968591) (lf 3244397) (lf 8707836088069808390212) (lf 13892968591)) (node (lf 1098977826827436180) (lf 131952334995540) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1108004270018969750) (lf 8265105214304626065460) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 16443662517) (lf 120956211920916) (lf 16443662517) (lf 16443662517))) (node (node (lf 10330573015638421454856) (lf 1116999919636250640) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 614467) (lf 95660598984728) (lf 614467) (lf 614467)) (node (lf 14832853197) (lf 927853679062138956) (lf 14832853197) (lf 14832853197)) (node (lf 16846266557) (lf 9002857874867945439268) (lf 16846266557) (lf 16846266557)))) (node (node (node (lf 1204363) (lf 3522841) (lf 127555295051826) (lf 1204363)) (node (lf 10847144912192639614982) (lf 1080959579020197934) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 113813212455051) (lf 819754091852234796) (lf 113813212455051) (lf 113813212455051)) (node (lf 62129454243913) (lf 8560181037701221892104) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 5033271307) (lf 3391821) (lf 134155183489116) (lf 5033271307)) (node (lf 1974465) (lf 981890282822516800) (lf 1974465) (lf 1974465)) (node (lf 120410953375891) (lf 864786791604420654) (lf 120410953375891) (lf 120410953375891)) (node (lf 16040943823) (lf 7453367388276404027404) (lf 16040943823) (lf 16040943823))) (node (node (lf 1204243) (lf 3375481) (lf 9003056051943247773766) (lf 1204243)) (node (lf 135252212596886) (lf 810727101253746704) (lf 135252212596886) (lf 135252212596886)) (node (lf 66526426865737) (lf 8265006138411358617658) (lf 66526426865737) (lf 66526426865737)) (node (lf 16712130791) (lf 111060607123476) (lf 16712130791) (lf 16712130791))) (node (node (lf 12684845205) (lf 10939432984) (lf 12684845205) (lf 12684845205)) (node (lf 125907571875973) (lf 1008901980485435416) (lf 125907571875973) (lf 125907571875973)) (node (lf 140752589652128) (lf 1117005965339295822) (lf 140752589652128) (lf 140752589652128)) (node (lf 1126034063100707004) (lf 127554355527716) (lf 1126034063100707004) (lf 1126034063100707004)))) (node (node (node (lf 4630814725) (lf 3309863) (lf 134152364916786) (lf 4630814725)) (node (lf 1400875) (lf 1116991674574110772) (lf 1400875) (lf 1400875)) (node (lf 59928551710733) (lf 1008906378532012076) (lf 59928551710733) (lf 59928551710733)) (node (lf 16712016101) (lf 7231790286609372577804) (lf 16712016101) (lf 16712016101))) (node (node (lf 1155085) (lf 3424599) (lf 118759872987196) (lf 1155085)) (node (lf 102816619585683) (lf 1080973872671359048) (lf 102816619585683) (lf 102816619585683)) (node (lf 46734814781461) (lf 7084387492795500675124) (lf 46734814781461) (lf 46734814781461)) (node (lf 16175194349) (lf 127552744914956) (lf 16175194349) (lf 16175194349))) (node (node (lf 1220629) (lf 109964249595939) (lf 127557442535506) (lf 1220629)) (node (lf 138001260109995) (lf 79170474704912) (lf 138001260109995) (lf 138001260109995)) (node (lf 136354476007624) (lf 8855355995265201438784) (lf 136354476007624) (lf 136354476007624)) (node (lf 13872528070710259515480) (lf 8707836061681529323540) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 990895282853200012) (lf 102265520603180) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 118211393167559) (lf 102260219002904) (lf 118211393167559) (lf 118211393167559)) (node (lf 1892547) (lf 9150666047623862812768) (lf 1892547) (lf 1892547)) (node (lf 8658034801) (lf 97867675353126) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 4764852231) (lf 3359031) (lf 118760409858116) (lf 4764852231)) (node (lf 24741897609229) (lf 878307492936286266) (lf 24741897609229) (lf 24741897609229)) (node (lf 1062970472097464516) (lf 109956800512044) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 15906726059) (lf 8707601870102859120652) (lf 15906726059) (lf 15906726059))) (node (node (lf 13758472325) (lf 3473761) (lf 7748542345840383574084) (lf 13758472325)) (node (lf 64325524299813) (lf 981897979403911246) (lf 64325524299813) (lf 64325524299813)) (node (lf 48934106587207) (lf 8855337974269622157364) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577880275) (lf 90169885884436) (lf 16577880275) (lf 16577880275))) (node (node (lf 5838675991) (lf 900827137522073616) (lf 8707854110164899299410) (lf 5838675991)) (node (lf 12953559221) (lf 7896071233846752313360) (lf 12953559221) (lf 12953559221)) (node (lf 1126020867820241098) (lf 918844280784126024) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 8255332411) (lf 8560090981101837107236) (lf 8255332411) (lf 8255332411))) (node (node (lf 2214797329) (lf 117660831105068) (lf 2214797329) (lf 2214797329)) (node (lf 57729259987013) (lf 1117002666804314136) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852564549) (lf 7231862342004387381256) (lf 7852564549) (lf 7852564549)) (node (lf 3187075) (lf 107763548586026) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 155655) (lf 3375377) (lf 118758665027626) (lf 155655)) (node (lf 1466531) (lf 927837191689322542) (lf 1466531) (lf 1466531)) (node (lf 972888033719779464) (lf 1080987063388209176) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16040927463) (lf 129751499767816) (lf 16040927463) (lf 16040927463))) (node (node (lf 9740205143287027277828) (lf 3342661) (lf 1998964) (lf 9740205143287027277828)) (node (lf 11745419407) (lf 918839882200645667) (lf 11745419407) (lf 11745419407)) (node (lf 1071970524325265550) (lf 1117024657037197356) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16175177933) (lf 118756651761676) (lf 16175177933) (lf 16175177933))) (node (node (lf 18143082815497) (lf 3375473) (lf 8707908145663846449220) (lf 18143082815497)) (node (lf 65424633258023) (lf 981902379597906006) (lf 65424633258023) (lf 65424633258023)) (node (lf 48934106603593) (lf 9150593965840568942644) (lf 48934106603593) (lf 48934106603593)) (node (lf 16443547829) (lf 103364025614356) (lf 16443547829) (lf 16443547829))) (node (node (lf 6107127827) (lf 13086588952) (lf 6107127827) (lf 6107127827)) (node (lf 1663171) (lf 105557411594264) (lf 1663171) (lf 1663171)) (node (lf 1843421) (lf 981896874993287244) (lf 1843421) (lf 1843421)) (node (lf 17248985277) (lf 7969876235535350530084) (lf 17248985277) (lf 17248985277)))) (node (node (node (lf 1597587) (lf 3473695) (lf 7969840214434912895026) (lf 1597587)) (node (lf 12282290311) (lf 878304193998700596) (lf 12282290311) (lf 12282290311)) (node (lf 120410416439435) (lf 918833285130780716) (lf 120410416439435) (lf 120410416439435)) (node (lf 13282160193960349040712) (lf 8707773004689676255240) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 5033385995) (lf 3457359) (lf 7453367414664683094076) (lf 5033385995)) (node (lf 1466419) (lf 1080969474624847936) (lf 1466419) (lf 1466419)) (node (lf 981902380672499858) (lf 918829987132964910) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16040714415) (lf 8117450174931155845132) (lf 16040714415) (lf 16040714415))) (node (node (lf 5570256915) (lf 3539321) (lf 127556905664586) (lf 5570256915)) (node (lf 33539064487979) (lf 918813493921251344) (lf 33539064487979) (lf 33539064487979)) (node (lf 53332287234073) (lf 8265069188806141919290) (lf 53332287234073) (lf 53332287234073)) (node (lf 16577880247) (lf 115458653700116) (lf 16577880247) (lf 16577880247))) (node (node (lf 10805747853) (lf 119859854393368) (lf 10805747853) (lf 10805747853)) (node (lf 8412634141899923931268) (lf 900818886352863256) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 942181) (lf 9150593980134220103758) (lf 942181) (lf 942181)) (node (lf 1007735) (lf 9002956954059747770404) (lf 1007735) (lf 1007735)))) (node (node (node (lf 13221568645) (lf 3244331) (lf 108864268189756) (lf 13221568645)) (node (lf 90068884478223274941366282) (lf 864791194952532022) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 59929625468941) (lf 1008908577555300396) (lf 59929625468941) (lf 59929625468941)) (node (lf 16175145161) (lf 8559955859918876213260) (lf 16175145161) (lf 16175145161))) (node (node (lf 42334217707533) (lf 3359067) (lf 134153036005436) (lf 42334217707533)) (node (lf 8929061901273753084066) (lf 112161125466188) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 51133264076821) (lf 7379562419573154644020) (lf 51133264076821) (lf 51133264076821)) (node (lf 17248952553) (lf 8560235083095773691916) (lf 17248952553) (lf 17248952553))) (node (node (lf 10182836929063844724740) (lf 107212047581200) (lf 127557845188696) (lf 10182836929063844724740)) (node (lf 1126003273486385306) (lf 6715425569931664982032) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 51133398212635) (lf 8043708263219759530048) (lf 51133398212635) (lf 51133398212635)) (node (lf 136905775456473) (lf 6272640672762163413028) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 270351) (lf 109962102112300) (lf 270351) (lf 270351)) (node (lf 118210990497927) (lf 918839882200645656) (lf 118210990497927) (lf 118210990497927)) (node (lf 1925283) (lf 7231754255613330292744) (lf 1925283) (lf 1925283)) (node (lf 8657969217) (lf 129753513033766) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 13355786375) (lf 3391803) (lf 134153572876356) (lf 13355786375)) (node (lf 59926403964941) (lf 918841538850160698) (lf 59926403964941) (lf 59926403964941)) (node (lf 8707854107422429315212) (lf 1117002666804314156) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16846250155) (lf 7969741114352389636108) (lf 16846250155) (lf 16846250155))) (node (node (lf 1140973575) (lf 3162467) (lf 115461874925636) (lf 1140973575)) (node (lf 103915996995733) (lf 1008919572671742019) (lf 103915996995733) (lf 103915996995733)) (node (lf 119311441748167) (lf 8043699249423435006004) (lf 119311441748167) (lf 119311441748167)) (node (lf 16309182643) (lf 6936741465019331723284) (lf 16309182643) (lf 16309182643))) (node (node (lf 14429642899) (lf 89619862028304) (lf 9003002018643323879512) (lf 14429642899)) (node (lf 1581121) (lf 900799095949033488) (lf 1581121) (lf 1581121)) (node (lf 1126020317460381850) (lf 8855355999663247949896) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 2056427) (lf 108862657576996) (lf 2056427) (lf 2056427))) (node (node (lf 6509830161) (lf 123158389325868) (lf 6509830161) (lf 6509830161)) (node (lf 57729259986953) (lf 981896874993221656) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443580645) (lf 8707610875103090622472) (lf 16443580645) (lf 16443580645)) (node (lf 3293443) (lf 127554758180906) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1138821) (lf 3522833) (lf 134151828045866) (lf 1138821)) (node (lf 10773348923200854310916) (lf 95663149309998) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1044953874296242312) (lf 864786790262095916) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 16040911047) (lf 7969840191345168711688) (lf 16040911047) (lf 16040911047))) (node (node (lf 9731907717) (lf 3260743) (lf 129756465823826) (lf 9731907717)) (node (lf 131403384971407) (lf 927847081589604387) (lf 131403384971407) (lf 131403384971407)) (node (lf 63228026200147) (lf 7600869301964008489006) (lf 63228026200147) (lf 63228026200147)) (node (lf 7584211051) (lf 134149814779916) (lf 7584211051) (lf 7584211051))) (node (node (lf 1224996691971784712) (lf 3506545) (lf 115462009143366) (lf 1224996691971784712)) (node (lf 1396180759362289686) (lf 1008926174237950042) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 66526963769431) (lf 7527136373262611120182) (lf 66526963769431) (lf 66526963769431)) (node (lf 8121147479) (lf 107762072190996) (lf 8121147479) (lf 8121147479))) (node (node (lf 1532059) (lf 102265520603160) (lf 1532059) (lf 1532059)) (node (lf 55531042086981) (lf 5637505048) (lf 55531042086981) (lf 55531042086981)) (node (lf 1585320401323098144) (lf 8265105227498765598796) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 16443613405) (lf 9002893903664964468772) (lf 16443613405) (lf 16443613405)))) (node (node (node (lf 1409359877) (lf 3195173) (lf 108863597101106) (lf 1409359877)) (node (lf 1368229) (lf 98966985932852) (lf 1368229) (lf 1368229)) (node (lf 8634058123378647646346) (lf 981883680853491756) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 136905372803303) (lf 127552476479496) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 11476770955) (lf 3227987) (lf 8560172059089269456956) (lf 11476770955)) (node (lf 92487031301390908245950482) (lf 918844286085726280) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 51133264076883) (lf 1008901980485746734) (lf 51133264076883) (lf 51133264076883)) (node (lf 70926084186217) (lf 8560181039900245147660) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 12013707411) (lf 3359103) (lf 8560235117180634153034) (lf 12013707411)) (node (lf 67623924949035) (lf 1080943082922508304) (lf 67623924949035) (lf 67623924949035)) (node (lf 123709622509769) (lf 9150593969139103825978) (lf 123709622509769) (lf 123709622509769)) (node (lf 9150697582724241866934) (lf 129752305074196) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14832377997) (lf 131954482479128) (lf 14832377997) (lf 14832377997)) (node (lf 47834058006599) (lf 963869282075574296) (lf 47834058006599) (lf 47834058006599)) (node (lf 106994141370981130044981282) (lf 1008926169741606996) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105595) (lf 9002983975657512042532) (lf 2105595) (lf 2105595)))) (node (node (node (lf 11074183301) (lf 3359023) (lf 118759872987196) (lf 11074183301)) (node (lf 129204361715851) (lf 927848737836482614) (lf 129204361715851) (lf 129204361715851)) (node (lf 112713566560397) (lf 927847081589604396) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449976939) (lf 90169349013516) (lf 7449976939) (lf 7449976939))) (node (node (lf 9887797121270128132100) (lf 3539291) (lf 8707836083671761879100) (lf 9887797121270128132100)) (node (lf 1482805) (lf 981896882039767116) (lf 1482805) (lf 1482805)) (node (lf 64327672045637) (lf 7896071253637961613364) (lf 64327672045637) (lf 64327672045637)) (node (lf 7852679251) (lf 9002983962463372509196) (lf 7852679251) (lf 7852679251))) (node (node (lf 10182981059645284720644) (lf 878297594512916496) (lf 129757136912476) (lf 10182981059645284720644)) (node (lf 33539064504365) (lf 810727103401459728) (lf 33539064504365) (lf 33539064504365)) (node (lf 12765696388745191309338) (lf 981890277923520576) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 141303956185305) (lf 93469494558756) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1319067) (lf 112161125400620) (lf 1319067) (lf 1319067)) (node (lf 127008023044231) (lf 1008911876090232856) (lf 127008023044231) (lf 127008023044231)) (node (lf 1876069) (lf 8707493781512778776584) (lf 1876069) (lf 1876069)) (node (lf 2105569) (lf 108862791794726) (lf 2105569) (lf 2105569)))) (node (node (node (lf 13355901063) (lf 3375425) (lf 129755660517446) (lf 13355901063)) (node (lf 59927477723149) (lf 107214866645050) (lf 59927477723149) (lf 59927477723149)) (node (lf 43435743043599) (lf 1117004865827602476) (lf 43435743043599) (lf 43435743043599)) (node (lf 62129722712109) (lf 7231889365801174908940) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 9731956875) (lf 3309923) (lf 129755526299716) (lf 9731956875)) (node (lf 134702322573461) (lf 1117005970372755534) (lf 134702322573461) (lf 134702322573461)) (node (lf 119311441649815) (lf 927840484922605620) (lf 119311441649815) (lf 119311441649815)) (node (lf 13724918087124272316500) (lf 97866467393556) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 963870385950048390) (lf 981874338628845584) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1441222253865304096) (lf 1008885487811330064) (lf 1441222253865304096) (lf 1441222253865304096)) (node (lf 51133398294605) (lf 963880277192114248) (lf 51133398294605) (lf 51133398294605)) (node (lf 16846315707) (lf 120957285662756) (lf 16846315707) (lf 16846315707))) (node (node (lf 1843361) (lf 136352529055788) (lf 1843361) (lf 1843361)) (node (lf 57730333745161) (lf 113255335444504) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906676933) (lf 93467615510536) (lf 15906676933) (lf 15906676933)) (node (lf 3482023) (lf 7748479281151949111338) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1138823) (lf 3375385) (lf 103366038880306) (lf 1138823)) (node (lf 15369412773) (lf 981880387217866798) (lf 15369412773) (lf 15369412773)) (node (lf 99740291179273090748661770) (lf 95663149137964) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15503777959) (lf 7969876220142187741192) (lf 15503777959) (lf 15503777959))) (node (node (lf 1138699) (lf 3162443) (lf 129756868477016) (lf 1138699)) (node (lf 1974447) (lf 105564055699520) (lf 1974447) (lf 1974447)) (node (lf 102158438002440724053245970) (lf 9150395804158429397038) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7449731119) (lf 7969840193544191967244) (lf 7449731119) (lf 7449731119))) (node (node (lf 9731940489) (lf 3277173) (lf 129755660517446) (lf 9731940489)) (node (lf 135801968418967) (lf 1080987066810892384) (lf 135801968418967) (lf 135801968418967)) (node (lf 66526426882073) (lf 1080963973643927606) (lf 66526426882073) (lf 66526426882073)) (node (lf 7986798679) (lf 8560172037099036901396) (lf 7986798679) (lf 7986798679))) (node (node (lf 12550627467) (lf 109964249595928) (lf 12550627467) (lf 12550627467)) (node (lf 97926681115941660810297348) (lf 131948911886360) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 123709890961569) (lf 9150666036628746534988) (lf 123709890961569) (lf 123709890961569)) (node (lf 1153058959936815324) (lf 8117477209723059650596) (lf 1153058959936815324) (lf 1153058959936815324)))) (node (node (node (lf 2483134469) (lf 3326245) (lf 115460666966066) (lf 2483134469)) (node (lf 1908901) (lf 1008905279020490804) (lf 1908901) (lf 1908901)) (node (lf 59928551710789) (lf 864791188308672556) (lf 59928551710789) (lf 59928551710789)) (node (lf 15638257865) (lf 8707836055084459556872) (lf 15638257865) (lf 15638257865))) (node (node (lf 11476885643) (lf 3391829) (lf 7969903270327254335548) (lf 11476885643)) (node (lf 133602945179827) (lf 109964249694280) (lf 133602945179827) (lf 133602945179827)) (node (lf 51132995625029) (lf 7084369478396991160372) (lf 51132995625029) (lf 51132995625029)) (node (lf 1657395039200723052) (lf 9002920912068589207564) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 12013756563) (lf 3506559) (lf 9003056054142271029322) (lf 12013756563)) (node (lf 103916399648923) (lf 864770297587662864) (lf 103916399648923) (lf 103916399648923)) (node (lf 123159866687688) (lf 7600977398250670227520) (lf 123159866687688) (lf 123159866687688)) (node (lf 70926621122665) (lf 8560235087493820203028) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 14832607373) (lf 98966985670700) (lf 14832607373) (lf 14832607373)) (node (lf 98530627489893313900199942) (lf 864791188308672536) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1876163) (lf 1117024657037197396) (lf 1876163) (lf 1876163)) (node (lf 2056431) (lf 9003074047650059616292) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1006706695) (lf 3506479) (lf 108864805060676) (lf 1006706695)) (node (lf 1053937981793255562) (lf 1008906383028650038) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 130306960629957) (lf 1008911876090232876) (lf 130306960629957) (lf 130306960629957)) (node (lf 7181262891) (lf 90169349013516) (lf 7181262891) (lf 7181262891))) (node (node (lf 13758472331) (lf 3318163) (lf 7748524331441874059332) (lf 13758472331)) (node (lf 29140480991253) (lf 1117004870861127756) (lf 29140480991253) (lf 29140480991253)) (node (lf 102762089264516544363790356) (lf 9150449850652492824628) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577896691) (lf 9003074034455920082956) (lf 16577896691) (lf 16577896691))) (node (node (lf 1237015) (lf 878301992559493136) (lf 134156257230956) (lf 1237015)) (node (lf 12953559227) (lf 7084369458605781860368) (lf 12953559227) (lf 12953559227)) (node (lf 138003542139083) (lf 8855446067257749012544) (lf 138003542139083) (lf 138003542139083)) (node (lf 1121531563521933528) (lf 97867541135396) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1269903) (lf 113262784528428) (lf 1269903) (lf 1269903)) (node (lf 8486466154191170060422) (lf 109956800512024) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047258149) (lf 81372987424776) (lf 7047258149) (lf 7047258149)) (node (lf 17249018049) (lf 134151559610406) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 13745036271623) (lf 3506497) (lf 120959835799626) (lf 13745036271623)) (node (lf 61026049810471) (lf 1008908582051905594) (lf 61026049810471) (lf 61026049810471)) (node (lf 1504262753983447054) (lf 131948912214060) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 110016382146554406048989228) (lf 8117333081340843999244) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 11745222795) (lf 3260777) (lf 8707809066472044118084) (lf 11745222795)) (node (lf 134702322458773) (lf 123151745450019) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804116066455) (lf 981883680853753908) (lf 135804116066455) (lf 135804116066455)) (node (lf 13724904574675183108148) (lf 107762072190996) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 48929945329673) (lf 1008885487811190800) (lf 48929945329673) (lf 48929945329673)) (node (lf 140750441906336) (lf 8855401004873196158992) (lf 140750441906336) (lf 140750441906336)) (node (lf 123709890977997) (lf 8265105225299742343240) (lf 123709890977997) (lf 123709890977997)) (node (lf 16846332141) (lf 103365099356196) (lf 16846332141) (lf 16846332141))) (node (node (lf 1335331) (lf 878301994572759086) (lf 1335331) (lf 1335331)) (node (lf 110514274869385) (lf 123151745450008) (lf 110514274869385) (lf 110514274869385)) (node (lf 15369543845) (lf 97865662087176) (lf 15369543845) (lf 15369543845)) (node (lf 3227913) (lf 107763548586026) (lf 3227913) (lf 3227913)))))) (node (node (node (node (node (lf 286725) (lf 3260685) (lf 111062083518506) (lf 286725)) (node (lf 1351843) (lf 900827139535339566) (lf 1351843) (lf 1351843)) (node (lf 128106595131529) (lf 1117010363385823256) (lf 128106595131529) (lf 128106595131529)) (node (lf 7047274535) (lf 1114120) (lf 7047274535) (lf 7047274535))) (node (node (lf 9740205138888510980100) (lf 3227973) (lf 1802332) (lf 9740205138888510980100)) (node (lf 11745452199) (lf 1116999922454822970) (lf 11745452199) (lf 11745452199)) (node (lf 113813011087502) (lf 1080983764853276716) (lf 113813011087502) (lf 113813011087502)) (node (lf 132507057873101) (lf 107761535320076) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 7600842263877932630150) (lf 3260781) (lf 9002983993249698086980) (lf 7600842263877932630150)) (node (lf 9002857884217955877012) (lf 131954482479188) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1108003719927611542) (lf 8265123228703135580212) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16712114405) (lf 127553281785876) (lf 16712114405) (lf 16712114405))) (node (node (lf 10330573015638421438472) (lf 2953076760) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 680003) (lf 98959536521240) (lf 680003) (lf 680003)) (node (lf 1810651) (lf 8265069198701746569292) (lf 1810651) (lf 1810651)) (node (lf 16846135485) (lf 7453367401470543560740) (lf 16846135485) (lf 16846135485)))) (node (node (node (lf 1335435) (lf 3359007) (lf 129754318340146) (lf 1335435)) (node (lf 12282355879) (lf 1080971124630487086) (lf 12282355879) (lf 12282355879)) (node (lf 129207314784459) (lf 837768490630152236) (lf 129207314784459) (lf 129207314784459)) (node (lf 66528037642341) (lf 8707754990291166740488) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 2885804043) (lf 3359055) (lf 129757942218856) (lf 2885804043)) (node (lf 1974417) (lf 981891934036115520) (lf 1974417) (lf 1974417)) (node (lf 133605092909203) (lf 7527172397661583638574) (lf 133605092909203) (lf 133605092909203)) (node (lf 16040943791) (lf 107761535320076) (lf 16040943791) (lf 16040943791))) (node (node (lf 1812111379) (lf 3424633) (lf 115462277578826) (lf 1812111379)) (node (lf 135252212498582) (lf 819734300642705424) (lf 135252212498582) (lf 135252212498582)) (node (lf 48933972287513) (lf 7527172404258653405242) (lf 48933972287513) (lf 48933972287513)) (node (lf 16712130775) (lf 7969903248337021779988) (lf 16712130775) (lf 16712130775))) (node (node (lf 14832328853) (lf 13086916632) (lf 14832328853) (lf 14832328853)) (node (lf 125907840311429) (lf 1116988373152940056) (lf 125907840311429) (lf 125907840311429)) (node (lf 140752589619360) (lf 8265105228598277226574) (lf 140752589619360) (lf 140752589619360)) (node (lf 1153055660864929980) (lf 129753378816036) (lf 1153055660864929980) (lf 1153055660864929980)))) (node (node (node (lf 9463472261) (lf 3326247) (lf 8117540267814424346674) (lf 9463472261)) (node (lf 32438747504683) (lf 1116999922052169780) (lf 32438747504683) (lf 32438747504683)) (node (lf 59929625468997) (lf 864793387331960876) (lf 59929625468997) (lf 59929625468997)) (node (lf 15638241481) (lf 7453151215494289850380) (lf 15638241481) (lf 15638241481))) (node (node (lf 24740152582155) (lf 3473751) (lf 120958896275516) (lf 24740152582155)) (node (lf 133603213631667) (lf 1080973874818842696) (lf 133603213631667) (lf 133603213631667)) (node (lf 64327135158293) (lf 837768492375031860) (lf 64327135158293) (lf 64327135158293)) (node (lf 16175194345) (lf 129751768203276) (lf 16175194345) (lf 16175194345))) (node (node (lf 46730922074131) (lf 117660831105059) (lf 129756465823826) (lf 46730922074131)) (node (lf 846779546229620890) (lf 1008885487811002384) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1794139) (lf 9150503900445091135552) (lf 1794139) (lf 1794139)) (node (lf 13872528070710259417176) (lf 9002983966861419020308) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 990895282450497676) (lf 107214866432044) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 127007486189767) (lf 1008908577555300376) (lf 127007486189767) (lf 127007486189767)) (node (lf 1892515) (lf 5460866824533992112136) (lf 1892515) (lf 1892515)) (node (lf 8658034785) (lf 107763280150566) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 4765048839) (lf 3424567) (lf 120959433146436) (lf 4765048839)) (node (lf 59926403964965) (lf 900822190994817082) (lf 59926403964965) (lf 59926403964965)) (node (lf 990904631520952460) (lf 963880277192015916) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16040943819) (lf 6272640659568023879692) (lf 16040943819) (lf 16040943819))) (node (node (lf 918813498284261508) (lf 3490145) (lf 8117477227315245695044) (lf 918813498284261508)) (node (lf 64325524299797) (lf 981897981551394894) (lf 64325524299797) (lf 64325524299797)) (node (lf 65426915254343) (lf 9150485879449511854132) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577880243) (lf 7969732111551181389844) (lf 16577880243) (lf 16577880243))) (node (node (lf 3691175955) (lf 918841536031588368) (lf 9003002015344788996178) (lf 3691175955)) (node (lf 12953559221) (lf 8265006115321614434320) (lf 12953559221) (lf 12953559221)) (node (lf 990912328639266970) (lf 7896125307828606435400) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 8255266875) (lf 9002812838871671652388) (lf 8255266875) (lf 8255266875))) (node (node (lf 4362346521) (lf 119857706909740) (lf 4362346521) (lf 4362346521)) (node (lf 40136939708425) (lf 927853678659469336) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852564517) (lf 90169080578056) (lf 7852564517) (lf 7852564517)) (node (lf 3195139) (lf 111062083518506) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 155659) (lf 3440913) (lf 120957688315946) (lf 155659)) (node (lf 1351717) (lf 927848737299611694) (lf 1351717) (lf 1351717)) (node (lf 1044945627757707400) (lf 1117015860944044056) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16577798375) (lf 134149546344456) (lf 16577798375) (lf 16577798375))) (node (node (lf 9731907719) (lf 3162439) (lf 118761349382226) (lf 9731907719)) (node (lf 16040452263) (lf 918839888039215168) (lf 16040452263) (lf 16040452263)) (node (lf 1728595) (lf 7084360467899201519662) (lf 1728595) (lf 1728595)) (node (lf 15906676941) (lf 120955675049996) (lf 15906676941) (lf 15906676941))) (node (node (lf 10035172900632860393480) (lf 3441009) (lf 9003056050843736145988) (lf 10035172900632860393480)) (node (lf 65424633159703) (lf 1008923977362178134) (lf 65424633159703) (lf 65424633159703)) (node (lf 66526426882133) (lf 9150666023434607001652) (lf 66526426882133) (lf 66526426882133)) (node (lf 1117027414004498612) (lf 7969840197942238478356) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 6107389979) (lf 95668450738200) (lf 6107389979) (lf 6107389979)) (node (lf 1728707) (lf 109955994976280) (lf 1728707) (lf 1728707)) (node (lf 1810637) (lf 1008918473160163404) (lf 1810637) (lf 1810637)) (node (lf 17248919773) (lf 8117450188125295378468) (lf 17248919773) (lf 17248919773)))) (node (node (node (lf 7158066364012550996100) (lf 3490079) (lf 9002857882564526833714) (lf 7158066364012550996100)) (node (lf 15503646887) (lf 864790095440904244) (lf 15503646887) (lf 15503646887)) (node (lf 8634058124478226456770) (lf 927840484519739436) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 13282196222757368004680) (lf 115457848393736) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 5033517067) (lf 3490127) (lf 107764756545596) (lf 5033517067)) (node (lf 32439284441139) (lf 1080971125838446656) (lf 32439284441139) (lf 32439284441139)) (node (lf 1089988771729391762) (lf 927837186387722286) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8855513644349823500462) (lf 8707745985290935238668) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5570453523) (lf 3187075) (lf 129755928952906) (lf 5570453523)) (node (lf 33539064487963) (lf 79170474541072) (lf 33539064487963) (lf 33539064487963)) (node (lf 66526963769369) (lf 1008908577555513402) (lf 66526963769369) (lf 66526963769369)) (node (lf 16577781975) (lf 118757188632596) (lf 16577781975) (lf 16577781975))) (node (node (lf 12684894357) (lf 123151745048600) (lf 12684894357) (lf 12684894357)) (node (lf 1026930679425286276) (lf 918833285130780696) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 876647) (lf 1008923970718318676) (lf 876647) (lf 876647)) (node (lf 1007727) (lf 8117540260117842952228) (lf 1007727) (lf 1007727)))) (node (node (node (lf 10000375941) (lf 3309867) (lf 111063291478076) (lf 10000375941)) (node (lf 90068884532266470469812234) (lf 878307492667850806) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 12249124504285601153036) (lf 1080966172666970156) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16712016073) (lf 8707529812508821061644) (lf 16712016073) (lf 16712016073))) (node (node (lf 9887797105876965343236) (lf 3391835) (lf 7969939299124273365052) (lf 9887797105876965343236)) (node (lf 8929043885775664726162) (lf 112163272949836) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 64327403610181) (lf 7527136372163099492404) (lf 64327403610181) (lf 64327403610181)) (node (lf 1153054011731837160) (lf 9002956940865608237068) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10182981059645284720658) (lf 89619861700624) (lf 129756868477016) (lf 10182981059645284720658)) (node (lf 1548349) (lf 7084360451406527102992) (lf 1548349) (lf 1548349)) (node (lf 50033349713947) (lf 8265069192104676802624) (lf 50033349713947) (lf 50033349713947)) (node (lf 141303956283625) (lf 91270471270436) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 221199) (lf 109955995164716) (lf 221199) (lf 221199)) (node (lf 127008023109831) (lf 927847081589604376) (lf 127008023109831) (lf 127008023109831)) (node (lf 1990851) (lf 76974940848136) (lf 1990851) (lf 1990851)) (node (lf 8657838145) (lf 103365233573926) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 11208351879) (lf 3178813) (lf 1622086) (lf 11208351879)) (node (lf 33538124849165) (lf 927843788759089210) (lf 33538124849165) (lf 33538124849165)) (node (lf 1062970472097415308) (lf 112155823800364) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 15772246187) (lf 6567806579146423091212) (lf 15772246187) (lf 15772246187))) (node (node (lf 3154255887) (lf 3195235) (lf 118760409858116) (lf 3154255887)) (node (lf 134702859460787) (lf 1008919579315667022) (lf 134702859460787) (lf 134702859460787)) (node (lf 135804250415315) (lf 8265060178308352278580) (lf 135804250415315) (lf 135804250415315)) (node (lf 9224480056519836713138) (lf 93468420816916) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12282159239) (lf 107212048072720) (lf 8707908156658962727000) (lf 12282159239)) (node (lf 175926223011872) (lf 9150485859658302554128) (lf 175926223011872) (lf 175926223011872)) (node (lf 1810525) (lf 9150503904843137646664) (lf 1810525) (lf 1810525)) (node (lf 2056411) (lf 1343524) (lf 2056411) (lf 2056411))) (node (node (lf 6510092321) (lf 131952334995500) (lf 6510092321) (lf 6510092321)) (node (lf 57730333745221) (lf 1008918473160097816) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638241477) (lf 93467615510536) (lf 15638241477) (lf 15638241477)) (node (lf 3318163) (lf 129753781469226) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204357) (lf 3277077) (lf 8117540263416377835562) (lf 1204357)) (node (lf 10773348927598900822020) (lf 107214061338670) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1663051) (lf 900815587817930796) (lf 1663051) (lf 1663051)) (node (lf 16040911015) (lf 8560136001704948105224) (lf 16040911015) (lf 16040911015))) (node (node (lf 13490004101) (lf 3293511) (lf 134154512400466) (lf 13490004101)) (node (lf 1071952929991475342) (lf 927847087293972544) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 50033483997203) (lf 810743596075876398) (lf 50033483997203) (lf 50033483997203)) (node (lf 7584211047) (lf 7231970430594467725324) (lf 7584211047) (lf 7584211047))) (node (node (lf 1224996691971768328) (lf 3539313) (lf 118760544075846) (lf 1224996691971768328)) (node (lf 1396180759362191382) (lf 1008926176385433690) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 53332287348761) (lf 7896107283534492270646) (lf 53332287348761) (lf 53332287348761)) (node (lf 8121147447) (lf 7748515297854340235284) (lf 8121147447) (lf 8121147447))) (node (node (lf 1794203) (lf 107214866432024) (lf 1794203) (lf 1794203)) (node (lf 46734412128261) (lf 117653515894808) (lf 46734412128261) (lf 46734412128261)) (node (lf 12987084341976316444704) (lf 9150548943038434689100) (lf 12987084341976316444704) (lf 12987084341976316444704)) (node (lf 16443613373) (lf 108862657576996) (lf 16443613373) (lf 16443613373)))) (node (node (node (lf 2483101701) (lf 3227941) (lf 9002902918560800620594) (lf 2483101701)) (node (lf 1368201) (lf 107214463991860) (lf 1368201) (lf 1368201)) (node (lf 8634058124478159274122) (lf 1008905279020367916) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175145191) (lf 129751499767816) (lf 16175145191) (lf 16175145191))) (node (node (lf 13624254603) (lf 3277139) (lf 8707746011679214305340) (lf 13624254603)) (node (lf 92487031319405306755432466) (lf 927851485340483656) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 48933972369477) (lf 1080959575597416494) (lf 48933972369477) (lf 48933972369477)) (node (lf 13577380161132323242088) (lf 111060070252556) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 14161191059) (lf 3383707) (lf 8707836091368343273546) (lf 14161191059)) (node (lf 11585104750433446281242) (lf 1116971880478343184) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 136904298930391) (lf 7527172407557188288576) (lf 136904298930391) (lf 136904298930391)) (node (lf 2039929) (lf 134150351650836) (lf 2039929) (lf 2039929))) (node (node (lf 12684796045) (lf 136352529055768) (lf 12684796045) (lf 12684796045)) (node (lf 56630687948871) (lf 1008905279020367896) (lf 56630687948871) (lf 56630687948871)) (node (lf 1892581) (lf 1117012562409111636) (lf 1892581) (lf 1892581)) (node (lf 2105591) (lf 8707854084876131860516) (lf 2105591) (lf 2105591)))) (node (node (node (lf 13221666949) (lf 3408175) (lf 120958896275516) (lf 13221666949)) (node (lf 129205167022219) (lf 100066497560630) (lf 129205167022219) (lf 129205167022219)) (node (lf 130306960629963) (lf 105558753935404) (lf 130306960629963) (lf 130306960629963)) (node (lf 8255283307) (lf 6936714439023520940044) (lf 8255283307) (lf 8255283307))) (node (node (lf 9887797121270329483268) (lf 3244381) (lf 8707908141265799938108) (lf 9887797121270329483268)) (node (lf 33538661834789) (lf 1008918477656555596) (lf 33538661834789) (lf 33538661834789)) (node (lf 51132995510293) (lf 8043645206227906461748) (lf 51132995510293) (lf 51132995510293)) (node (lf 7852679219) (lf 8707854071681992327180) (lf 7852679219) (lf 7852679219))) (node (node (lf 12147925139) (lf 810737552788455440) (lf 134155183489116) (lf 12147925139)) (node (lf 35738221977645) (lf 7896017190651223769104) (lf 35738221977645) (lf 35738221977645)) (node (lf 121510733439179) (lf 1008911876090396736) (lf 121510733439179) (lf 121510733439179)) (node (lf 9445854497302812360920) (lf 7969759141945038684196) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1319063) (lf 112155286855724) (lf 1319063) (lf 1319063)) (node (lf 8486466157489772093634) (lf 1080969471201902616) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7315726437) (lf 6051198663690790535176) (lf 7315726437) (lf 7315726437)) (node (lf 2105537) (lf 8117459196424061763622) (lf 2105537) (lf 2105537)))) (node (node (node (lf 13356032135) (lf 3408193) (lf 134153707094086) (lf 13356032135)) (node (lf 11068532865973856059404) (lf 963872585778118714) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1504262753983479878) (lf 113255335444524) (lf 1504262753983479878) (lf 1504262753983479878)) (node (lf 62129722466349) (lf 7453250294686092181516) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 9731956871) (lf 3342691) (lf 134153572876356) (lf 9731956871)) (node (lf 103915996881045) (lf 117660831105108) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804250415255) (lf 8265069185507607035956) (lf 135804250415255) (lf 135804250415255)) (node (lf 13724918087124272316468) (lf 7969795161945964691476) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 13745439023113) (lf 981891930814890000) (lf 13745439023113) (lf 13745439023113)) (node (lf 175930450911264) (lf 1080943082922999824) (lf 175930450911264) (lf 175930450911264)) (node (lf 53332555767885) (lf 1008916274136907848) (lf 53332555767885) (lf 53332555767885)) (node (lf 16846250203) (lf 127554355527716) (lf 16846250203) (lf 16846250203))) (node (node (lf 12953329809) (lf 810743601377476654) (lf 12953329809) (lf 12953329809)) (node (lf 12101532535098123534344) (lf 1008919572671741976) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 15906676901) (lf 7969759126551875895304) (lf 15906676901) (lf 15906676901)) (node (lf 3383707) (lf 7969840210036866383914) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1204359) (lf 3424537) (lf 107764085456946) (lf 1204359)) (node (lf 1026919682161262724) (lf 981891932828155950) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 99740291233316286277107722) (lf 963865983540641836) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 9076870068535266164902) (lf 8560172030501967134728) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1006739467) (lf 3195211) (lf 134154915053656) (lf 1006739467)) (node (lf 16174817455) (lf 107215269298240) (lf 16174817455) (lf 16174817455)) (node (lf 102158438020455122562727954) (lf 819750795330633774) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16175194347) (lf 8117414146134136815628) (lf 16175194347) (lf 16175194347))) (node (node (lf 10805715085) (lf 3309941) (lf 134153707094086) (lf 10805715085)) (node (lf 135801968320663) (lf 1080987068958376032) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332287332425) (lf 7527136375461634375738) (lf 53332287332425) (lf 53332287332425)) (node (lf 7986798647) (lf 8707745989688981749780) (lf 7986798647) (lf 7986798647))) (node (node (lf 14698111115) (lf 112161125400600) (lf 14698111115) (lf 14698111115)) (node (lf 97926681115943859833552900) (lf 136347495268376) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 140752589652184) (lf 963883575726997582) (lf 140752589652184) (lf 140752589652184)) (node (lf 1153058959936815292) (lf 115459727441956) (lf 1153058959936815292) (lf 1153058959936815292)))) (node (node (node (lf 4630618117) (lf 3162407) (lf 118759201898546) (lf 4630618117)) (node (lf 15637717129) (lf 1008913530995081268) (lf 15637717129) (lf 15637717129)) (node (lf 42336231399437) (lf 900819985864507436) (lf 42336231399437) (lf 42336231399437)) (node (lf 136905372803301) (lf 8707908112678497615880) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 13624369291) (lf 3424597) (lf 8117477222917199183932) (lf 13624369291)) (node (lf 102816485367955) (lf 963880284506996808) (lf 102816485367955) (lf 102816485367955)) (node (lf 64327672045651) (lf 7379517383576880857140) (lf 64327672045651) (lf 64327672045651)) (node (lf 1657395039200723048) (lf 115458116829196) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 14161240211) (lf 3539327) (lf 9003074068540780544074) (lf 14161240211)) (node (lf 138001394393267) (lf 900799095143497744) (lf 138001394393267) (lf 138001394393267)) (node (lf 136354476007638) (lf 918839882737614912) (lf 136354476007638) (lf 136354476007638)) (node (lf 66528306077785) (lf 8707809040083765051412) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 846764701211852940) (lf 98960543219756) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 98531217785703672605851654) (lf 900819985864507416) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1876131) (lf 8855446079352376918102) (lf 1876131) (lf 1876131)) (node (lf 2023663) (lf 93469628776486) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1543577607) (lf 3162419) (lf 111063828348996) (lf 1543577607)) (node (lf 1053944578863022218) (lf 1008913531129298998) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 121509793800333) (lf 1080969471201902636) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040960235) (lf 7969732107153134878732) (lf 16040960235) (lf 16040960235))) (node (node (lf 9731940485) (lf 3375457) (lf 7969885260326791331908) (lf 9731940485)) (node (lf 64324987412517) (lf 113260637093966) (lf 64324987412517) (lf 64324987412517)) (node (lf 102762974726248130400632852) (lf 7527172400960118521908) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16846332147) (lf 6567779561946705330196) (lf 16846332147) (lf 16846332147))) (node (node (lf 1677910035) (lf 837759150552727568) (lf 8117540285406610391122) (lf 1677910035)) (node (lf 12685107381) (lf 8264961079325340647440) (lf 12685107381) (lf 12685107381)) (node (lf 121510733373595) (lf 9150593972437638709312) (lf 121510733373595) (lf 121510733373595)) (node (lf 1153058410315186392) (lf 6936777502612443775012) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 1237135) (lf 10939433004) (lf 1237135) (lf 1237135)) (node (lf 8486466157489704943750) (lf 963880277192015896) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7852630117) (lf 7969660047360073564168) (lf 7852630117) (lf 7852630117)) (node (lf 17248952545) (lf 97867943788586) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 13745036271621) (lf 3522881) (lf 129755928952906) (lf 13745036271621)) (node (lf 1360147563759878182) (lf 1008913531397734458) (lf 1360147563759878182) (lf 1360147563759878182)) (node (lf 131405532717255) (lf 136347495596076) (lf 131405532717255) (lf 131405532717255)) (node (lf 13429734148749316948012) (lf 8707628891700623392780) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 13892706443) (lf 3309929) (lf 9002956971651933814852) (lf 13892706443)) (node (lf 846776247694688404) (lf 123156241842260) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1108004270019068102) (lf 1008905279020630068) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 13724918087123332661300) (lf 1212436) (lf 13724918087123332661300) (lf 13724918087123332661300))) (node (node (lf 84628054144109948558278664) (lf 1008913528579162128) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1597507) (lf 8855446040869469945872) (lf 1597507) (lf 1597507)) (node (lf 15101305051) (lf 9150548940839411433544) (lf 15101305051) (lf 15101305051)) (node (lf 16846332125) (lf 7969840206738331500580) (lf 16846332125) (lf 16846332125))) (node (node (lf 303139) (lf 837765199141748782) (lf 303139) (lf 303139)) (node (lf 128107668906183) (lf 131948912214040) (lf 128107668906183) (lf 128107668906183)) (node (lf 9003074085041038983332) (lf 97865662087176) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3293449) (lf 8560172049193664806954) (lf 3293449) (lf 3293449)))))))
set_option maxRecDepth 524288 in
private def p37195 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49c2939c771069949c60ca81c4a4df19bc060825e843f081c2fd82f3043d49b62ed862ea2431aac35385d2a207080c051824ea1bf1f7c2d34ed79dae440c1f690de9daf0fcc1f391209d7314c46be4ead8a3a145c28d8d829d4b3a9475c8ead087a3b5a75ccea51d7210ec7574ebb87e6176c1ce4eb988823a9675d8eb9088e3a92935c7bb0f6a1d7a884c443087e4422934c203015e093a427c207109d222e46e888aa4cf04ac02082e9098e478442ac81702a1206646e88188d9b1b3436387c0909f014410f481b90e6206a426c1450605210e2908596902303ec24447638fc207ec1be471b8fc216920c4c7d70f45059e0f687cb0d3603bc19588df11ca24dc489882710aa24d4408891124ca0a0c08981150d7a1afc122860700c2028c019865b0bae093c427884d11ba248c3f688f1108600442da822502ce1c6c0e987b303121d8c1a652658d3603bc14052638f961662930c5df0d01497e2f1865b0406028c8fd824d23a220ca92ed2350fa21f0292bc7e124ad496e14b80bb020a10ca92cc0af0499217e497885ea4af07ec2d3525581f6048a929d2530bce178c88852539f26177c7ca5251a4a243d42f2915ca4a3177c2f090f6a49f1c042e9524d828212ca925c7fb11094926285851717d1491e01c839aa48b0e2c038810507bd490e877844b1d81490605b8430a47f065c0c98430a47b466c017819103c148ee43a9239926e215291bc7cb0d3211f435f91dfa3be229a91ac76d0ed6174a919c6670d5d48c605b8432a45f48b487a922921c548b6916843f087a3b1a916d12f08963ada915c76f0b0e1e8a914c445087a3a9a8edc10523b5489e05b8434a44b386c71b844b1b9d488e91190f508923b1a911c447089a3a9a910cec322aa112c878521f8bd6198c348521d83de485c90dc599243321f4473c8e911cd485e0f78376a42b1da40c78336a4271a7c3e052118dda050416741c98dba174c392870e838f071c0ea81c8a3ff16d48ff8680a41f177410b520d8c16019c1e0520b842a48260438931906a1fee49887fa8ec31dc43e0475d8ec21edc3ae52078fa61e72902c905106d480e2268680a4031f9444151ff920224bc47651fd89b21bf28fdc1ff007a09cc10c51f98cb219f28fbc047023a039a8fac65b04da19f28f9c1a3035a07828f8c39b0d02221c482c92312091fbe44587ef23df20ec10a47eb8fd6247437e51ed8e6605cc19251eb8bca010c26d839ea3d3173c2dd91e788be0ec28f2c6eb0ef60b428f1c4c70256054a8f0c5e705d208628eac73302e6140a40bc8391216205a8e6c7490e9e1f028e5c053075946f622680d6a377208c474892aa3671dbc2b446838e9a1d543e0467f871a46ca2d5c6830b5619fa8dbc65908821a028d9c66f018210ca448c38908060eba423c5af0c59210605a828704b91fa6099813103c1001e00391bd108200dc3f491d3071200c41d880370bea3e9a420d1bd0fd246da41fc4fd0e691fa642391b308c2422a040c60723ba18bc8ea883e800f03bc04080f101d200dc01a91bd23763b948dd8007236e0e2401b80310012000c8e6843908aa3e6c32c841d113e1fa4420889123ba472c7a78f97041201dc0d181ad01ba47828edc6ad0911473601891ad0ce647060dc81b70f4946be356848c8f4f09ac7ac43ab87120eaa003d1cd237600dc7d291c10bde0e240188007235d1e963d287b50f4d47368dd91b6a323083417a9190a37746a4423803123b610e422a91cd23ba21043f4889f20f2002400191baa3c30784098802e908f00e483047f38fe6211a8d9c03123b5001e00480070002182c11183bf108a225e46e8896909346cc42451df926e243244ec92f1139223e1c483b08fcb1f9444751dd800e00043038222a3b70e242fe83b0a3b300cc01a8e48a3af223c8eac92f11f1474e2308fa6a35b0e248d651d1925e21228e7c0070006196c12651cd846a3f2245bc7eb116d472e0048001239318141df51c788ba0ec28e2c62f11f71fa447d51c38c5e16c437a51c184723d3a8dfc7e9112146f60198e88a377196420e51b987120eba8dbc039006e3e228dac89d236724bc48051b1926221028d7cf9707f60eba8d6c5f9076146ae01b80331cb946a611e9088a34f24bc41f486390c6248c42651a5840e087a8d1c6070c5d468638a84eaa33f23948cec9131021466e0b68171005d46660b7816b005d465e3b78d25832e15a23fbc0ef02291fd634d87cb01de07b42cc88df11ca1fdc3fa88cd102224442aa8113088a1af2691c08f012a00ba626c5230a42142c6034c4b9a460d5c1a88c4b189a15c46244d23a32e348c1aa8c5b0ae23172691cd250ae2348a8cbcc57232b0d546905193a32612d42649062a327419425e908ea32304d437182cea31f075c0ed81c4a0fb463c833843f20f9463e221844920bd46365f98d9b0a2e365a8c5c193032e10d28c4c44b2159461e0d381b103c14616828902105b642328c1c20900461714119518183b207740e2517d89aa12f484b4e2387ca0fcc1f78e22842b07fc10a5029a05245f28bfc135005e173c1685029a0520b6c1728f5ca0533dec16b9028a2fb3da480e82df20b545ee8108f6f22f30b5c828517780de01cc0f0517580a645d2721c4b709923cea6e3d1771b8e00cc01b8e429b8f45dc6eb803d1b8d45de01a803b008237228bac4550761) (ReplayFast.packedGroup 6 0x20f44465335810614b408b9333a33e166a998d23910194cbe3b484190aa94cb61b992db03094cae8cc8326a65303cc23e53278ef615b2974c69925d14c96078847d07da1afa991c5bb059d4c86077931f86ea4bbc089531da5be1af298dc2731cf14c660c7876906714c5e73d827320314c560c78554a6270b1419053118bea0ea2987c16503094c360fa858d0b494c2e0fa93098b161692983c1970ad54c1634c847aa60718741ee530183ba048a210c4210ad54bfe2f1827323f64bf69028680a5f707e42d24425884a030a97cc1ed01e21a6435e891511ce204c457859b022a11f4284807b0766103297bc1a10ef615aa97ac3c5090d1eae1e2848b0f7e1412360d25f17751aee36087ab0d75340e0f78d02a5e71f341ba52f1848e0a02977c81310f9340e90d85771a054bb63e78374a4371f3c90d8374a5d7007412f52e981e211ea973d19d02294b9648886bea5c71dbc2b552e18d320ed423e52df90fe245a96ed2d30b354b6e411887ca5b3147c68152d7837a169296ac59925a7239c48a5223a4460452968c69d05054a8e91186bea52f22dc444529591c623142745285a596499e8cf8114a4bf148c681525b80d201ac0f052598fda20ba927c1d311e9491e08986bd2447205448b52218d46122a909c6a30d9d483e1e28504a41703c408a520382821bb416851fd841a4a128f8c5f3249d47861c091f0a38717648e147f58ae61fd28e4c715254546f61c6925aa2ff00dc9055109a5524a52421c7c710853aee01d91bc927f177c8fe493d8bbe480a49dd223244124e6106917e926f1114884493380723aea497c76d242524a6104929687630e341d8492383fe499a48ec27324bd244e1c0924691d3197492c48dd87064722469c04123c122060ff920e9083082c420421183fe0842127c203049d0936101824c8fef07ac3fb43bb87060eea1e0c38307810896100822484470804111441d870a107210bc1ff042d084e0ff8212843307fc10c42b7840a0ada1cdc38107350e661c08398873f0e041cf449d870e12721dec38307790efe1c183be87870e0c1e14499870e1262250c3870941126e1c3849a90572204415487f910221fa412c88110492056440881483a723a40e948af91d222ba439c8e911a5204e4748812904723a4411401190e6004241ec8731079202e439880a900321cc40047ed91ba1fb246cc8dd11b1202646e88089173237445c491192262442456c9131159226e489889a90b7244c42d48539226214a45fc929117d231649488c4919f24cc46748bd926622f2452c933114921b6499886c91e724dc47947f1926e1fc2466c9371199230649b88c0914f24dc453486b926e21aa432c93710c9242e485891c90e3242c43848d79246235a450c92311412016491880491db24bc47647e3925e1f8a459c92f11651ece49d87b2926b24fc3d948f792721eca47ac93d0f6523ce49a87b28b6b23cc2da48f191e216d2477c8ef0b6923b647685b4906323dc2da482f91ea16d20e9c82f03a520b641681d2905720c40e948279056074a3f8c82703a500463f880108fdb1fb400847e78fce00423f1c7e300214b3e2378434a59b015c447441f870a107a20dc3850835127e1c3849e9c87134472152bb84164aea8e3c389238d4ab60f792ac875f0e241d751e78712479a944c38925114a2e105928aa4eb038c93a5287871e4a1a965c1ed24c5485e3e79216a4d31974934523f871a48fa920c38d24814936376924ca44f0e3491351eb870247aa8fdc5e323f5479610691e4a4630e34918520d870648328f4c05323d1472e1c491caa59317bc44851978b0e465a12cc20b04b10976105825c84b7082c12d5175871a45d21d6c38907590ea61c483a8886f0e3421b4431871a10c2217c38d085d12ae1c784aa84670824119425f8416097a165c20d05950b3e10682ce89670e3c25944ad871e12b21eec38b07b90b4e10682d2859b083416642d1841a0b42130c20b04c10f7e1c583de87b70e2c1ed43d787160f5a1ecc38b07b110ce1c68432886b0e3421a44b1871e12c28c5c38d23154ace1c592b2a4df082c9375211841a4842963c05723594b160c092c391c6207e494881e905320a40e952c180860e7295fc869119323a446448679252219a037c06f03c14af6445891ea5770a2405c825ca573186c3098758a38f17d48e352b78d0a1a2c2e952b5833e46ca959c0770c3a0f7a958c20d0ee21dac16952af820203f4017439d87020e72956c7cf0b2d4aae94d86cea5534aa425c84d3099e3c5a954d2a9098e130c78c52a99e72136c87c52a78ede161c3d044af871e12ba952c4c721f54a8e3e392a10922233446789371266237c4618843039613a2946c1ef25194a860c787690922154a94fc77106910ebe02683aea53b14a4290850f18054a6e350869f0ba54a6647189279252249a94bc28704b53af621e844b1d794a567909107097643fa949cf49221613148b352918f6e1eec3ce44af8dda12ba947c72f07961412257c141095d4a363e7859724320dd2945c38d0cde174a8f3c05323cd0ec622883b0a51301641d85287826e12c2942c2d3005e09440ce834ca507186c30b87c0856b081415a5281871e04dc257527f8ee20d2a909c7d3242549f63eb837ca4f70e3c2575279811223fe47f87ff91ba1ffa93bc0ef050549d60f883630b1e)) (q (ReplayFast.packedGroup 6 0xebaa28c90b10715136203944ca89f1b5c37d544d8bde0ebaa25c6e1250d4a5626b84c5252a4ab2a0cc51d283151264328874a88f1f3498fc1eb263d51162e183db2887129c283536f8dd64dbaa20ceff211a0ba47b7543f80820842a1ec7b70a094e16310938508214dc60799370a877059427553c983da03c49e4859aa873038c0f881c4a86f0224a1ac931042d50ce0d0877b0ad150c63ed875aa85f03d407b802ea85b1f6ca1253098faa4c22a15d2ef06ed1c6e0fd871aa85315cca13c419225550960fa85a2a84707e42d354219162507e43f9216a83b1f3ca0d53a183da4e82a0dc1ed0b3550660b2871509d1505e41e8830a82b0ab43788306a82717a41ce5411a33200bc15d8324a81f1a6435e431782c61c5c18b4eb98a3a14a46d74ead9d5a303c5f0851918053ab67568eb91b8150266458c690a622e6a9fed3fd1802147c5f25407a81214b4a03540d82e6141a9a1c1e92685502e0f48184a81350246bf852f17bd502628a851717c9501e2958513180d501638a87449887058c0b28c42a807058c9fd5401832206fa873cea5126e439c2259138827f14bc8c6413b827e04ec0f05137a26e3b4c21f9104a7ff14b42918d7aa7fb14ac2908bdca7f71f1c0f4852f26854fe60ca835f037d4fde0ca81e0a7eb06541a653f3832e109c2b553f181064e329f7c227052d2d6e12e86a516b54fb63568105091510960c980ff08494eb60b493aca7d70d4c9f4c24726314f9e1789366a7cb06bc3f453e385aa4f0c81452ed80ae056a19cc1ef048e0d4c3b4818f25da0ce443bc86d10ed33e605a885090a733e41cd48518cca097213bc69b06a6091c13b885110a648e443d8281039a4bca91dd23b0501497e1b1925ea7c307bc976534b8b064d2a9efc19524fd4f76371870ea7b707ac93287cd24724f6643a8376a577077495d834ca61b1da4986538391e64e0a9ebd19f02254e763e581ed273920b64168112a79f4f3c0cd82caa7ab018411253d3810606129e7d211279e0b329e8c2d123ca1bb42b453cf8dd615a29e6c04901354f2e0b58320a79311ec9e3c8ad11c94f161579214a78704d416553c182e614129dfc38f071a159a986c24724ca4c3419c53ad8e420c529a9c429033e15aa455d35311554e4e41588b0a70b01ec08a530d90da215a413c81f104d343e030860724b1343647d88ee9a13062c19b4d039016223267cc62f110b23ec4424091838e46040e28091024533ce0fa930c81230124048939099bb014c8e34ccb809a0eaa61dc81f10f20dda5adc66f0911291e30c83dc88431dbc2104a458792121a360cb5b1a1e4d3c6868b5b270a038c679811901be03649d68cdd187607c43608a47148a19dc67c8d0306a6332c0ca927f24e64efc2b98d09232e4e4c0f053bfa2aa19949dec29b04b9340e5ad938501c633cc9d68cdd269e340c6864cf996b64e140718cf3187619dc9d68cdd269e34343e781ef023203142b785870b32342447088e5114a244422786bd082e1064349848919f14e165ad8d0f16b607c43608a47148a4e149de939503894ef69c293ad19ba4d3c6868c3b16b607c4360856f268e0d4c665819524fe06fc09a93bb8092056a687c2a71a1d4e169a78d0d0f9630ec5ad81f10d82048c92a80e9230233e42c7858719e6342433b9384a773098c72e53b7832e16040e253b58b721724387404b80964ece2fb91a4a763231447153af8eda097a5ddcf5504e2404a5add3ad19ba4d3c68687cf16b607b45dd53ad8d824eae0f9927ca75317b438753a7a33e4d5a9d2c8cf11c14e8e0fa858b26194e860788112a73f4cdc1ce539d8d3203c4923539b80f6103a9ccc8c111be166a9cbc54509fd4e560c881931a4548f606f923ca727466490853918322064c017538f8cee1af29c6c16303094e2e0cb81c4a7134a9c0e193878dc24a029c2c69908324e12416d19d10594e1635e91df08f522a646788a8a707243435e480f901e045292fc19524e52eee5dd938310fa239c92f859aa707485c66e53818b364b0c0c3537f88da4df62fc870ea6d31a6c07788df11ca48e48ce891124ca4da408947f5831e1da43fa537b8f6e1eec3d153798d024dde4058908a6eb1cac3e0537388324dc634e847aa6df1b9c3e0536d8d3a0a029b5c1f324e14da613686bca6cf01548d253658c5e4d8e47d8834a6c321f49afc8e70b354d7601f80d4a6b71dbc2bf87a2a6b303bc34d9246a6af03bc0895355a366484493f530d8fbe169296cc66504b532762fc91b88d831b0415386c1193a1f7c986521b90e6154a673c1eb019a4c7a64ecb5b193a343244dc89b11c932769aa8cdd0f9e07b41a792ed10fa239c2cd8509115e204c36087d31876327467c80f1263e0454066807b25b233cc673868d0c9a104c36783b30d2611f264ecc3b0d820d3c0f6935519ba4bb443a886b243615bc3e7935719e60334990829d19394d5e61d836319961b041a7934b1a120a743b4818f193a091c19c5355854a1b029a9c8c509d51b069a786c0a6a30154121534f8faa4c329a6c08302291b066878d0d06d21f2c66e81ef069e4bcc43e88e70d82166a9a5c76f032e10829a4c1f101c6026492a534783de486a96ed2dd0d794d160f680830a5a4d0e2cd92c303094d0647d8902a67f1934909533d882e11ea99dc05307554ce63ea858925f5203e40f880ea66f) (q (ReplayFast.packedGroup 6 0x22143165077827649ea45cc1d52601054640c88b902a2147424e504980ce088a81dc27311a540de30883daa00b172412f4fb1901247ba018c04d00ae00c46ee43a58f7e1b3a018c3a5009a01640188de69f3315246c64ed1a3c6247e40c891f0df900c60188ed09ecb19943484ed19da20ba4a5f4851850e2142768c5e705d2541a75ac5dd0429390633184328f272fa42978d8e874f19bc21a43a5809a38e2096d36304290326029804d00b2015c2fc85f5074e0e942f780c900260054018812d098e4232312c7930f810ef6052844501a104b61de8f3281430e1c09680a10fc50ef66ee85d51c920ef479a8f370b7217542db8ee51e4a10d42198273042a20cc3f284711c5612fc25c86251e4538fe2a287270a7918961ee848108fe3cc4797855f0aba13d427981e10f8216743e88544877b3cd477284450cb209cc1ddd2fd04290326018801500260eec0648dd9077a392224cc60700c2088a1decf350b7217542db8ee51e6e09cc10a8837120a20cc0ff83870daa0ef47928659088a23b433e86251ac90ef636a8273042a20cc45987e5086a10cc2a38471093e126400684e307ba0ef47914deb85be3bd220ec0a50cb21072064c0311bd60322715c60507da018c1df4deb8baa3dbc6e9c12b05d2519255dc7710f3d22ee30393d481930324764481b8c0a0fb431740c98192457224dd1b10fcd032671c85bb0b7217542db8fa9025600c400a801303fe09cc10a88331076227445987ff295e0b5416e82e30192002c031907707b60f7423884e3093a126c2d98547086a420420ec4450839032645987e50062005c00a8013070e1f8c05180a510360b4406483ed11760f74271849b0a8e10d484048bba00a0cec85c40c99aca0324043481b802a004c81d84350866151c238849b09c60f7481b83bd87da23721ddc5bb0b7216dc0188017002a004c79983bb22b6175436a83bd22de3ec476881ff04e60ba4a5c88d2877b16e42ea85b70062206c7dc8e3f1db20ba445d86d5025600c400a8013093a127c271854707ba10d4891913b00c602941de481b8baa206c76248bba94622ea1dec2e903fe1b5409583870fc6004448c88bb0779206e7d284a18daa04ac0ff827305d2234c41988391166242c1dec49d0df6138c39b85408777142424783bb07ba138c8ea881b077a38fc250917290373b6c6e984a182fa12821dec12b103605f472083bd1bd5206e09584a11f76206c491c85523f5206e16a82dd059e4122250c12b0daa127445d881b02a20b5417082e9059e3d921ddc3bb1d6a3e6489191251c4a09cc0be8922877704ac27283bb07d638fc7208deb1ba60ef636a81ff04e61274a5688d287771394284848f157635946ba8bdd02fa38fc7208deb1ba6111413983bb1076234a1ddc4e509fe14043df81df077610cc5ee8f2902fa38aa1ddc8b9112e11c424683bd077610d400685b10a8e1282a9dc7bb0f6e54e6386879eaa6f02fc060834ca81b1ccca06553587ae0f7c0368414aa67011410c4dcd807a00dc6e65529825e0b5c15b9529043154c617a93dcaa5f1b842ab9286aa5b1f3c2cc552b8bd2011410b552990be20caa93c6d70df95196a328152aa4304bca9055258bd2011410a55238fde0e7aa90c6db093d547e21e86590d01547604e8260aa3721fc49649079216241aa8cc7c92a2f1d14496887f06ed54563e48376aa27152424f47f38fe62232a88c2cb059a005c2dd91a4aa1f005c01280e6aa1b196c33e550b808e026ca84c01d01cd541e36a84c729715416a518920aa07018404455018daa1bf2a53c45b294d53fe1398214a9fb196c49e54fba40a19f2a7cc3ed29ad53de04388ff0c5951ee196947aa9eb181431654f38dc249ea448c5ed112153c610b9337073553be37085d2a9db1d4c32854eb80720e749258086a9d317ec17e91a4a953096ca548258a9cf1ffca6b54e58e121d62463c8ad118d538e0dd8300a9c304bc3f154df8b6e170434854dd826a0b4aa6dc165280a46ee8dd8180a9b3198c91854d780c60222a6ac03f0736340ca3a54d38026007c0ad54d1a73e085aa67c2cd0596170c00f8232a99b028c06854cb91f618b2a64c83d0429531ea28893ea31b3434317413fa31a365409f8beaa98b004c1d6518d89c6463428a851d17dd4d7e9af8868a98721949ec54c1860a1e6417f54bf8bce085aa5ec3c10b62127244ac8b7112952ee2ee9365110152e63f58838a96f179c16f8216a96b08e4209493192620852a59c0f303a552c68df87e6a95f20ec40c8152a95b22e441d54ab8c3a01dc11954a98b82007411954a78cc6489aa52c5e3043248148db54a3907a085aa50c0a5293f20ec40480d4a93b13b4a4dc06d07b95266057865d083d525e2fc91e6a92b21a44118180a9271184447549188060ea2a47c403291b17bc1d4548b82821bb41695489880e521e02683aca90b17bc20191caa90717bca40c053111d4b2602b92c88cf7241433d547f842251cea3980d0a8fb11841d6547b800600141278863056d51e637182cca8ef17dc427547581460352881c32d0cb6440aa39c805106d51c605a8258a8df17d422e83a8a8db0fb4302946b80c60f02a34c5f9075d519e020815128cb205c10b546387ca1814936546189da4a02a2fc4ed07fe517630883dca8b71b6c097849ca8b30124a2bc13702b551562fc9453880a) (ReplayFast.packedGroup 6 0x429c70683f320d54cb60f3932cac5b117c1d5555d8f8e5572b15c4912731357e2c1879c9ab7388c6088dbd0a4637125eccbd91abe148c6ad562980c257e2b05c7c903ce582a71dccdb2c1e342a711ce23181a14845ff4e238a5e14a46dc4e1d9c76388c70e562780ea13d41ee5625867a0b429fed3ff27f9588e0f4852f0e2e058c3e3859b11c6588640f8867124e574c0c082e10e89587e0a58b62ac3b1f1c0f4852f0b353db67b58f6d1bc5586e5cd8515172d5866297851d1901585e5cf8c8b0a2e3212b0ac43d1225584e2969342912f211444b920cac23111423d530f8a3a4c3ab07c1ef2bf944fe00a913eac1b1474906560b862e51241b94f6d87ce3db2b04c7b90f7e1c2c32287589137226c2cd43c18fca0f0235bc7c50d6d581e01a8de4ac0b14ac5c75603a58a166ab00c3b509d557fe09a82ceabfb1f3c9b093e091ff23fc043555d8a5655742cd55fb844e0c9a06bc7170e8d034e06b800301a557e601c80872496244a22cc45924611ade38b86b70e8e249c48755f7911655e2aface99087a3a5a751c43f1d4557ce05a80e6abbb1c5c43295dca27f007404d4edda22244fc21f8edcabe304e4167558d80720fcc03084992b1a021aaf7c1f1037d57b603683daa10342041cd55eb82a6003c06a55dd924a1d12ad9c0372b653b462638ed0aa531b6ca944923807a248a94ac50b2529536e28e94daa70307a49c0533583ca4cd2967c667259d47862f091e0abb31cacaec48d7897a235aaccc5712b3157162ef86f4a2df14648b753f183ca4fc296bc1f525ad4c860f59320a39314548e455b7899e5772adac60d2b894a76adb95b4989b4a7462655a983da56a2aa7c5e92a9d4e6628a9398a9ff00f4a7f5555807e5552a89c4c12a2540ee0ff903aaa3f1784a8f510384d6440a9ffc52f27fd4dce0799372a65f063c99755e983d64d5aaf1c5e92bc5578613695e09def05bc77b55e7806e3ad26e6c0451b99510e3959442a7e716149f953b786ca4eaa499c1f5276d10862c1842087030e0449948e9840623a2469c1ff11a5579607d9220abc701141cd4fd58c0a181c7ea55798bb655e26e9c4c71ba5578605195df8cb60932aeec5e507e20e72aedc557086957662e885cf233600bc1e68504812307c404855d7809217e41fe91b8a7831ccc9e055d58c1a183c3e054898bde52228e5c5ef2395574e38b8314aba3160467955cf83ea1682ae4c7732b91573603a83d8ab97076c0eb81c0ab93065c25185850ad1511600f816d2889571e3338436ab8b197c2f585d2ab8718541ed55c18f7e05c42828f6380e2078277bc22d064d11e607884789dcf3d8c77b82d71dcd3d8e17182d91ec556fe0ad81c0ab7b56f4adf95b707da43caadfd5b51c3556f6ade95b51c3156f6adb90daab7704a4a3255b98c0e088a6f5cdeb05ba0ba48224deb9bd63cdaadbc3f307ce446aadace3507ca3882ad9c931010956c69b782d0ab5f03ec0f0559783ce060295fc4e9257e4eb24d5c2090716187491a49a9935226ac2e955658a2a565a46bc43b0a92559445ac57b11ae22d26e0c1ef03ce303a626cc4d181e31342888dc0ab5b19bc060858f0b0e10d2992c69901e221f443d8813115e24449928114ab571a942e955a981de4f5c965521d8f9e4872ad3c0f10d3211f23f0c1fb0fc2168a2afc0bf0abe10d2aa7c0452a9d569605a825eab471ee43de879cab431f443ab559f8ae64b2aacec1f101c64952acdc1f306f9566628592a1274a1652acbc7c728094a262fe92889ba701046e953998f8e07a49cc9418aa2704aca89546580825192abfc5fd00b255faacac3630f4152b602094acab270f848dc5591898e1beaac7c01f059d56368d387f8ab1704d4ac4c04f02b5534602294d0ab0f02d412e55858cca2102ac1c80111313e6625e843b1f3150de01b8061286d52e6ac194b9176d560e28a852f176951f62fa805328f9560602991b8873322141cc557f87f246e2991c13505e24c8c9f3557d83024b6c1b9526d85f21e8a442c88524d955ee030917eaaf30fcc489557785ee17f49b355758e2e23caab9c6070c5955c6332825ea9931774a64556f83de1f3c1bb92192559340e681839aa7274e4c23d556d915e11eaab5c0f103da20169998114821b043440280cea38b471448d4db78a9236daab4c13505a1559e01e8214aacb1524a9055638bf60be48d255618dc604d417a82d0aa6717a4a994805900a021aaafc0670c160efa768c6d51da1524e02985f52925557694c87469d7314bc75c406580ca1f8aaadc461258d556622e95578bea4b32aaac43f073d554e00b84acaaa3170c167554f873e4cdca9954fd84da53f2aa6c0c10cde10daaa5c6e305a155262fd884eaa470114a915547826a056aaa2c325064e0af4aa1c22f0ba54db6079936ca9d30154a74523b81e61a7491d525982561b5492c4805900a1ff2aa0c7cd0d3207aca9fd2e506ed54f63e592cb25a74b4c35f55078f9a0dc2972d2e510f552fe498808ca973147468254af826e12b2444c39d0fd71fac444524d871e4932a56c2e9042d528e2fb9366a84b17dc9eac2f726cd4c0e331842ea60301b41ec51ef8faa478e2c69424a2df1c540b287c906ee21e440f88c5124e061427583ed0e8d1dee3bd81a1069944ee03b9302a24b4a643a2512386c249fa85cc7d90ebd1d863e98760a103)))) (q (q (ReplayFast.packedGroup 6 0x52eabb1c7090eb55d865cf852d18d95d7e96f92f2aebb091c7f155178f921c5ca8b50e7881e1054873853eadf75bec5fe4feb8a864212746d09b1fd63a348328f730bb65332b58c0db01c24662aa2d6d92a89550eb6c81732c8e5ac4aa154cd84ca5332b53d29f2d4e49fabadc1d703be048aa96c87d10f6239c488952d2eae371235cce2327fa360c35c862917c15d662978bdaac0b50242979604aeaf1f3435e575587160e24208565387160e2420648e1aca20b4a452c2d3060d113e22788a511c143a621f9078a1cf1854b294ea58cce174a49bcea521ce24dc226844921d15d4e901940c844b019c1125751828a0602947d28f0ba55d3e8259059087a413ab68c5752da15016a8d9404ae9b0b8c79b574ba1121cfc8464efb9df6407416e8f68a82307bc2cd406fa82201bc1195749828212c2ba3d0f7223e0f9c71c563fac7e169aba2c04701350f461e88078926324c40444d83a7fa360c29885291aed034e8778ec122523e8421f85e901a55d0e8468eff05ce4142ba0d36304250a160798284ae7f0f94a7a565182725942b9ed0a71d22112c834489b8a8a42121fbc89b07ed5cee2e385cd0d5d0dce3e48372adc30e2cb7057398bea103ab9bc16306215cd6276840eae6718541ef5731887e3c7ab97c6e3059d5b861c696e12e5b03ec2434d5d8f8e1f246ae572b81ee01e2b94c033006a392aa08c0732e1942d6718911707da453270bcef72821384670b83ef07ea384270bd0b507e2385ab93d0d321620fcc70a57258a5214746ba563197ba2f7c2878be4980f301c28d85310a4e36ca603d6311802143460357239c6243bc1f39116ae4338c487783f322995c7e9e08eacae3b17b4b66571b8c2a0f5ab8cc1f90b455c462db9710ae2f416c77d82e12039501e7928f35087a3c52756d4071d59345e0b281631a2d5aa6b5e96a8ae2b44a487791411f32452ab89c5eb2d995c462dc86aeae1f1784afc56e18b8a5b82b86c7bd0f725bf2b85c66708655c2605980b103c15c1e09e833d05955c1603883daae0719a412e5701855e4eb2b7fc0bd03c15bf69418232a4db49b43ce51258a424492b7dc51517f55be601585d109614ffe15c912303b60c926c1d3ff1b76149c6c156f78a5e14a46ab432982ba0ca2b7ac66904b55bce464887cade3106489756c58a525b12b77c40508c958860b187172c41208eae9886910ca239c41189251086060426c8744aa6b54d420556ed915e21f2b75c02107b55ba62639082adcf128c37756e58b1a0dac3d156e38b86172435756d1a65e1da4b684c2f985e106461a51bb82c61c5c8dd56df871e0e2ca0689e4ad6f0654b6f56a7833a0972b2ad6a7173e595464556a7ad4e5adc63d56e18b961abab6fc7bd06be4fd4b6b81beadbb14eca1156db832a0d7c15c834aadb308241068322adaf19a4ac356d58f7a1ee4b69c36b0f3d5b4646788f6ad9f069c0ac942f03c15b363068650ad97197c34855ab8d5256aa860c2c106953a8e8608ea3216d3cfe79f84b71e3d5b26b648c6d173e149c63f56c9ad9214c42948c64ad932e3c2928b94ac0305a4b0056c7a4864272b62c14b0de646eab60c2272d815b0e1139646ad830af419156bf8a0613fc0b883daad7b0e3c1c584fead7708341c786ed0ba55ae6327875ead6f5a9cb2a8b94ad6b26244c685d2ad6727cc4fa85d293db27ac4f685d2ad630af419256af8b1a1e82b56c52302ca4e64a0284c72c055aae3b4818f0aa53216b558c8b0a263212b55c52b0a323202b54d19b0a095a9e294852117355a96370870ead47041c0f051258f8e1bcc2bb9124ad43160c2b5569f86c61e7ab37c5052cde13fab4ec0b904b915b693d856cad3707a42bb84db25895a668a690ef07ca445a454d32f11524dcab4bc1e902c64b12455c0f302d222aab4ac165265920a6436882891570ed439088aaad27123ca065691a1125a3e83783e520c144968928592ad1b163c3d1568b8b0e4c1a8ddd1bb0e895a2619d825aad0f1f1c2cd5685804a007c08356838a6a437a962d2c50b295a0680883f31ff959fe0b98328acfb07ec984567b82d213a26f5cdeb1f523b941708f60ab07018ca369583010d1ade31486b6acf31ee43df8758acef0d741b382d0aceb225c82448ab915611f2b39c49109d159c620c9126acdf05b425855bf804a064cadf566d8572448a3fdc1632ba51f9e3fd87e6acd715ac2b2819b24f559a61ab960eaccb1f1cb325667a5b6565ab32c1e91dad598e3e5859aacc31f2c2c9535fa566103a76bc3170a5e4d7a70eced71c3950d66f38f8907e63e92042d4350109597e30294baacbb145c6d8565b808a0e7ab2cc06311fe53d2b2bc7e902e95956291852f18fd52fe01b94beaca70f143574827904e0602b09c7cf2c25594609e81e0ac9f03ec05980b72b5e589c243564d83420664258564b806e579c1f68063241159268d39048ac8f05cc19356458a6e1d7ab21c01f013559061b187a2aa730114a9c467b8cf620da8e7c9011212474441e91cf042941263059048ac7f075c282563d83ae169ab1dd0611c0e0f9c83756399ffa40041f38df4ac6f0fac88d5619ac32585ab12c13d2c4958d609d84b0aa731fbcaf154cd807a3ec4a6640d3807a3ec406941cb808208520c3c7bd0f7254e20c1c1870396060aaa7c4db2a9d58ce3e4932cac6314642928bfaac5f) (q (ReplayFast.packedGroup 6 0x3d02b2ed65d1b715c762c39286ae1b084ca2886fea9e3061496d836ea99b185423f95ec9d6f10ec75b4f5384ca3fca7a6c5e9008a53c2728ce5104d23d3273acf5304c609bc73a4ddf9bbe5332b70d145222a0fb471756d583f24952b40cbcd0a2e3502b2ed65d17fe30162858c04acbb148cb2e52d58f964b5435e52fda5fa4d8298dd40d0a7d3f9e32c865b1fcd37de6fb8267263537de6fb8e5cab8317741f6806321cd3a4e7bc8e9304ca3fba7a8c26d04ea3d426efcddf1eae09b472f558384da09cc7aa54cda0323b4c1328fb2a8ff13b40a152c583d24b12708ce112e4d4e7e97e92f2a6f35c44b6553178e1215121cfc4d5073d45be0f3916ea5fb4b7cbab4f539ea609a472c4e6784de098c73352b59d3a3dfc1328ff6a4db0cb4a945209a56a39028ecc5f52d9545a6a9985e9008a4e7a7d6c4b71f5944362f28fbaa1373bf478584c31e0141cea9993372bc53b163cf94970f453a962f085db1f7139b62ee85e30bd244326becd7d09b638f626290969afb41b4263906297c335f42888be09bf71c346fd41878f7a1ee43cf81871bf71c1494d4deda0c2381c1f990889bd35d646b74dd187ae570cbb88ec50ab65702470d6811be903de70990c907e642ba069c0f701325dfc06988e10f7a1ee46fd879d08de1c341d740f7aefe034c47080f722d24ce416a87bd0f720a6c1538dfb0f461e74936836105f61c3438296f51bd2082411c86171ba2594c752846a9ba35bd421c81091b0637b40848dd09bd310e408487bf04861834b8e83e12ca641ccbad846b07f6199c28285d3134a37b46f485e31ee5269662689a49bf7163c4704df784da3d526f0c06121cd37466e885d7213537466e897291d8237848064ded9da63ecc71e9019006637b26efc267262d37466e88ddf1bf637da6f4d1d91cda397c6f48f569cdb3f0c73651d99ba237a46fb4fc380c24582736cfc3299a39b26f4d4cd1bc200cc6f451698f721efcbb151618bc6439e01b9209042d41ce232840d161311fc91949a5934a2c22800c26321a93f667ec9105222212e487e4fd99fb212dc26791689fb345c426191609d8b570cbb8801f096103de06980f70e125b52716c27325f9389e37697489bdb028c132947e81ef238499c80f7013215126edc0411bb537562f1821681ef034c47093390a8a5dfc07b8403094b163c23740f791c2034c99c85452efe5d6c14d82a72dc214fc27183e1087204243df90e707460fe4283963101ea03dc07d97032e7650bc09284a5026e571c70b970d1d8a37542eb8ded1b9e37d46f0803b1bb937ee01d8de09bdb37b48ec95829bdb175c75980332002378632d826d01464de40684dd59fb238b46fd8de11baa37b47138385014a080c01d8067296248327ecd0752b0600cc01a8e4e9d8b382c83980631d8a00cc04387f90fca48347ec50e7a1ce199c234577f81c62382b7bc04129495b962f092529bdf37bc1338de29af735945ed85291add301e6038d7aa4db1ef43dc926c91c3034cb6a870911c15b3e3e592d2a487081c10d802e91c30a9c14d96e1054e0a6c47081dd03b2077c07d81192e760dac8c081bf02ae5b3a746c677211536ce1b0834c91c30a6c06981090f7e5bdc11b808f012a026411d811d02420904b72836b2daa36cc2a28d8307565bd447096d906464e5417a81be91c35b54382836b0f721ef43d1922b0f7e23840ab81a703c205d4b3786152bda11fc7469137a48644da470c7bd0f721e7c17f870511c15bde1b596f69f073e0c6cd577d8cee428abbac7cb2ee95bdeb72976f01a61ef43dc879f0f46061c38281f12dee048abbdc1e726c15bde0f882a70536525c06f80d9037206ac0f096f72e76466c29f840d00ea5ccab7bd5ab2d6f081c10682fe9b675adc17a93de97b32f64b7b8db29f072fbc2948d8e9d433a841398f82aef35de474d82731ef95de676390cb04d2404a4d2ceb913495b9606996e4aeef04ec25642778cee09dabbac67725b95dce123936cae4b598c31492d2ac6307c40914d7f8c521afa6bdd6312e4a35ec2888d7eadcb1ef43dc96e4aee31efc30a96bf2e355dbe9a7976d8a8a5dae6c190849e773cec2618f1aaed317a4b1457678bba53326c1d3fd1b062f845fe8525181d54b610e8690a6c31f341bb4dc18bd254e26d9cdc117a90c4e38b83128d6f4d8490b425b8412081c12140d38d6e1a3c99c84390536034c151865f02121ef43dc81f106d6038c93a858f0f4246040e3812304b61c2417e809904820ebc2a28db31d1937062908bd08d6f197c15386912c12034c14d82a3269e1adc04c8545210a36ce6c193fd17a91ae63e592dc8d6f0dac0f887bd0f7216dc2de85bf043a1c342f5830904861e841808157034e5b3c18c806e81a70dac0f8934f0536197c08487bd0f721efc069843901c649d42c7868f287246048c781c70246096c3d08197013208ec120870928960ebc2a285031d5a3a32069c29b054e5b841b581f1269e197c33981090f7a1ee434885bf043a5c44b04870d0bea1e8418483010372055c92a8d23046e02643de87b90f4215bc3df854501a6591c756908481a715142dd87bd0d260b4ca9b86b71b8254b435c93e127fa3b047d0826f01a51ae62a28c0f1b06421235bc6b903ce07bc5f08c0d17fa2f0429286b68d731f242a2908506ee4b7c35c4c019b66145c60057658c0e) (ReplayFast.packedGroup 6 0x166ac4bc69b312b1f2c96997c6a6d31f2c9b497c6b1273c24262906aa13735f484d5887b10e3b22c48ce272819623e2028ccab11b2a4c547802e934326844cf802eb117060c61dc1e718750ad609782b4b11317741095887a1ee112c8ae5885a1e6112c8ac58838cc610d2b2bc63b0c8a174a874d65703c139fe74490e920c1399673282631cfd620623397b108dd61fe713944b060144362ed910cb0fb112c7d34ecf896e133c767587ba0ca423c2628f02b0f3453c89484451d81365ec3c987b1b2e14445f9587b8a1e14a45f5587997d2362c28e8d92b0ef17042dc8650af47082cbd158758e520c92c39c2bb0641126e9c881be875b01642fe83ac8447126c11152dba5b6060206ac03b01a953ee2f194fb29fd43f61c8893a9e7f3cfc26884bb21f961c60f381eb166561be29787c72fe522ae34e88aab0db196c34057a580b25e92aaac4c32aaa4af4a8055058bce5414a80586b964e2ca41578b24893f1b5424f55398bd20fc4a9c53638bba579c9b1881aa4335f1c90c9360b0d34f7c0ca92712b16070ac33c72709fd619646788c2b0c71aac3e058618d1a1b3ac2fc61107ad15fe3ea857f0b3d61362bf91b2a6a7160c9a9419f833e6132c2ec7d30d9d616e8f68e2723a961661fc985090ab50fc020812910a9615e1e2984a9a730a8c69c58558dbe1b846925853911e48ba907c7270a72483ac1ac40b306a104ac28c5f9075160ce1c685f33065613e1fd83a8afab1ee43db97d4b09b066c0174427884e160c3448464b097140427f81df0f7e122ac24c1f124a9611e04c975ab08b121424387bf03be141a993c1a1264d1dce3b987770ba5610e07d848ab083015c8dc583f8c22122ac1ec3e10a8960ee307872b0ba560e617591a4b06f13b42ab95db0b9212aac1ac04d111d60ce33185d2b0631b143e0549d88025272c17c7d5284560b63ec86ceb0571f64c14c7270ead609e05b91f6ae0b1204b82582588024f32c11c0b7009e039ac10c45b303f02dc073581d816a00bac0dc01f24f5564e02b9592b03304dc017528f87120e8494758178fca51b2c0ac7df0b3d604e02b85f508a6223a055d1d10156093c0c587e2856b1b6c15a441f8cb2107ac08c033010d603e02c980d8bfa46929d8d663276213aa8cac0f32329602e38087072b55602639487c0874f03041d3580789f656bac00c077300160161b587a4b0071c9c3ac4fff8032009c0734ffba2ee08ca6f8cffb1ffe0fb46f858018c3a0f6a9d7c72f0a090d0e1a193aeafff4dbc166549188ba5242374c6e90dca1f02bfec5f507595fee36f86dd0f8150163e4940506ed5fe632486ceafef055c0ac92aeafeb07ac1a98374a5a303cc96857eb8f9e5faabf9c87d11ce506abf8c7b10e8d5fbe2f58650afdb1f34bf5c1ef0d6d5fa639287230ba55f9e1bb81d110f2207c9e953f183d630ec9f857e58fa25f8e71f8758afc31994ad257df8fba5f32beec7d9256e1c8c3808758a85707aca1557dba11e427c2619064afb31c5428e8746afaf1c9cbeac3c5241e077c245542ba8560452be9c879242d5f460b287150f920ddc43c881f118a249cacb9419098e1d128d0c1650a3a4682be7c2ab2f43041435697a0af9b0d94acd53d383ca4f4abe5d2db26c1190e31c8642ab431dbc3b587bb0a725684383966f079648d2be4c7d729c95f1e3e5941a885b10b424646438c8648d2be2c7d10f395f0e1e293eca9671ec435f45518d3a21e443e8875118a52cc479855109d15f060f895ef0f360702bdfc7012b415ef68cb85d1005649ea046c7270a09022e046800101155eee17c9548af730d7c9fa57b780a65ed62f791b8af67056407281c6af63198c21b57af87ae5c6cbd6c6190f815eaeaea8650af5311ac23397a78bea46e2bd2c5fd23715e8e1048296af43476c9378296af3f07ac9cf407180e20f62bcec1eb06e94c760f587cd264a0dd26bfc7c51afd465634e9371263a0a0a40bd42b022505360208217102e0532663c6e1095531268ca8cc718620d446244cc786ae0d4c663519598ae4654669579b8b16573ab75c5c72dd55e6634c939eaf2f03c4a235795939a2744017579387ae5e461ee807109115e3e02b83aaae4b19ac217463f8f8a5c9231ac63f0c6a48d2bc6d36d26e24c76457885c8c6f18dc320923482ab1f6c2d3414f8f9a4c741b8400582aa00140a7578b8c1a53b2bc4d06107de42226e9c5e71ba547262b891c89d4b17a475256e58ce65b926d9c7711b6535763e28d5cae271b0cb8956c18e5a5b02b61c7292d854ca634e9328a88b1caca2255b7807256dab6ec037110153fe2f194fead9f1f6cb6e568b8ede5a2ab23c7332c8d510e0b69442a7e71ddc9f953df86c64f7a250c4c709410436019810c82a304ac0a8561bad9e598ab0cc2ff0f2e0c12b0bd6172c32586abc3d08b2f0b3a242259060af0709b47f456fb8f8e165a6ddce891fd209947b74c4d88923a22600cc4d1d7230046dd4eb99d725bea749cdf71d255e065ca8c7b0a2e31e2bbfc50b0a462e5a7a8c5d32d6a27b428b89e29caf2c4458c8491160d394e7298e569ce7199c2174e5384ea09ac1388e529caf3d4472b82671ce53d461398f50aee35dc486d83e921e55dc61f783e322355d8e87784491d815d6603695c2ae933e84760900d2ece4532b9dc60d0d5d5ca61e293c0ae4f442495484d1096e))) (q (ReplayFast.packedGroup 6 0x3ede1c5838d0d46123275cd15f2202130c8b647a79d721e9c7db4ec387120e3c8af9101098a3d0a75cc26304e2406a51bc75327510dce0cb93be853f28dc14f8373032e2bec75c896f07120e342338ec2a8530e2c1c686930d3212345704ec393c22b3c2b980cd1d853ae64f0829f06e6065c57d819514ea3ae41518a9e9d730e241c68339142e0a8423385bd0b960e241c698f9159d0a7e1b9819715f6065453a81dd269e2c0c14f8a9f1d7225bc0718acf13c215cc1a990c69d731f3c0628eb913c20d4c98f429fa69e2c0c0628373032a29d41c5838d2bba25bca14829f13c2285c12397f315c263fe3518484afe74e84998936ca8530dcc0ee95dd12de3ae49a78b0303da03140cb8afb07120e2c1c68b070f96121c57094290d322b3c2328673248d57769a78b0306e6065c57d85bd0b960aa40718b07159e278434886770ae6455275cc38b071a03bc07898fe86e70dcc51bd34f1605165e891877105ea1e821b9c373146e269c0f499070b2e29d4b36912314b24edc54f95dd0f9e3ae2aeec7710b7a172c3d287a10fa62c1c348921924ea25ba75cc6f10e122c2caee99048b2f0dcc51b8597276e2a7a2cbd3bf15f6269cc8387cf0b2e15cc567943913c225bcbf997f48b2f1f3c9df8afb0ed2063c1b98a37134e641c0f4990b1d72165c46f88eb119a1fc443f93153212034c4b797f513c1641e2978517320e2c2c3938af6b2170e2c1c7816302ca6402c84c38b071a03a42468ae101e210644b780e3159d641e28485172d7a2bda8d7c105235d641615682b90ff62962c81c67308c93ae61b98a37231e071c0e281e303e607c40fa8a9f12de640c53a8b0307160e3c891877105ea1e843db87d30fa2141c5838b0b1d724862aaac5e52aa9640ec8181c503ea2c0c0f98a9f0f9e07c44b78373146e269c8c793bf15f60e2c1c7990513c25fd443e88e7320e2c2c3e887a10f76141c57b85172835641e43e88e70f9e14bca0d5905871a0e3c3848b0b0a5e4a348298549209d640e0e281f3153e0d4c4f0590194b2503457b58ff95c246bc50b47c3853a09721b9c2d50b9e16f42e5838b071a63fc38787a506e61dc43d087c30f721f4c3eb87d513c22c1c3488a9f16060d5c93a848503de4f844b7933d15c10dce16a85cf005a0b4416a85bd0b9e63fc38787a5161600b400d89a702b6071c0e1947703c607cc0f881f51dbe2a7c4b78b0330de0dcac7fc2d5277e2bec2e7802d003663fc52c82cf27be29d4157815b038607cc0fa8a9f16060d449f08877242963fe16a85cf005a6404168877105aa00b400d815b31fd6406016801b02b6070c0eb9874b1ff1ca43e881c705aa00b43d087a331fe070c0eb832730ea089caa58cf927e963fe0ed81952a9661d2c15d54b240604f48d941918322055c0e14f678c9214e4c154ee98be61a4276fcedf05ca3be276fcf671dd20b6c76f4f6785b20b9c7b345618f821584c6058fd8f1e1e0c3e058fbb1f614c42958bb6b1f7338c2978baca1273c1c83484c5212563e6348893687ef1f2c314852b07ed63de877915109b63cba71ece3d1e6d63d63e8853d0ebd63ce30c8727293563c6351975882ab07e40aa54ef87160f2ca7798d6b1df197c33087c0ad475c24b5147ef8bd21fbac76c7b50ddd63ae3e8875eb1d306e4ae758e7887a41e26dfc5231b7d63960b698d6b1c71b8425858e1817202ec33858df8f7e1ee43af4e6d9cda3a947c985d71f21637638087070ba51fbe02287eea99720d42d794ca8fdf1fbc1ce58db8fba626a55dc7d7157545c683184b920d93d2e79084cb1e353d168b88f45099e3d2a8b8c4d109b645c2765cecf1d96130c76a58d98cda0d2ac0ec20b00da0e2c023981cb1af1c9c28154d988b65362068c0a501a1129e1c583cb02da129ac6ac5e50bb642a2c69c6d7056d129e28184a70ba5634601f98cf8bb6181c84058cd824e054a5e8d8a317a1054625d8150a9a317a4a6853c7a40647b2064c3ab01920ea2970c0f10a264b849e397c6b197145c2cd58c99ea63df2b43c7db0a6e508ab3fc1ed2d0d231e38a851d02ca1a64078847b118e13a2abcc7332cfd22161f988852af1631e2ab8e2691df0f14c21482f80c618141c380330bae080c051865b11de20bc8df87ed092651b2c62c61d23da08ca2aec66b0aba10d2c61c0c10cde0972c60c6e9096162fe2e185bb0ca15c962ae9724b17b09cc9b1492385d2248aa73d4e7107540be3708f118aae12c2779c2df05ca0ba47794ef99df20b74171902e9df33c4416b8ef8a36b46d420f52efa5de0442c5dc26b0d0221249345753aea647b2b46c7d706d25a32c5cc45f259962de09284b0b16b0b54aa45103a2060b5c8e8883323f54cf643e88af0d3203c499e80f110fa21ec40989110226503c062867308d523469b782d2915b10643b4818f265e155446881cd115a11eac59c4fd07bd62c63f4815a867b0cf416947ab81f61eac1e2975b081a1154b96581980926062c57c3fd28d1044608881cd022d52ce3e2887910f6249c48894b30e8d62b60b1882aa74b15cc20c85558b324e942aa47ad8a76495a19bc7ad066d62ae0e88112a1831dd486058a98ee20622c53c5db07e653aac52c7dd2b35628e0f9836924f962860cb968b0b0e48ac0e181c508b6608ac4fc6f10f4162762c79804adff096405c96feb1371ca43af58998a5a) (q (ReplayFast.packedGroup 6 0x15dcb3088df119a16541c6968b16364cbc99a42a1871e0a848cb8b1a85434d3c5908aa715ba0e2c2ca95e515ea2c2c2bb890f0552258c95688df114e4dcc1504595930a64d49a78b21154e2b745858577121e07b42ca88e5233a03349ab8a292bba4e8457a5939888a4e828ebd1d7103564de35e86731df12a9e2c78aa6b26b173c2de85cb0b8a5aca99aca6515e92a9e9a78b2115364f5c591890f00520e2499a97c7130a29945535335a66a2394488867327ae2c8cc84934f15261af29ebc58f27ad64ce1c78f2c85430a84514560383d2580ac98d21d12c5574e4bf89a910ca1fc4ae9818f055a4f7c53f448d87160e34246592f8d361a644c8992dabba268a9b4c1ed26d164ae528862914c164a60b29596a4cf07b4933497387160e3c38a871712e5649e11092d0935303c407789a8935b0e341c789ac94ab0e2c1c78a55281a2b8a4aec38b071e2572c92c7170ff6634c3a249fd87160e3c4fe940d1435648e4879084b243485c4b14b0d961a503452d591facee49f2c8bc4bb21f5622e25a8f16934300b40118029003626828b8d171099e12dc84b563d8d261212246c0fb09192c4e3e686be936f1a6434d89a995de5774511490f921e26a44db899d0a1a269a4dbc5110a362af24d4c9a9322e1424c4549a98a1e14744d3490f935258f45898509121e26dab1ec5092c7a26a2c88c2a112fd26dec8889b30a4226da589c9a7162614bc5814b138a12243c58549a995ee14242e785bd0b9617144d485290a4e2c4cc458abeb23b163c56c591b8b9e16f42e585c513d96466aee8a16b22f26dc2888b0ab22b03a4243588b87120e2cc4556bd805a008c014801b0b162682b1ed6bd0f6e0e2c1c7963d0a01644e34d8af2b223142448785290a4647bc590588b8c9e102a934c7290eb53ce628087b72c793c9e1398f7e9d870b54387486387120e3c4318ec30982135c87c418382c6060cc45881d0f521f3c4608b172ce62c3a755cecb1d55218e1c4838d071e3c647938f391e86152425e9910856f1ca419140a9865a0adc431926880cb02a4032541783fe178c32c94170431548e2f49522b2230dcc57d590d803610e401480e6ac2b196421e867c95971784b0a4a0b8d361a6450595dd1595642634d869915ea577451459038f761ed43ad42258c160892c7cc389071e4aa48838f479e8e13148b1588d85f253a40e357f38eb258e63dd879eabd307b43e7859b11d621fc472919d11be48e4bf9807b311a4be43e780290b960e241c5829d04ba5e74c7c8a0f13ba2ae4af482692c7163e601485cb04ba0e241c5838d27420314c7c95bd2c721b241348469245e2762c7cc02d004600a400d9795140e09a49b6588d83da0e2c1c4864d081e01ecbf9c7f725f20a749058a0eaeab0a944b157278052172c12e925e940715cc454496392c600b4011802900362994501988d15572a6c01483890b1e2a9e07198809537160c1b94a6587160e34b964a03871e280c8cb8aa694074d3c54d8aab0726280c2b984191152299492f82452f19258e1c982ab0046006c016802912c662342c78023003600b40148963311a4f5e346933492c74f5c9a789631555272e284972692c7258c0f6839314060e341c789cb019a4d5cbf9880d048e229c532937331f1594e0f68112a7af4be454d538583da4f5c2cc533587120e3423252f987160e34c7f52dd8132103a1c9c29b07253be61c4838d01c6163c2364ef39de63be2969c691245d43d628b9342935b26b499389969daf0e341c78a69264e2b02559c38b071e058c0b2897394be5034587495d92ba50344b94aafac3a253254fca9f12dd2a8e9698592953f15c41b9897695272a4c59087cb16452a4e3e287c7163d2a2e21e912a87270a641c9499b8d321ae24a1c539121f1c9cb5e449384ea4e821c9c29d09262a4c4878a8b13360e4c54f490f921e124c54995dd15362abc34c896315462acc48a89430d792ace07888af260a106455385818b020dca551c7c51566293e29d91ee93372a4c55785bd0b960e244e586910cee43d2487c4931526258caee8a9b155e0e2455587cb121e4be44a1c6771395243e4b181ed0d322a2c4878ab30c7f14ac31f490f92c62a2c9708aa30f961a64011838900361c9cb5e809b133614240419335279210fc70d4493955e577454d896304f2640c487990915561f2c0f6807b08721a644a1837f07120e341f08a4f0e6e193cbaa85090a72166c96e93c91546266c54f88e311be2394339807d00fe22fc453919d1222569c9d086bf076e031405285d70c5e221423688f90ade1f8c0a3849309b9293e55983e115561f2c0f6869901e20e241c5838f1336587446f88e5114e467448895a70d7e4e1429f84e3281a59d476b8a4e921f01ecaee8a9b155e1a641c4838b3212594c207853b0a6a18844cd8ab315461f1435f890f124e5f62c84ca8b0106266ac81caaf0046006cc8187cb0f8a2aac55999090136641e29d979ab207258c55795dd15361a640788389071a641c555990d0b120454409891532061af2c83d905154e03c4c8359098b126422c87c7270a6e5af2c86c1e5133564261c4838f1c3638bc71984bd153d641e0f68115233a23949658571153d64161c6968aabbb1ab4aee58f9a64e2a9aaeec38b071a041424653bf87120e3c8339091098642928b6c1db03ae070a80dc649081d) (ReplayFast.packedGroup 6 0xe349938b19121e1bcc521877106c65b6c53085551182237c956884312c6078c93e4597871e45220c4c189087216f42e58389071a4b4a0c4c4390052006c07381890b2e1e5414080290b960e2c1c6972d2d1623dc1c68a7b14e2271c33b96f08b2f0a0442d8189321a0e2c1c6972d0052172cb4581b90b2e23de9de925e8b2f29ec538838d071e10648988f25098e449a0c4c4390b7a172c3488188854341f4747418985421dc41b9885b0b9e16f41b187a503121e8c38789630faa165c47b890f2ade2c5a47bc2a10ee20d8c3d187d50312258c42d85752efa243c2e785bd0b961714ab789ec85430dcc42d828114f615d415088f707120e341c7913321f610f48b248f790b60a041b98a7b0aea124453c88f70cee271a47bc38d11ee44e2150c439054123de1c5838d071e1064c228a708b2f0d841c7838d264e22b43ea81f5032a165c0e148d587160e3c53c940d1495233e3dd87a0915b15dc2ba8b1690b7073442d8b070f8a0a0453a890f06c6497c14f858d160622b450b8393051207bc4f094292ee922b61b1829f0b1a2c0c487856f0b26237c453838f071a4c9c57d9373130a2b8242dc28114ea00a42e587c324bd20ae1c997268fcf3b7475e90eb088a3ac224acadd3226283a1bace9708763a62140d90505010aa63f3808885034d3c14042a18b7a172c3484281839a0a041508afb162e27a43e382a915aa1a3497c8ae706ea3be44bb4375921e506c46f88eb247221fcbfa83932ee6287a154c7c7121e15dc154897703da1c4c2cd8a1f11d60e4c43f97f485530aa44b18353268d0a861ba828105421254baa47b39cce3942389c1ed2cfe03349d34495892a15c42b98ace892b243cab7437585420a0456c8375039a1f2458185750b9e16f42e585c525f22bbc99788ad11aa1a7443f8a2313da5fd4c88437595b22c0c2ba839314464be44548aee85434f5c140c1cd07160e341c78a9305020a845838b1f163247242b88b1106ea12541c98a270d3a61145794495921e4a341a989f086eb0e2c1c791c91622503453087170ed215c41c688f311be210c0f698451556260a150c28108722a4c0e6890f06fe0a844a48b17150e0dd457395dd14ca287c4bb869b03da5f1c9b4989711be1ae4311862711e61d943b391fe86eb2a1c34c8495247223cc3b287670d32252421c8713121e5044475887f11ca24440f7837f06ea1ae435f83530c46189c8ff47138726287c07992f113d1125634c890f11be2434be3993712ed0a8654981cd0ed20a844b989b711e61ecc486885b092a10e4c8e8aef07120e342328673281d1556248967a892b173c2de85cb0b8a57745328a2312fe499412389ec85432a4c48782a1092a29942aa86990d362b8450785712ade0e4a2aaca93039a0e2c1c785550e261c5438b99008e271da448788f311be50442c7829f06d2258a2aaca93054212543b481cd121e0e2c1c791c90ae2164c46f88f30e2e155431086290b2a64aca068abe8b2b0e241c592dc8aab243c55144958ed207344b791c912ba1c5c24a88f311be2aba24ac6990d3625acaee89548543063c3b481cd121e07b4be388df05421c54acc84948543243cbe388df039a0e2c1c782a115ee503452c8717092b23cc34c869b32322b82150c90f2f8e237c46681ed087215c42aa8553092a0a844a385950e2e23cc34c869b15c6577450d4595921e5f1c472891111be07b41bf882f11e61af4a9e87130cb2189c8ff921926d20e4c4fe42a1921e5f1c47588df03da0e2c1c782a1105e23cc388850702ba20ac07780f10b2920be34c869b0b2b2954aee89fc8543243cbe388df03da1c5c47986990d360a8490c839285430e2c1c6838f308a283a140ca93039a0e2c1c789f505022b3c56c8adb14162b544b391c90ae21da49658a2915a10a060e6838b071a0e3c2ca82a105022c1c58f8b192392611458842818b2a0a84aee8a93039a0a043b4882f12e62c0c51189b712fe1ecc47b857501de467448888cf0d7a4c54222811303ca26ca417c7692bba2a4c0e6890f07160e342b9859311ce20bcb1e88f4905f1c5438b89fd0fea2572140c1cd121e0e241c5838d071e2bec58b8a1f150e25dc2bb859301de625c34d81ed2b52237c47292d5247223cc8ce844508960a043b2811521b220bc87245959526243c1c485950726280c34c88ad15f62c5c50f89770aee07b49e495a925aa031491445959526243c2ca88ad15f62c5c58c89770aee164c0f793c911ca4b548ce993894072c7c58c8a03144d27d653282a114a627d45538add8d321a745134aa79526243c4568afb162e2c642bb966111ca24449c789e8950f0e2c1c787150e2e2c32529ca93039a243c1c5838f159e2b6456d8a0b15aa47242b8876915a228a4b3049f5952607341c5838f072627d45678ad915b6282c56a91c903de15c43b48ad1108628a6a0688df2aea294a4fac39314ca0a84549890f0b2a22b458b8b1903de5dd44f448ad93ea15cc45649f5839a25ccb688b028b2b1ebc34c8b1f163207bc0c793a485432a4c0e6890f15c22bbc5798ae7239215c43b48a550b261c5c47388f50d36283c90e8392839b07342ca8a86839b0e3c1c693271636243c9a78b21154e2b741508b23161615dcb3088df114e64244c28af508324c140e6977513e92616aee97268b2b243c9a78b21154e2b741508b231616))))) (q (q (q (ReplayFast.packedGroup 6 0x35f425f8189136a208458f990f12d5060e08781890c962b1cc91875307120e3c0c1880f213645f49df88ad047e538a456c38907165d1c261896690430a04530890f2d2d203e0c4864b160d1c864599512830706243258b070312192cc91874d0ea6243c1c4838b071e35f48be8183321e141c58f89b502ba4b120c1c38f071a0a0401685cf05a64c9c1568a61121e2c4472b872102d24afa087d9230312193c4568281121e173c01680230b7a00a42e583890b8a0e2c1c7853b02ea203c58f8a5f13662c0c410897f128e0a744f692f9081e041c03d810f0e96426c6be8183230e0dca4a3c1890a76203cbaa8b1e901f203c4a3896f2ea9251e487838d160e20ac4b1956f0ae25a2c58c482bafbe0622407c8ad0502173c016801b059e056c4a38a6116222c1c4da8a4302d2052c407882b1de20abc5414947831214ec4568281121e2084152896312de297c58789b330e22c0c51f8169128e052c96d496f9042243cab7856f12de2a7a4c2c90f2719260e48797ea92ef15dc90e4973829625462489932928f173c2de85cb0b8a485c1b789ed06ae28fa407c189121e14ec5838b1f0296599c90b43b5871641ba140c80f324625441da82a7050120860c4864b0b290a060c4802300360a04410897f128e14ec04d494783120e2c3258389128e56f44b24821921e55bc35bc56f153d0a060c48729053a243c0f5810f0d6e0624325838b0712251cb48934f1585043e0f58189121e008c00d807b01360a0497c896f136626a45118aef1566061440e8821103e48e48ce887926da043c134836e92df243caf443b5901e0624394838b071e50344878023003626d458881e702ca25bc03d83b512e525be40789b503ce243c4b78b1f0d6f1f3c35b495192a227c21dacb1102ca0e2c1c7807b01322b1cb098b1f14ca2bcc1da896b20e125ce04d81850502207cbe98b1e92df648c1c5838f281a062429d8ac712ce25ae2c08e5692a3203cc9181890e52173c2de85cb0b8a0e2c32582a7131a5b7c4a8816512d625bc4f6853b25f227444ee8083076a38124b7c02d004600a41c4801b07161f3c9a2840f2f2925ae4c6816503ce0624325890f07120e2c03d8185103e21e44b580992d2227424b5c1890b9e008c2de85cb0b8a006c04d9217050227b2407c963101e0a944f8480f92d60e4c01485cb04ba06244b187dd0e520e241c582a3101e1d644b782b7064a075c152823506fa26d44c1879712e6020c2078ac692e737bc706480f87160e3ca068189121e192c32789b51622289c4c18ac702ca079407793d30106203a4b7c96303121ca441581890b9e00b44b7496b8312258cc9187290b9e00b4011801b0546026c204882b12d625bebe482d092d708dc15b496787120e2c1c7907120c60f9c70445558e4215524aec5cf0b7a172c2e296b491572c3c5118a5f11562bba4aad8a312c520160f6890f07160e343e597c711ca20148ce89a3322a04524a4c64f07120e2c29d840a928f06241c4838b203523561a995fc90b7235499c85bd0b960e241c68691245e216a46ac1890b7a172c1c4838d11aa1a4423387d10f2a250ec01853d0eb923561c4838d245e11a442d48ad92860622431c7291045216e74989d890870e2c1c4840e90471f44a72480581e220122cbc7f7266249da1cbc7bd0f410e561f99002853f467c3fb42818fb614ecb5c41cd8e520c9a0c4c28103120d8c0e68acf0b1e0a7a0e6c28127be0ab43b8838f071a4c9c1ca839703d20734487859710b65b6c4118a5b10fa15c4473884290b74d3c48785cf005a16f400d838b071e1c3c0ad82cf263663e2411c397276e64822cbc1e90f8e1c5c0b1882285030e541cb81e9039a1f1c9a781890502243c1c5838f14ea29b42cb8a9b0b1e29ec2b8884311c6207c4938181028a052c4318a2d0a7e0dac271916d11aa141c38b87b70f76627c3a24597872a0a040b1816511a90e5e1cb839305024d3cb938a7e872f4d3c1cb897f072a07940c48ad915362c5c1408a7f0ee22acc0e6897316061f24b628a3f2db6297cae993d8872f4d3c0c48ad9050249d453f41f783ee0df21cac281132e4d3c4d980290b96497c12e839306da64c41ca858f072e0a042b889ac872f0a0453a8363053d0e564d081898312216c14085cf0b7a0e241c6838f21c6449c2cb8395072e131425e91311e4a44ac387953105fa06ec3ca90391f3642ec89782712a51165e1c4838d071e438c26191268313165c2c68cf30311165e42d85970ade0dcc4564597871e465c2cb490d8e2e1d12430c0cd2741165e0c4828125f2165c4d184191359165e0e6818925f2218442d8597121a1064b158a54921b243c1c5838f14b6503447bc53f2109218658b841915dd165e0e6871703121ac442d8281121e0e241c5838f0f8e164cb11969711c6051c4338927210a649406b87450a8a21842ec84c709b60f8447d94f521b9062642d8281039a0e341c7818915064c9c58c934f15262c7c2cb8e570aea243c1c4838b071a0e3cc228af30832438c2c9929911ed165e0c4838f071a0a04541932716320e2c2cb8b11308a59c457948f787160e3ca068a610e2e243c4da81632d361d122cbc38f071243b40e6885b03120a04541838f071a4c9c58c8575269e2c7c47b8715032a173c2de85970e1e448cb36953114c2628c0b48963252a3c0247bc715071e) (ReplayFast.packedGroup 6 0x55e450c959914252076c518a0103ce263a35bc81d0d6e16fc2e6882101c620ae15386909043172c4dc82070416632441048298d32209e0f7939e9043172c74d481d8d6e172c4dc98a30556254c3468a091ffe203e0668e9a900b3d4c74d46b7840e172c7be85cb13721adc3d4c26721951ade1058ff30b9726e4c518a0106a60d5c4ff85cb13ed192632492128cbb4d3c51045cfaaf227ea19bc2af066e0c522e5c20d04160d8494f45c58d4e0a5a2dec51f2fd916560f485230b35160600d86350d990a7e14f941c8a9f006c45c80df2721125638b8163103e219c49381810ff61d140a29414891b1ab4b8543b589da44ea1c9c34b068e0e3e3369586804707bc34c8022871b006c3ec864925550e2e28b992887131d2c3a887c086ff135c262909086e70d8c0e143718c0e177431741898e4a187a0a7d2a92212272c7a340f3ae46053c07983e31c41053e70d80f387d60fc486d40af80724782016c4cf097243ea014c4cb099212d487f40238f9a54fa00dc0f3029e00b40118029003602bcbca4183917206fa057c14f12ba02bc4aa81e726c221ec4888879103e243c3e683890716060c0c2898502ca20bcb4786be81e70624079898312c50626487814f210a062429d991a81e7053c079882b13810a060f397cb2b2d053e0c4837112c60a04079814f2fbe25620a7c18906e2258c1c980f3015e243c0a793692fbe27e20a7d9230312053c29d837112c603ccbef8a3e829f0dc44b180f30312053cbef8a30829f0a04011801b0136053a1b8c281015e008c00d837113060dcc0f3809b26c221e440f814f01e606244878389071e28c4561990f157e2af40b2837e86e70dc44ce8281015e1f341b686b1129a07ac9b082ab264a64b21b8d923031214ec1b8898313650dc60c499230a7602bc140890f07120e3c0f3936110f2207c1b8837316062acc1bfd5970e1235f21b9c0af121e55bc90c86b686e303cc057890f12b2486451f42818052172c14d825d015e0a8c4b187cd0d620a043108a65092a4b9405787cd01e60dc49b0835303ce265c4c987712f710a061408843053606241518963121e16f400d837f234a208c1b980d30e4e12341c69339130622ac561438d8312208c3dd87090fa202bc35885bd0b961a44b69437f85020a6c121918306e70624394838b01e60e24411969114610a0601485cb0536097405786b1013208ec120811d10b5043e2f2839c81e7043c14089b3121e03ccb348963015e0e4c4c8936905462532140c10f12aa03cc057890f0f9a59a41ab81e7156655f40a58b02821f06244a480230036043c04d801b005a0b540ad814f133a0e3455e414f8306381a087c01b005a0b540c480f33246056c3ed80af021e4bec0c182a312c60d5c1408eff029664bcb5e8677029d0a0605787cd121e269cc85932c821f0b540c4802d0036643c29d8abf133a2af40ad837f0296254456040f392ba043c1f081890046006c07981831c0e026c1408b030fb6163497d4281803600b416a815b071903ce08780f303070e241da83e720c1043e16a802d0036043c0ad837303060e3457b418386e6006c48790850312043c0c1837f005a0b540ad853b02ca0a04581838d82963bfa140c373121e0a042b780af071a4b0cb304373921e42140c4810f03060dfc29d80af07120e2c4d98373081e01ec402859512990e364879085021e060c1bf83890716502c1b9939a86ff160429e4183821e060a1b9c64f03110a0608783730305043e4879085015e06241c5838f281a14e4c878a51157a2b0c4ce81630f96043a0c1c18313a109ee0f693588307006c01682d5121e42140c4815b0a76060c5878b17136625cc581423f8f9a4fc20c1c0af0f96243c4f289e1131a0594087c14b2c0503ce05787cb121e4d0c9c0814b321502be0c481830b7a006c05791a501e6173c140802d059e648c0c483890716290c087807b2b7a1d4c0ad8dea821f08fc1408a6102c627c40578a4301e6043c0c4890f0046006c1c5838d1c0e026c151972d12c62bcc0f3961306ae261458f932d103a643c3d488c12c022c4211fc189136a060e32580f307120e2cb4840f3821e26740878ac70306281c11f80e901e63edc55c423f821e08fc5618029005a008c00d9795015e28c41408a510b9e0b3c0b181e927be09ec1aa8a6884f7043c0578a31050229442e7802d059e0e3c9ef919714d22b040c78829278908fe016810f003602bc5188189321e2afc4ce815b157a052cc9984910b022b020c1c10f04f502be0c48709021e20844a28189030602bcc6a80290b9608fc12e828100461714119873706fe0e2c1c6838f1fd242248419079211a41bc7ea865d28c61b54686427b853a2b1a057c0af047f0e240c1810f07160a7411f40af8052172c12e83890716060c8348fe5101e02bc0a2969107120a0401185c504663f1c1c5905d0c0a0e3c831838d20be043c0c48737121e00b4014801b14a218c450388f904f61f9490682a5054e05a4bca896312ca091c0f58ed7133a153c41340af83120e247f2880f071a417c057838b20ba0a0401185c504663f1c0338201030641a4302838f20c6043c39b837f00363bf409588210c6223e43f18035054e026c701482187120e2c0c19690901f0e241c58183021e08feb488ac6830706243258b07071206241c7818320c6648c3a9906d0c96)) (q (ReplayFast.packedGroup 6 0x4a7c2df85cd0d2229ac33b820704163e9c13190128e270574106820b253e1c4c151885a8e270a9c0ae4495840e082c4aa93b91cf10cc621c81c7038a462c49b92c70f49057624a884b02ba0d4c1a88331031e07ac08b80ef041a08244de8335131227cc3e4837710fa074c0b18165138655e44f14331892a05741a88353109607ac40687d30ba2083401582090616279c95391970b0e1bc44de89d5066a27cc4ef927b12ee33ccb2a951706610c2e3e9868d2456279a0aec84b1086125440687d3022e4d3c55489c906aa28bc19a8999156214bc0ae8713154a2a3c346922a82bb210c40689c9269e2aa4103820b06161a342c7815d0f4d0c2e24a818f022e212c42189c9048e4d3c55481ed01de0834103820904162a3c4609579149a3ffc06687b3105a0c2c73748c1a69e2aa45509599153922ae9d189ea9097210c24a896106a6253a24ac80d054a0834105929f092a2a1453189c506ae0cd45154495841a082c94f84951329210e152880c892b2034106820b253e12543e482a514c51256106820b253e257c406849514920834105929f041255e453b871502ca210c0f287d3109628acbe68a632fa229ca425c1e5041a082c94f96c514e51256421820d04164a7c4af81e5101a081c1528a6306ee21e4b1084951455210e106820b253e142429791ef14f92036c51880c84f71f2c13d4609a69e14fa19ac20d040e1c2418043298faa4d6a186c20d04121f3c9f0887d10ea074c19488f284fb045c13e894f01de0cd430489c3061a1f3c15289c88c130834104957913c60a944e487cf27c2108443a860913e520be9f082a314c5203608b86db84f20aaa187c875247221f407781eb24ee0c3c0e946d983ea162c32ec7db0b490ca638883288c131c5447945cf8db651eca944421841a082415b43378f6e0cce0eb837c866355e452e432f8f961a6495193a0822f254c210811705360a641068961053a260419793df12bd0cbe2e789690d32253c3e781ef041a08241a988d5268e4f849cf856f10f221f443a867310ce22bc435832f12b655e44b8851712950cbe2e78969065e03a40e781d12f461ee43de87a306d60cdc4ab432f88f60cbc20b836b2d16255c9e28974865f0834104820b20563fcc1998fce822f045c4a984210b9e0a7414c8aad152e03c434c89c903da081c10583310ce619dc6fb8a8f018a163c0898951101a229c197433181e21a643e581ed0d7a4b5448a88af065f11ec20b968b154a05762b88a9c822f254c210884312c605740f687cf0b9e04249a393e12bfa14244ae887b122221f4409856f0042081c2e3820b13b60cc407497a30d261ee43de939f0d7e19cc33b8df70c421e8c56480c50352045c0d9807b07ea078455b841307be13ec8cb832e866307b43e78109268e4f84afe850912ba276c43d891110fa204c2b782070416511c08a8ce7018a01ec5648e931bee1aec31083f5156e1054229968b065f23042b88ae482bb1084421832b065e03c40ae432f8b9e22aa0aec42112a6210c4b1869906a20d4c3e781ed041a081c104820b128219747e08fe11eaa0cbc198815d03a620b49279393122a00f430486d9282e20ba0aec20d04120574185832113851976421835306a210844a98963137a1a641a787cf0cba173c1068207004e1734104820b065a3f147b0884b11d240e423d93c9086e22c440a8967237a16149d08297018a46024b3c7b9254e1c24b2a484b909647448d888332092084c2ee923692c70cac1b68963053a216c07887cf040e082c4b3931f319227ba4b3c0f10f9e0834103820b263e27bc0628e930f2e0dac5208deb12cb00ac00c815a908710844a98843053a08349ef8a8092c7173c14e8af090871f3c0f685cf041a210c9a393e12bfa14244ae93df14dd257643d891110fa22bc409856f0d325e5c98e9799267a482cad386bf089a01ec1d9862108262ad2421c5cf069e210c53789c5040e082c4aa939d12b309ac1388f5492ab081c105826904de3d524a9c65d0842173c575829d163a0a6414d8aa912f627ac4a9834f06a6210c53e495383d61a64103820b2f2e560c9cf433386660c3619a830b061a493a4a8c207041625368aa8fa304ce403a4a4c7d92ff1251e3e99860928b03c4a15490f8d324bf2460c96d267a2b7a456c1eb26c122ae4ed835314dd216e4f78aad06a62a0232ec7d526161972421c20d04160d1c1a481dd0f7a5e8a35bc40504851976210865d053a1ada410c1eb2f311ade14d85cf0b9a16fc3488fff004e10cc00c98528cbb108414d84211ffe0a7410385bf0b9a082c3488e9313a9173e08286ad2f45172ec3292a0884310842e58a210faa4b5c35b4421937210842e785cd0b7e1a4441045cbb14628042108a090b9619722e7c4211412172cc518a010b9e288432ed3470aee284a2e7c6b70b9e1e6c67945cf9372208421082a71ffd10864c7865d0b9e2894c518a010842281440ec52d2fd9108651285cb3146280440e836f10f6244410693df084219cc4178a0d26920824be7482f8d325d5a210c42113722086103820b1d25173e35b836b13ee172cc518a01103a0dbc43c881f041a08249d18a210f9e284c291814b071655f450c81630b9d108632e98a31402038c4a985cb103a1adc1b589f706de21d4435887d102608349ef89ff0352031410493a1141a108450e93c513f6) (q (ReplayFast.packedGroup 6 0x5741b4811703fa1ac436d430d82c6059431841fd83fa0a944f741fd93de4d3c0ae834f022e07f44b4897b12c24f8443e88af26e2105c0ae811706c65a2c4af894f067225d20fec15d022e27240fe8aeb06c629f44f582472f1a4db420b88572d1621b49f58b1483fb045c077815d069e081c10587cf264203140fe89db19ce2b243468e9283fb045c0ae834f0f9e4c849f0887d10261fdc0198875247222bc9a3960f0d3a4dc4994936d25a2110c05281fd0a96227a0fec3eb00c60e140ae834f27c221fc3e781ed022e03bc0fe893509ce483444c889300222284a4c818d0ae20c341878a56939305741a78117152e0d8c53189c9048e5e349b6841710ae5a2c43693e91549227e9b8932926da4b441f594991146227c40091bf29ae145c90649efa69e2bc458e815d069e045c1b48363155a2a044f793e1048e48ea2c2d7812efe2e6c2888c808853161406e842908cd27d603a8f62834306849aa49f3936a07021b9c19506e527c634c8677273d27b6a0f88ea93d33e141708f5e93cf07cc3eb8369032e465c2c3938893cb040c01749e383a206124f0d64d24fd277e0f6928493bb13fc9e0872b059d20ae05b805308aa039c2fa866310550a1634e828488b350cc22c932693b35d4cc00964693a3052c28881652cce0dba06dc0db0245225e0f28083244635fa319c05728ad18c644b82248b5318cc2d4863093971854bd649c7a34e56e43f182792a39271611c82968b97172c2aa401b803663724e1c01b3031270600d96568ee7006c3b949b9803660ea0cfc01b033d126e00d849a936f006c91e49b580364e4231bc01b0c6d190e00d86429367006cad04635803618d24d6c01b2fb926a600d97e8934f006cbfb49a580364caa4d1c01b3015268600d8dfa830f006c0c3499d80365ac24ccc01b2a89265e00d9542932b006c921499380364e524c8c01b1c2d263e00d95aa8123006c048498d803656d24c4c01b285d261600d91209307006c95b498180364a6a4bfc01b23f925ce00d925c92e3006c8f841c9803607224b7c01b246925b600d919892d7006c8cd49678036348a017c01b005d174e00d85d2927b52e4360480b82ca1f3c87a48079d76201c405890b12121bf42d9893c920f53f448395c48c931f64324496383ce53c24aed807206d10862108a7292b70ce456949558a7e104a4a9c7372c0900b6265802c92a31a6c589494b869e3b7a4a0c1e93131235603b98c4918307bc90c48ab8bda5e2a439c5392fad0cc6133833090b71f3ca08484b8c3262ca19ec13d0679210e3b796a0905f17a4886480f83de61c2406c5ef309d1ece0b598728f4f17d4a4847238e465efa1a1c0b50685185e00d8279022e4aba250c6151ba112560f496ac866b179c25043318bc6473a185c6e120ed01be30b806e84fb1f2406b415d822e125413e8247041605747f9427d8662057413e934f13d6275415289c9101e4d1a13ec331066a253c24a830b031e22ac0f6815d041a08241058ff3205609f47e744b38b1e11aa19ac2a7066312540ae81170ba216fc2e685c7101a1e9c19884b30f6627244f789c30d361f349a789eb27c221d4435882f2872065c4f38769278a23cc4de8717066920be3d989ef02ba1e9c4e4934f13d64f8443e88e703de2754931880f8aee277a3d9c15d0416045cbae849489671e9c24a815d022e174401582070b7e173410580190b1a163c2c38691111e12c421084b3048e5de47fa8ff1098a06e477644b38b1a15bc3d3815d13924d1c4f54421822e2be454e8aff0672277a198c15d0ba2083401582070b7e0824abc842106625ef425987b30b1a06e48f396b70e1e14fc4d28f0f029e40b47bf82dd14691ece2e685bf101a0cc40718691041208349bd8322866320340f883310b0e4e2a198c20d04120cc42c7918f06410cc610682092af2108440687a703e212540ae8117040e16fc2e6820b0d225de44e489ef13c627cc4f389d50d361f3438a8769066223cc2c6887527c227aa3d3c2a310191af60c7930c892b045c13c84950d7a1c4ec5182aa8d7b0a9435e84950416083494f89c5040e0574bbc8fff274629f4062895f022e298c3e793208d7b0834105929f138a12544af815d0d1a3ffc4078a6a892b0834105929f138a0834105929f092a4ce453e871315021f2c08b869b01c605741038e530d7a245c43f882e8e271254071815d041a082c94f82070d1a5de44e24495841a082c94f8495269e29f224ac117041a082c94f82a715020a8c531869b14d605740f7939f0cee27120aec01b02ba04242e882070b7e009c2e685c7041612543d3843901c64ce42c79439038e065c45c87130ce611ac23787a5086e5154aeb944d2896612c7a897488e2705743d3858f2872038c45c84950e26065c4f3933913d61f2c08b869b0d7a24544398099041a082c94f89c50ed2163c00c97a913be105c2b893148f4f1254106820b253e27143d3832d20411e9e24a89d50b9a16fc38986b10d22082c00c90130f4e39e4225888f1ff91e9e24a820d04163f841038f5505ae26f42e685bf0e261ac434890130bc608247e0934f13d6045c34d815d0212174401385c723ee37d403095b32af607a431f8335866a5aca24ac7130d62045c10385bf0b9a082c3d38247092a1a445dd4495892a05723d3c15d0f4e125607184948f4f1c4c358820d0416) (ReplayFast.packedGroup 6 0x1e14b7e4ed5979a351c8d08d409da7363c90e8d3e9d7b34dcbf58d6a9d33100c2334e8f82c6525418b4e6f80ae5e9a733c33b059a1724ad24e578a5e33fa728c6710ba5129eaec84a72885393e2f5869088b3116423247478f8a1d1a723c5e50bd25b947de4e458bda1e04bd54e1b95ea3d222f8c5f126cd385e2f587910f0a5eaa704c7bf0f721d6a4c8c73313211de63ba87791381381630893ae9bf719c44dc4df987e241826f8c7bb1be12b6e56d96fe9bef26a43ab4d7d8fa635f43e0449d9dfe420c846906123d64a5c24e4df3a5721d643948232936f03644db4df18ce21cb26f7c68f0d121cb26e8c0b506be096256ec01d15b935f64e583dd0e56260a6bac6e924f5348e3c28af29a1b4f1c8ea4c8593ea0f725f0cbe1234a004c00b955107b52f862db85bb2b1e0f6a5eec1f103811e1e9418ffa8c4b1e1c3124bbbacd612aa5dac6850fa61a2c3c28ba78e5a1f025bcc9db1b1d2c8e19d91ec95cf3de45738f0896431f44c044b1f8a125c7a436d21110d92c7626b8a30963728c426d92928287050c0174b198cc21dd42e94b17a6ea1cbc2e94b1589b63b52589d7e30a892c461e5861e961f0144af94b0d83d22caa585c01b2cf12c1e3b996e696071ba483b4affae623caa21ece451c9e10f47234afb95f6135c26c906c95f7419c26d90a495f313547824af796f214bc5ba4af589a2134c266910a95e7272c1ed4af19c0e42241f6906e8e633c1485284c721211cb6398872d0ba515ae0cf856a95df13cc959466b8cd61f02575d1ad0eb92b9e16e90268e071c0c1824ae59e8a4412571d7191b052b8639a87c095bf19942e94add804a05d2555d3e5035e06945554adb8682078256cc1dd03be185ca3f9244948f1e143c887c0923f01d452343e5ac8e150a0a9c91f02a50e566f883e5072a37ca1f2c3e507ce37e256ac76b0ba52b4e4d4875895a31224c0095bc959f103c27a841494170d343bc8a0a959319fc9174ac7957e1eec4114393816a0e4c12c4ac3a6de0c6cc7785d2954f2a9c8574ac183c225b47fd4abf8e122af63e8879e9573094c505c15d043a282a55bc1dd156707640e14ab18f761ed43ac4aaf836a06ac0f0431f89ee0c7c0ba4459816a19bc9378459086d2ab61f69658955705d40f04aa989b60ba4a684a9f8c0a2a7a537ca6f21992a9e863843b21752a964d4897295471e24bfd4aa1832a3fea54fc5db21012a76030860729ed2a6eb8480e6952f42e43ae85f313512a4e09a802e950f047c08c81e0950b1f44162c96f0f39095e1628257005d29f653e883a950763ec3604a81833e15a253fc0c3005d29f601d8819101257aa53dd49f042129e60e683270c1e194253bc5e7295929c6538926e81a300f47d880d094eb25ac28040d1807a0342539d15105be40fa538d4332a9929be1748f0c9247454479791411d82453c4918fa094db4dbc16745638ac61f02534c65b317528863b9856a91e31b54a8948b7814a28822dad20325ee493224fc5df0cb20e142a486d511e216d445088b7093d248e095892294cb09c4531c26f1da5298677f82dd2041297e7978fa105ba40fa52ecc8518da319c28a8c68833b06740ccc199005d291e27e8a46817f02fc21a45a18b42167c0eb943c94b75dc4b4c4a598a5a5faa52bc3532c1d29564c4812293db27b4b0e4a538ef6389a4f4cef313d23b822c4c7d50b12168a528c617052d293614398c28d4b077491f918b0d4a122a525c3f329a1127636a849c94930b54c074a438bb2468a520c06923e528fe09081e09477591c2574a398bca4b02519c50302da056a518ca3114663d0426a8f16946712f425f8f2094633cec7a44a2f8ee20d743d04433886610c43358568945b1c9c29c875e9457178c1094a2993ea0f6a513c2090efa1e2434492830ba528962ec91c50df5288e2918d04944347ec01e94728c17182c47648898daa222250fc83511f653d250ec0372975286e5f0850b8a16148c5ef4a1988be472a50bcd771aea145c5ee4a138c7a174a507c64f0a7928365db850b1769282e86085d2941301648e349ff806e504c92589fe940f09cc2258dc0940b12dc501c3f10fdd280625b87ee93ff00dca8149fd806e54124fdc26730d927e630883de912b13944fc889528b5173e19685ce93f31394906449f883e003c24f49f78bce0b7ca9349efaa5617a499b965a93d70054012815a93bf1e5c23749dd84720c9a36dc1e70db5276e9248beb0a46362a4e4c1652c0525ee2e485bb0d2125d600995088a67018c299496987560ea400985b707b525862c5942c86671f74199987492bf147c2938bee92af1b2cc18494f8f821c2e344868f13511c0e38587030ba5232e4658ba30a5e32e2465c5210a462e9a459c5290a4636b244fc13505ea056a299c4e502fa04ac29988cb0fca22cca5e4899a3ae51b224ec12b098a1272444c5e9008a130c444486d93ba05b428041fd921623ec8e1402b805605740fe836b12ad07f601581fd02ba21b444c8369145d226644c87cf269e28ea44cc15d069e5e7443a886b137a045c077815d069e0d8c51593eb14724d2c6738a3290db0dac0ae48579caa3a5416f8e809007200ca3a47f78e4e1d6a36dc1652af91a7628e96948a973d0c7218f1a80570b54015801902b6152a318c0ef13bd152e106820709cf40847b782dd1dfd0c3e04d824283fb)))) (q (q (ReplayFast.packedGroup 6 0x2948034e1b87c244122a5ce430a961334c45454b9c86645c2a54af59c362bd2750c26f1db13a7675090d694cb4fb4c404a6394c63a74532502ba0560b7478652ad85ca5d32537ca6f1ef94aae023823714a1185e4c282968b8b185c2e251738fa226cc3e04f2789a6452274ec2751e4d3a6e74e8e9b04e609d47be4f8d98ae487463d4f1b9e363d82732c5e722e5394e7298e648c7317ac31c8aa496f34aac5bc4f8b9f163e52754c4b91d513e2e7c684b91f1527a6b28897e9297252c4f452ab93b636542888beea5531e243be8ba6a54b0f1c21185d2a3af076c8eb52a3a3b654d2950c1b702b94a7e1719532a53706cc0d481e09be31efc6f85297b12214fa911d651005d43fe4b585030802141a872c4fb09e2102a83ed1d508025032789cb1112dd28c68728a3109b243fa783c7db31353ade28b8cb0854341f41508eb724452bfe7838f7705ba409221ec43d15fe11142258f12980b3014b2e52958bba4d9410a52938cd610ba942cce32fd6333293fd5db0b923c4292ed6512e5d493e3358434a49b3e24c3e8e5ca4971f443ac5163a2c6578a4b8c9710eb94926b7197fa8cd7199c335524388a246b2403c4d9100d48f667f956f19a512b62ab84ac86e33dbca209061211a553c77f412d86e21774096523b92e6291c0ae4beb97d635aa91bc70712e5288e2888a22a46b1f447c38756a4533b0489484432295488e83e8e8695a71f4456952198fa21e8253fc9b514fd4806b378c00a3ff034cc7e51218b0e071a882cbeb220a2fba4afc95f224214b46c74dbf88460f7a602cdbf180a30326dfc5111b7d02f60ca80bca3fb1c243d251fb8f761ed43ab51f198ea2e4462989ed18e147ae3df87bd0dde263a8b1d2012abd12f625e91629f3b263c2454f8f8f7a122a7c3c5f30f1263bc3484e619a7e364c5f48d8b0d3b1f2434e4e5b9cb639847c784431cb1398621d843f1cc1396e72d8f8708923e728f0c1290445475e0eb81be863f01cc18f42578416095a513c68f144d272628b89c880cb0e0c0324f4983ce080a24dc15d0935143e0f3850e907f186441f49fb87da3d224e2c5e313f524363e4890c81eb1ab44e240db81ea036a4d9c6431365265e3998996a39f014cb1651cb82d64c4a517c7d7145d47160229412909701d442551c38aae11442dc8435004a16ec25851bf812e024c04c802b005d46f63458685054e00ac2e951b1a9de0232111c2010445080e34d92fc8157080c05551a386c661a2287c50f2fa112563e384949e9709cca7d409182ba02420c3c15d030d2b2621c8ac89e33639c8454e1b8992386a57acf1915ea3d2a78cd101220e136478c4f019e023bf425d90628ef71dec92650eb854e00ac8754e1b899e386a780c4b709a23c028cdd0611dfe136c846519993de43ba8c5c305067a0c22285c51f0a150c9619296d912d943fe2608b1d21fd0a1691c88a7050a4dc412284170ce146267b787ef20c1460e1908327041a1cb24d2d6d9134945968459061088e421a89cc6e90a0544ce00d875aa243257c5f4510da0c20f8c837498982ba2622787c2cb288a0b32773cee71e1e3dfc16e902ca2135d8c8a551058a36365287dcbab2d2e32f287ac96b0a0543ae4c08e50916f111445b426183d22f3205ec0bd04c143969498b1b254a28c279dc13b31812fae79d85130a5a2faa79dcf3b17b5438e39398ea93071a2c3e9898312de4dd26b4c7d3041235a258bcb170f8143763e987a298d331a4bf58c50a1b70c141b082d2a1b3036406f802ea0330ddc62e4c8182e226da5cbd019172e32045cd50d587664ca2866d7fb27514306bf58c8a99032e5c28d8c80a1770ecc8d050af8f7a1e8a840c15702b200ba091c1f101c6048a81cd43901c622e25cbd0190a2614b45cb4dfb8f7637ea80dcc712c1e314a80ccb8f18d2145c633495392a65d84a0450039e5e3e848a7914b2dee44a2800cc372fd630a27ffc1a9150d3ff61c2941693a3079c4e84ff98f6a1ef43674ff58bb62a727f9c5d915393fc60ae81c5038e01244da4f599cc209a47ac4e7d84de098c73e4fef936a43a22a7c15d0a9e070a07bc0f7286a098c4704f81895e053a74fc68b0d0a1b2c36489a915a61df44ab4e7b9ff23a7c1328f809cbf4ad47f78e7b04c6397a7f7c26904de3d5a0c4c40103113f8e0cf80be9fab00947204307860e4fe41694fcf81c63f1645c8bdc92c7058c4b14fc18a4635927dbcd3f2c1e363a4cec99d2eb53ec6567853e9f0b14fc20a4f638e5e187a588c72f162131366269086895312a48d94f5f8bea521a762c7d30d9e1ef47624085806e02127a8cf511f911ea67f187a91ed10e963db83a48f271e4c6c94f5b808a633a7a9c75928aa1d7a7a4c5dd1e913d4601c8a9c9e9300dcb2c4e65aef23994134826f1eb53a767638fa704de432a532ce5f14ca3a7274dce5d04e23a6a7a3d00120313b7e4b58ede9e8703840174edf92da3b7a158c11f150e27d44254225856208927a0cfef04c6416279dc5171acd3cae7f48e8904da422a790ccef2ade333a78dc6d71f513c5e33687c094c743545318fb29df31b045d7852f19dd3bce7b78e8904e6422a776ceed2be93bc655898032f5d3bb622291889dc3333cb078cee9dbf183c39a4d69845e35a276ec6eb060135a6342868b12de2e9a693c72702e90ce66b48ca71ad634dc19c8d269daf) (q (ReplayFast.packedGroup 6 0x1222a4cd62503813ce679c84fe8077526401d80411cb95266772803d1c9152567728f9f098e3ea2a48ccc519ae32f42e58cd4a83f3cdc8a484c122ad496ea578197283d28ce3958a32a21f452c8a884bf22813e560d781a524b53e4600b9642905f443c4178f950bb23e421ccc5db073151fe4f2848aa33346647d050f7a1ee3e82a3dc615293542ce6ad90b317b151ce0ec85a6a8c71f5497d41338266071aa2dcf151e660fcc6ee4a6587fe2992a23c7d50ede575285fc1d90b492ace3be87892f551a9624586a5156542ce40792fca057269ca0b4e57a0560b8c16b8ef4997f32fc67142db85b65c5a65fcbad0d82599465f4cbb9cae1b0221fd0b3087e42fa5d4ccbb17525994664544582b23fbaa1ec4ab029d50d63e387448267056c09981c49baf00e40218dd68def1cfc37b542fa20a336aa16ccf116a6333c4608ceea8534924387541fa50252bc2e18a20a83b334cb078cfe85b70b6c77a82e720890b6e16c82db1e6d505e0ee81d9037d505605d8e409c17382cb90541385b23b926aacd550f81279607f89e4a82351442d650f78fde43ba71cd15b21ee0fcc71c540b83da266aa04c48b01fe620a1cbc7b9072d1dee3bd9202a7e359444684203afd6342c1018c9aa4131ee430f48cf8f6e233a7ead20926053d8e1e78f629f6b12ac93d8fd52cd53eae7d584c31f694fae2918baea7d31e0cc7e89cb0d5d355694186ae9a43183cc7e48a99aaa329469088a91a9143ce87991450986456a9ebcbb319a627b467f53c7a296454426a90eea74f25bc3d046eb8dd64fd287dc5772fd643ea96fd4b32ef5443e41785e70bba443a789c7bd1e2515d62ba85caa20f1ba4940402dade64682014c029005943e68f28d24a15b33f42b98ce8897b110c22490ac805300a425e84d521f112f601484bd220d33b69e38ced0ae233ba8b3d2df26c1442e3db93a69d73334c90e8cfe805b3ae4016910b096e459a878c4c321e143b625f90eca78f15dc2ba8d06a77f071c9389568a77b119c23f9880a5bf4b7c35d47b58f6a168a9dcc2cd2dc65ffa9d7c03f1cb94e9e3dd87bf162d02fe33180bea1f312fc87c4a5394a6522a956c9cb0ba529be53792ad1f520b9c77253a59c820a829d1c1ad15354e763e98ff90f3d4e6e60a932918a9061e3e981870d9d45c6030860722e14e5683084c321054d169a29056a7274fccae485d2a72325bc3cf538f93ea078405c802ea717099c77753899d26406a9c0c5ab240a28aa9b9c65925fd4dc6153802b1d3d4db639396449f0b13cc96e4f178106381a785ce391dbb130c7174bf3a28e131479a45258a4e14945f9489ba69e226a2b0c4ef0ac11d8634f87609137226c153802b1d3e3b7444d87d90d3e1b3a350d27b21351a7e153802b0d3e1a8458543d182e20f4276ec64b1135392e76e9342962b2c547254efd85ca41b21e8c10307a12be657d8efd15f23c2a5a3cf172b492cf659e97eb168d3e0e05d84349eb742247e48f5b1edd226e7c28f8311354d9e1388dc09f0b3e14326840f082a1b1429f82a700560f2c4c15365817607829adcaa30efa272c8de5359a9a23dba7c2d3591f0a5e1a9acc64d1f0a0f84358908920c23f24c688e889f63071ca7487a49f0b0a9c326824300a23e140d481b3053a103c0de8fb113ea5c240f096a301ce12042324fb19f6210527c2c64d26b23e1289cd35b22722a2e2238a8aa6b31934121829d26b14d6e835907fa14610ec83f535980a20a9c0158ff9081e2b3c1e683c5136a5a8c0da90dca4f3422c82882751d1142e6c49909492b341847a68f6e8f53419c7a68f748dff1bfc4ac87a89f073e0c93c8e0b0a124d6485c8727142d4d666c18f838a1249e420a47938f263e0c291852117e54d5e6a38d430a5e2f3293cc64b0c9a360a86dd0db061145c693c862c9c17382c83483f51c05382e1f783f11c1544e6833844120bd38168b897da937338142e989b92271376670782e91bb14d56447801731814d2637484aa9ed7407c7b582df20d94d16825844720b14d0e18094dd0611286e00983dc942f286c50b533daf22617a99bc44d1d114cd683c908b0882421a294c6c10a4214a45db467b8cf60852998cf1920c14cbe8258dc11ed14cb62229078a657381c993c17d1dfd4c963ea879b0b3d0f5ec0083d6a6431fbc8254f7f9efe408270cc3f51c314c7e32d8f4aa63b0f3403c531b948e49f212ac255052d4c567b79313a1163fa448e8e88a61b4b5477e84d320d94c16aea85d2a5f31cb419343d7ac8e0f5cae68619064d3fde7b296cb052d212e24c958d108a0334afb43238646212c1904fb38a8e62da7abc6ad25f13d1e7ab8f4704e2099c7fb4f579eae3eca97cc105052d37a66f48d6aa5e3013c0ab80dd005d4b96c2f80f28b8b094c2e2433789fe0cdc28052dd8f82272c39a52db8e5a0c8a96bc5db0bc2429a96ac4cf09a23c2a969c6690cda47327a0ca3b29151bfe7a08f788df3015cbda450d8a1a2ff22d6c6ff0b5a1be28efd40f23be569a962c2e520a14b0e1369318a5831c044c652bf816a4ae61459702a56f3fa484582671edd3dfe84682df1edd3d5e7ab826b1efd4ad64c78810a55f1c9c85c51058d361ae286bc13d0699386e7b9905505ca427a626d65105a12fae70d8bea869731348304349931e12120ccc349069609440cc4ed9a6c20ddc6ae8dc49c87) (ReplayFast.packedGroup 6 0x30947ac8e7a99db08ec6764e7d85aa39f249cc2d512b10b0e16193b7127129ee01e8a7a94ff3054bf58c20858724e405c90d70a7e29fc01597b301ba25ac23082ab1e260c2418185f7047a08ec20783cd079600bc16186890ba53c4e01589a723e529fe29f893921ae071c53f82f10bee02e427183e100560aac11e823504f23c4c3448397119e2c442e986ef09da3a6683796751f9139de82e96751f8d29fe49c90d7038e055c8c080b92f660b5421c802b055629fcc098e7694ff3a6453f8243080a119a86bc58f017124e69a789389f030aac56ec22b052d24e605c8add1272117423083f90c6614fc8c788cf0a0d2996afd81df27dd24e6c5180b914ca2b740d680dd009e163c1cb94a308720f8449c91a32fc124e692f895920520aac9f1893902024fba532cadd0172628c53294a31cfb10e473bc3e112b1299605c8a6515b9397e72f846694cb163c8c788cf294640a409a82ab2bf64f8c22781a104a229948df88510485397e93780c1318650ccbd8802f07924fb253fc287045229fa56ec0b915ba117423081c699e30b3c86b82cc95bb628c56e8cf10d822be49eb4cf194de17dc42781c695bb15bc2849743233648f241fc1310a0d113e09a844e8dd745f4836444fabfe1bac16540b9889e4edc56e844f1cfa39dc56e844f07c24d3c0ac81572aae02e441f8cf112f60c049a192b124be3d942f5840b082a01b44bf82aa99e3233caab8159269e4ffc18094dd095e30048cb9715304249bc72f483facaa4f1c87b40b99cee02e456e81b10b0e069c3c1878f089e555c0ab815912f600ac180934324be3d9433283a70bd6102c20a806d271e25fc0ef8175107e4bd49f440b995ba06e42c3897b089e5c743c19557269e39dca6f83e12db647546008f811cbe0aac1d39571017233c49514f81afb643da73bd34f15ba113c73b8e7daa5a198c10d955705aa25ecb4592871f0239f273bc44f276e4efc4678e7708022b74024844f12f6055c29f91bf29ba54049438507231e57cc87d8300aa035a2c3b7953726855376a8982aaa77f25ec56e8e772e3a14fc83e87830802024caab844f29be0f840ab8587037206c48df942f277e611440286650172461c27b98fd05161aba9dfd4df12f64c0ca9b93bf2f9d5186ab888049cef2b7422793b702b239dca3085eb1eca201407380b12a0151862278add0a7e055c0ac93b72aae25ec015840f19d60f34017934329ba094492f4e77889e2b7429f897b1cee17ac90f83ff1eca5a2c92f9287281a4d0a73bcadd2aae25ec1f0840f28c250ba73ac26f1cea098c21d8e76aa0333c41554fad899e3eb2a7dc6652d4e4b629dfc04904660c0408287e9256225fa8f7d1ef1d1e4d965c697eb173547be61e97eb18890c1ea008306a1f7543c92f82d295bb113c184928915b942b611e908e95bb113c184823d15ba113c184908f8476105256ec44f061208f4227830925122b727c0c0e70162542256ec44f061208ec56e4e7da106423483c90612aaa3a2256ed4df0056113c18485f712de53ec22783090bee3d9492f96cb060625ec56e82d32a1e071c29f98fd1cf313cc2074add8a7e08d4b2340bf817e2b74c414cf18bd608e47fb4ced847a103a675c2431993089c1554c8f98662016a808e7910090a5614a969c95f70a4415540bf817e4d94c41458d99da42b467f444f8b1a113c027950f02b514a66648d071a0a172c661444fb1464d3c2c694930b1a51dc675894b18661b04a87897b0ce64f5c227909b0962161c0cb81c2889f1b049eb85291aba03140f181b5146212c4b458417191e2bec22790fb19b133ae2c6950f28ee25ec168925f1eca57ccac285eb012e090a227c577089e166a619d08f0d811636c51858c984b39f473d4575984e30cc6168c31186a15d46124ba9992630b46778cf126d22d4a2c6cf81294625ec5d481f5126616348f793bf038a14d4aab80bf20521b041508ceb19d143eebf58377176e2d6443c887d019a207c40998ab2b2d423e5c38c3713da30a25d4c2ab1f02528c0a2897b211e46048c78397119e57ecaff93df2052323c360951704422ea49eb852921f633645db8cc3186e0d4cb055517852e3fdc93785f50541423e7c094a312f60f84aac8587250e27acc41908f2a2657fc8148e7f191d46be1e291aeaa27089cb23508f980214fc70d908e9f03505c7c095098bee08d4c518ff7055532ee2948cbb1765540e26390c29cf309bc1318e78aa0339747aa82691ef93e067c081c70b1a4484a0b98a314de1b0415593d72a023fdc2fa919aaa0325ec11b822b04720a3cc7e87352a0217d4447801709623bfcb74908caa03426c27c84ef08213e060e3858d23ae505cc518a6f0d820aac9eb82270642591c7fb853f0bea3e02a7dc7d52d5d4d7e11b823926bd53de2619500a85f46249cad395211950b609581292079323e77c942c8407080c647942f19b153c60f68b4ea9df4c843604db39b660b4a990d74b21094b1684692c51edd427e9908f689dbb191c58cc5f508290d3658c834c9c07383c76e8e02a11f3dcc84f90651112423aa72c2330485538e11c9646a9bb103ca558242a97b594416554bb879613fa018c0311c5d33ae6758baf0a1e333a85fc485090e1ee485f54b9a48a4acc14b48a5802e015c45254ad878e1aa424240c38326030aa0fd41f09b212fc796549f931e))) (q (ReplayFast.packedGroup 6 0x3e66827905320ae3e648255473ab6a51caaedc52d10b548de10492369a4f602469355d9914e4ba220cc41925d1574e11c889aa5cf23940e892e682a71b5c0948152a80b079c28e9404912f03bc34d8896a8e714d41e297d528e6122aae6c1e5010614c43e497e7285556e697e887d102622bcb088112ab6b0f143dc87bf0a6a58fa774c6631dd1401616582cd004a4012ad9c95f1ac956ae1398f6eab431e4c84254af8aae52ba321c6431579563e32d824e96132c242344d03807e340c9ae49df8376277a4a8d75f12a109861308d4303ce2fba130c1ef04c144ce3e8870b0d1244caa08d41114ed56368b28ab4a327464c8339091096e4262857c7b9215d4e3ea2e938ea8535c44a145583a33e0442abec4d7088e27ba09dc13b205d24c601b8930aaeb08d444d55698376573aaafd69d091128ee51d8a5280eb13d403a4ecf8b1e071a1f1c3f107c53ac658e89829c4b020c9b243e387c63892754cecf1d523ac2aaec58f0f4955565c8852d18e154b63db98eca0630a9c101c203131354b45db81e719b119b6336825c838b07c40e2815702b226226ffcdff20820fcc81855519b2614c45f4554f8f625572aa2c69b273d4ad634886632569550e230845f0f4943068608c2aaa7f02d45ad4ff3879a3fca0c1c1f1030554f63c887850d122c5aa0fc46b1613630c74946158c2a2c22398d41f0e6154de7d4915d04e63b2203ac07502e954b60f481ef175554a68eb96ff23ae4fda860c2a7199a337c5d68ce519c2079c4f85077a18231827f9c96b2e55345e01a8ff297bf14fcb9a854489e313c483b41699a2e2f7c0b48bbe9f5b13e430c86e50e6923fe47f862e931306ec4c491869f5712d426591489f173eb47d58f8a9e033c04c3d4ecbad3a6364b7f4e2d8bc638b4a7f4ea99d963aa2a8ec77f23993eb67d68f8aaa2f272c1ee5299b17e4ea27ddc5e31f751d1e94c8746aa13029420f55019dfe41842629082a9e301dc1ff8242a4a70a9cc3b829b2b0d391e7239252a9cb100cbdb54dd8e121a3c9eb505ba0a6416c261904aa977082403b802ea02b40541338fa8a96717e4c20434d82ba0d32a3fc5c92ad14f8e3c893e29e0b419c1bf8f04a82717dc7b253ff9a76583c6c053e3b1de4f8a9f4c5f70d214f8e3c88785148e0a3c6aa4c659aca319433b8d78a7af05744b79218a51b336c9468d0aa78f442c28343398672318a9e0c3e71e4515963c285649ddb44ec14b8f572e353a8e7768ea28fd717943f553bf8536630a9d1c5c30b761944a72538fa276090a37ac5d90de93eee7de8fb90bbe3eea7dec5dd0bb2175c7de536d99b648746854777a86649bc12f87770ac94dae31494b2900f177c4034e6384ea398a6d9c97b1eca36ca97ac5f51ec9399610b8dd51cc91bd639f86f49caf395c7b094131ef92c364078b0c988b203c62281e516cd4bc630c83de988b203c5868bd4987b30f4ab78c4490db4f044364cfb836a2a6a405ccff176633ec4058cd29f6b3ed47ea52dda9be1cd47c34c5ba9be25ecb658735148d311e1e283488b97316461e8c5b0b96311a586c1ed1619050e0158142a563013c9d145678866159a951d8ef25594a06614956f186d496e5a7956f16b148263308f8531dd46c637492dca0c7315cb078c7a898313048315199b1de355286bc01b1352618a811d0571eea0b5c81150b387f2121a4dac7b72411050e4da8142a15b53c466c502ba1a6181c7e84f63a6424b14360483f82b6515c41f4a978d922a5a73dce7b26de40a205dc0bb1f393d6609584c128c9397e3ff800d011139162ee97410c5d2916327875c916f08e411b8414893f110424f4533897614ca2e7c2630b9d1a5e0ae902a8a9714242a546958d2e15bc34a44a984e622da081c1031489109606e84248337066c2544dfb8e5e52ea5fcc35b26d52c763548f6284ab1f6c9b640fd81fa095255dc35d157503d608280f4852b19a414a4a93841a2a4a56fc20b15bd2b1601582a715892c1601582a71609271e10089c695eb2bd4c7b44a78b76129a568c3e115a125764ae945c96371efc6fd454f83e2153a560c78d1c892ae61048ac0893f12fc24f4a0b9572282a561c20d1585173e16b85ce916714e48d8469787222c6a34ac39116390666160819888531a5434b88ec85872fe49db8429058602e44598461215922ce2148bf9055608d486b8397058602e4bcd86732302071c14b82f127be49bc24488b321092fe621490d728ee528c0e348b397b2356c85986991b4a22cc5fc852117ed10a621490d701720b0c72f845308c2071c8c795cf119e5a2cc3f85031e2730048424e5f817210a41d182c32f363d6484244298586496c18480b9005610a497881ad0346024c4fa840c88530b0c86b925b2b9e435c05c84670cc60c241808135058600acbd98e5f30fe1bb421492a32501397e86b80b906120c0409a82c3087200ac0148e5f1e264662951c5eb1425466616a9198a4b7628c92d5281a37e105292dc2c321ae02e492d979b250232ec7ac804f14dd4a0670d86c1278e4f5a92dc2ab0586435c05c979b0872496c65d8c011eb229bc81497c32a260054c4095c92bfd496e9e38e1b233136965fa8da113da36928f9d25b0b764a028d1ca6f197543de3608c370a5e2e1a7acccbb14de551c8144f13900a595273dca6f2bfe40a2161d34f05850f261e4947e984b) (q (ReplayFast.packedGroup 6 0x49bc8d2957096331a3cbd595d5226502f658c80bd305d316e3ae8f6296332c6414d927525b12c6605e8c5b163209043ae8cf981325db258cc0bd18b619947278f65163217d47058cf90eba0a6cc6190851cfe37a267cc29b19f149c69d182cea3ff4ecc12140bd8cca082c0f8829b19f202f412e92d92d3a5f040f0801d06c64f7c93889eb23fe0ae427b944498b7316c04c85f30cca3d9408e879505360974c6191a5802a5ea2551caa30dc6365e14594fa98b71e5c2f986650416316c3be87892baa174c371829b29f5316e62d85f31eca2a8c513820b0cca4aa43cb829b048653ec12e82f3004a0b3a62dc7970be63d9495c828b01a60054a7d91a50dc6289c121426584721b24a6f864f048208f42f596cb1eca316cb2392dd26360a6407a93ef14ca52e40ec87b71b2e169c2068fa1201a47c4a4982651d814c6e96e86c92666193c3c9908525bb08e462d96470c9e182274cc79b0f2a0b0a62dc2390d92193c120823d0bd64c6c20183ff295a09e414d8c5b09c63a6262dc97b18b64b741614ae18faa14d457054adb1460aac0848f6f1f924184bb48e06a637193c98d87d52b414c6e364864f26365684999d257305e0aaa98dc2390d92193c2f596cb1eca0a5c0ec85a72b41435e3e890d715a540564bd921f131a20427f8c68f12de2c5a357c65f0d5d140e28185010c320f6a712d01522b9297601b80411bb91aa61fa8e2887ef389459e43d383da4cccb1e429f8d52121424481d90c220a7c30c83d3295a1aa424283cf0c221864c7a43d38fb61f043ac877f0b490a7e8ed94b129b61aa424480ff03b212141e7861907a62044a5685b7053e0fdcba285b7075e11a21fbc6a9090a476c408848903b218641fb931b05550fde2db86a923b61214a56881107a618641e7848903b203fca6d94b10d1a0a7e03d83b3290e47dc14f98fd148e3fc214fd22f07ee0a947498a5d1682314c60c829f18e10fde7498b4118ea318c6388c7303da0fdaaafcf6f2a464182a70d3cd0611536e35488110912476c0ec94db21be495c15554db8d5212141e794ad0a81532655b8463282d52c635485c13186557a9b1d26f108545f6023811d30411fce1f390490fe6244a891d4c9114524c61f68063006e24c410a917f26c6287c0f288330f8a536cc0b50f1808e607a776c063296251b2690c5eb2e2634843284eb1854e00ac7584b078e562c1a561c1dd03b207023a8d1ed1586591a36fc5f300ee18741ee84f307b608243a898ef0ba61b7c37193750d5a2352038d13b1eae01c477650ed8f7a3494ae346bd86aa1af2848c20529c1413e1f98e2e86435ac4a7481b9300a068c0dc96b105e20bdca74802b0642269c11a8397052e448cbf04321847608d4c5194932d4d05be0b783208dd7413c37590a4a09f413c8789090a09f45f4876501da0ae414c825901d11ae413ab58d4e928ee4702684d37b215e25ca3b2c7b70f761efc0e44579899a15e2159c76505663422559c5f328662acab57c5471c4d21de43b93c4868f06542278346852b121414a8486ad5b0a1c12156a791360aaab51cf23098e447ab50c1db15b507de3eb81f68db70d5c36d4dfd9c1e0b7c6fe569b8132105295ac2a7256904ae09594b0ad3310e48d656598cc65962b4bc20d0182488aa9dd44112b104b601e812ca65b422c9968e888e5b54ec39656958ba6261407e568f8f32492a0c4c7bd031249aa934c7dd24d1564636a9590abeb1c243218ac690c7218cafa8b20acf7270455856718be62b541c44df78fbe1b24153802b2ce21a2c3ca86851bed59c660387df054e00ac34586850f061b1458b540994b657b47055303a8124c0ab36d10b09fd2b563308ad4829b003403e814cacd7009400a825114a159a62fc95809473136c51c566788965c3ab2ec8d5227553b62f694ec800b133400254d785d25412463c81b29ea38aca3688c729ad596e026806d07fa026ab2cc5f508a61a42464c5f528a5074e2f783fb3081028646481d3014213a250fc5dd2bce0fb450f56578bba0fb40318930907f20fc4aa564d8e52492aabac23b2ae9591611d8235147f4a2444d411b823628fab21c90530d94d062eb862d268247d2abed203281a3c3aa8fc5ed260907263e08389276a07229aed3b50e1e072437090f4a5df45943c95099a5de22b2832c0a52a3e4ddc9ae4f738a12616c6004f038a8a360c7b98f0320ca4274abe90989ca325bc728564182ba1f4431d8645272158fe2f08d02ac7b044cb298c44901f203c1bb56398e022702352c6a5246156663db96388c87057432150ad99b233148568cd72b323352982c78b0efe5fec98247438f921d0aa1ed66f287958b660088f68cf7178c33d49f38056005c00f950f13e558ae3b89640a93352640e34a1b87520eac2db8a1aac3f2d3cb0f8b2aac2717042dc93b505895846a878174ac1708a415556058556580614682428c2f1e74afa95f6840f081c15582350c2d57f64c282aaabf713c40f0466984be17043348972abef2ac43ce55f58eda1dac4e04c8182ba32048c755eb8f7e0e5c7c390aea9430f5ca065475807a5284ab3433186622712755d47526ee61b2754cea91d55225e3608b87187230ac6098897167557a693d80289b4b20846d255e595064a12aeec2ab2a1e2942a19c7d30bda1df434286c315464c129e7d21128664f3aadad8350751) (ReplayFast.packedGroup 6 0x32a442d921d0ade307416a88af102621d446581170e4e004406587d10ee21e744d187c08197232c29c856f0f9e03a45a58ba303ca32bc07893a12416339c0628179195a1fc40658cb9011a32cc1d9854d08f1032e0eb81df2b965854c58401181d22d2c5d181e513e20dbc43e88e714b2216c90e8c1d0f9e204c43a8a11142a32843248caf01e24e849058ce7018e032c03e81790fe2062c0c7801111b615ea324cca9119603a41b68649055532e69f988cb01d22d2c08b85392b920234907928f076632bc236841708f127c64f88c9706ae30724f8c34f119630741a9934f194232d43848771243215bc90e48cb997227c4465934f196932e6c5180e905552c2e0668e8893e30a9465246bb8d761f349b092fd10fa1a644738d9f1b42632c5fa46bb83de079c5fe40e9853603a21c5cb0b154903a660e8cb90d760e2c0748cb513e24ce465649f1ad3a2e8c0f382a7196e4bcc43d891110f223143ed867713e25d5c65787b10d2603eca11848b2d0e14241d9943b196103a65d1969d01d232b4b0790bb0a5a32a285dc2a7196e19dcb4e8ba303ce27c4b07939f195e145c34988ef19610e2e65c86bb2d3a0d3c1ab8353192e32845638771017a4fd2074c38b01d232a21c5cba32d3a14b452b9275194103a604c969d054e32dc3e68ba303ce0ddc43c881f01d232c428b838b2ade05142b78fce81d35a741538cb70f9a2e8c0f3837710fa22bc04c853929621eac1d98caf0d3211f4074812299735a741538cb70f9a2e8c0f38cb921760ddc43e88e72672587465a50bba52632b4aed8cb517465a7465c82a7196e1f340f38c1d0cee0ddc97e88790d261a644628caf2d2a42ecc2148cb91965faaaedccb917465a741538cb70f9a079c1bb887d11ce5872949cba32d3a32e41538cb7195218a429892de993f1f043b792928d77307411c86212d3a0a9c65b87cd1746079c1bb887910fa21ec49388e71222327c65c864f1952576c65a9339195a19dc35d4c9fad3a0a9c65b87cd17465f646589647193e09f4284852f305e32d2b4ec2a305363292b4ad69528e60a6c6575695853632c2559c79702ba2aca42ac2dd10a90eee2f183baac6f0a3c15555b99dfe1364843554f974e29b2732c8811cc9330635582aa96ab178c5aa4add96a23334672979719c11aae3558adc96ab177c7bd423f99a62d546808bb3047e3302a73ca6505554cae5a88ce1199a550467251b5adba00dca734e6b96aa3404669979719e9300e8da85aa853f0a7ca4d98fe8a4f10147af451b9cd6112c7ed450d942e1434293851b1b5d14362868c02a1a70fd4b1b5055834642040d689f4a057104cac04f6981e20f4a70ad0d31c2a42c481588849c034cac8424459852a1162502d04b20aa3da47008a0520a554361fc8464909b0ab4378884c833700949da870f033610daa4fd6792b46197cb9d534d83ca4d329c6c1e727194a960f5869901e256e44564ecba9a6041cc584c9383ba0a24765463f8c7e18a4aa748718532324a181c7fb121a0ab4378830290df1c1438685d286b33dbc6e09060865b5104a3c84e6861713b4185424fa54a527a10cc32d05ae178c32d835910de21c48e88839049e000c10c474f8e9e1d2431d98ef003541fea5591d525652a2e545907e852b4fb4c6182949ceb1154c0f4e5b84ce5432612c5ef111d10fe16a947714dd0dd672d8c251cea10fc1ba563d807a178c755561580ae013c23755d3931a59e2ac8c83912165642687c0a50cb2343a61dcc3b2b2d56be1fb8c689cbf0ba472f55a1823a090aa94c5e3286d0f0e22883c2a86b1c5ca1a48538bb6214aa7dc1e72a8923fe03080390bb6181c1f988fea9bb13b4c2f475fabaa1d7a54bc5f3152e26041c454db89da53caa5cd659244239023bdc86d0ef552c629c8412a95b27942435377a21643d2087c3f3021d035622280d4895b13b42565261888a47e2087c04309b6043a256c4ad004a60da3f5c45122a5035613a8659014a49849bb80d4837f07cc0df44bd97fe2fd45e8802317f910fe25e843e821f1fac08753c183562a1c67d4ddda7823772534c32d14d1182e1c1860aa57b1bf495e8380a93b505ca94538b9e6a4e2c772546794ba3b9401a8de6972f254c3938b96a77303640d1896d150d49fe15382cb2e0e4ee409c95aea3fb1a6c14143c1a9ba47f2000c6050c5e4a5447c8001078118be30283e90c5d1466a2985b7293905462ef815120750f0e8e1888f002a005c93f43bf877e14641e153fbad5a097272fc04114ee519c72f883a85cf161c71340a985ce04a436b80a8a74763948ea82ce89e306d42788aae82a320e4485883b00820ba436a81512b21129e2e484a695471e5c5515391804e5a52848c38721214d6e0ee96a0a67b1784b0a43c98bb65cfa010c02107912c1e2e88b068a670fac29947ab81321eaa999c2412ba531161ae98a8885b03fc2164b0d988a164458641238132048a353c0bd2be5036e04c80da81fb1a9c07e40bd854e02f273ac20f1ce93b6690b8ed8a4031424900419982ba0662452c059114915862b08d7497e7112c5f949b783e226da253c5d1094d25764fa895c8793004c1e446f78bb21bda583c5c3160d4c6e3e9935aa5cf184499e52dd82ba4e42954c5f325514b6635186410d9d469672a8dc11d0d3d8e97393fa817710d405d842e9427191c5094de9afc2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x185451a91970a965c5213bc707111e382c20a8193022e2ad44e68ac514ce09dc54441938e12268c4b590c1142e297a08dc01b0f020d8c38087070e121f443a5875307121a7c0c48713023607c406f80d902320474bdd81a9189a090c1928786831309e408b89848237006c1b18781071201bc3a9869f0f320da4384934f0e2607c4091818912ca268c08d89df0c6643b4235411ba58e5c2c49b811b183906263a9801b0f020e2434f87130f320d8c1b4934f17ba065c0c4811704b6515449d846f13aa2b5c535895b151d06263a9801b0f020e2434f87130f322f744c98fc482470054adf406f85165bd200dc7010e0e1c243e8815d00361dc492f806f0e961d4c0e48761130a4ae4b6b871313d607c4a4e406f8fa2006cb15858f24be4f7c3b8870900de552405a81b523ee4ae467387c13012090c392925d05262a82037c01b27be1c2492f877100de46444f592b9164102c64c082aa80df006c0ca95ef037e1f44380962b24be1dc40ae8707094263acc6f89a904a61b3c389401b8fa248ac0ae87010e0e1c2439b934f3146006c03781c7282e3b3c3bf80b10246064c25090e30312331cc0782352aea081c93785750b03161489b8c1c8aeb15d489b8e151e0231222bacb79180a3a8c33b8f3f189112863a486cd2bfa54720c4c70921c663ac121872928f206247298231ad5a52a20c9c0b10fa21c2400d806f1c323b3c915934f0476090411b90e3039a51e474d81898b0a3b9c2ba4123803601bca0b815d03e257bca00819312ce58c2058c7d10e121c1c38098a3003601bc0e3877f02ba07244c28981055657bc4c988b880df53a4037801b31461f44915815d0e0e1c249a789eb0cd2394c05890af1a1246040c4846f2966048c4a48f8083131c244f587d1258e493c49b8c1c8163006c383815d00de1c244f586691ca6628c3e8922b269e163c966924f013748bc60e406faac2006cc5187070e124d3c393874b26f61ca42c792cd034e06c4a6990e903be324c72985852d8e307200dc15d0e0e1c243e89549003606e43d18d090eda068c384806f2c7208dc0c4809a80df06b402787092a9258e45678243045662c408c87128037006c11b801b00de628c0ae870704722b3cb0282ab199258dcb05822b1a1248dc2c78aaf0e4e5842037c7010e1207c408c8c4d053601bc11c823080df0a6c06c80df03e21d2c0588325215e06ac03742318fa263ac935937b0e5206ac3c340b182ba1c1c38487d10e9607244b9877f0462153a00dce1d31461f44915815d0e021c1c384934f003602c40f880d901c60464a408c4d0486057438087070e121f443a98749249e58e431d864f0eda19c468489a3094258d4c3380f322f6285c94240b18e021c1c3e882430e9216041559639130a1db433586708037387408e815d0e021c1c70f801b0b1e42bc55b82970e2658e4567401b82ba006c08e98a323ee02c4b1c8acf1981387e08e815d0b821db4684858f23ee43c407e90eb0e2538760ae87070e125524a3895a5050e02d42e092d31a12090c2c791f683bb44dc8a78ec12252419487741c183ba505c3cc81c092571e343c087c0924b1c5c3a2892b124a239c432859b062e2f5270cd1d70f32572a6cfd50f31c5355602691ac980715246014ce7a39a433265cc64d291932de1b58308996b2a4c1924cb38d121e440d281af0f0a35546f78786985f1dc4aca46178fa2185a616cc2f185932c63b8969e995f1014bc74ca58d923292656c06b27993296c3b8e4e99431bcc83b4c979e4233bc9f58ce88d4f1a9c4bd90fa98df0b0c2a24c639562486260ecb9118e231bc62985232fd52fee631955520352ed6a6f85eb2fde2b54341411ba9d22ed40db86fe8137534c02493bb013604c408d4bb5a9d23a4a5d1d34f0a892d2e284875d1b051b96362868b054e00ac3318a4713521e1458b8bb50f2e1e6c1a782a5053a1b948d894ab1a4a198c9138435002a00744479517113601ec2009815005230048848e608dcb291c3cd866316961b947ea848b03ba46cc7c14b4b854e00ac331868b0f0a1e6c58b80bb1f6a122c0ee81d92366441c4f98d74959f4dc43ec82a700561c0438389810d9d2a5e3be8a9694fb0fe464e4a4191b64f3250ac2fb02ba4decb544a1184e24a7a4f8c5f30f121a24956408d8bf21404046836b2d490be617c980e91b701ac52048cba0760ba453e48b38dd2441c94384ef0ab21f0228dc51b1fa521ce4bd870906d64d0a411cf87249514b60518e428a2714b42898bfa902f518474d46879ff2481a0e1c19506b6070a324d3ed05551536ade84792aa60eaa23cd5bd01925b821f7c8ad2dda569a1f1c1eb102d0dbe1208a5a82f338740bc83ef07c505e60bc83eb07d2387a0bcce1921c1032e13c80e880230044652836911960044c528ca480234d3c5d18cb50022032c65840118022325c5d18cb514b232a446587271196193c4114011974603a45a58cb514b232a43e781e513e20dbc43e88131196045c16a8c1d002219cc0bc8cb10a724d1c2b78479195e03c49d0920b1052339c062807b196e32b476e8f670d921a1c4598acf02da4bb4ae5447991961c9c0748b4b022e483c1e281df244232dcbcf869322e5062e351887282f32e8c065c5172fd500465d180e9169607944f8836f10fa239c42d8eb701d22d2c5d181e513e20dbc43e88e714b2) (ReplayFast.packedGroup 6 0x72472993ef052e595461e822120ee3574a8c89248393006cc5182ab065a1b8c38782f305aa163c08b934f2b5a0a1c187873303910c3e37182d3002e009400f91ad04be170439a833930ee0c3a19cc3e1235e2b244ac41dd80361b8c38782f30efe1f042c7820d022e4d3c92f825304a20afcad6828722164c14600853f0486298c8df985103b90cb6371801b0e1e0bcc3bf858f0246083408b950f12ea0cb487d82d312fe094c02393052d590cb62c7820d0e5a0c6c18e80fd155e0a2408284311be1080e00d98a305561b8c38782f302461dfc3e095310b1e045c915934f282e4fe49f8873327de56b40e4cf730a7e298cc3c91f082471b8c3dc80b10391045e3ca87890efa1e5c2f980bb0f82255cb658117038e048c371956103122fe493a82aa8247048c099c01b0efa1e2405d87970f2a0a6c2f987c101a6255cb65943902ba264cace942882471df43c480bb0f2e255c099877d0f1202ec3e087970be6365c3ca8117038e53a400d934f03121c1414c917b191d045e3be878901761f044ab85f32d9610e43cb8795269e116c071846101ba5a2c95c925f0246080c08b83e131460aac0c4870528ee40744ac8c4b2045080e37181c9831204ceacd82aa82471df43c480bb0f82255c2f996cb08b65a2c07187970f2a1b84a258189156e0aac0f99634822f006c3be878901761f044ab85f32d96118422d8795269e360c2a28202817717cc05d81c91eca1e5c3ca8117038e4b1c00d934f29d23ba415098a3100a47c208bc0bb0dba1e5c0ae8795003604cc0d681a3009e045c08c8a8701c64ee464094df0e69045e099955b0246512ca5381170f2e05742f9879500364d3c19686891bde442c8c8853f04050cb6099955b0246512ca538117017617cc3ca801b269e3d94958925f2ac2080c27b853e840745048a5912921de235c81f4133824607240998d9f02661e5c3ca8ab702461efc3c481f11e7504ce09982a30f2e04cc08e87950a9e007c09187bf01b2037c2f980bb03923d9492f916d022e1b743c4801b269e080c16a94772b6245ea101c29b003e529c08e85f30d221e5c0ae87890f2a19cca498203065a23444c8853f2e290cb6b0c82352e5605bc9049714826702ec0e485f31eca1e5c3ca916d156e1b743c4801b2b360aac1038ff7044e04cc3874293912e32446718b5126d233920e4c7970d1217cc0ae910b0036045c9a788f682471b743df879702ba1e54b4591973066198c30c872f270e071c22d86a4822f006c3cb815d022e17cc344910b269e300208bc0bb0dba1e5c0ae85f30f2a006c9a78f6524be045c30c98330ba6048c0e39181018653a496381c905260f3440b8b968527585c1ba813e8393460406181c702ba42049da41238dba1e5c0ae85f301763d943ca801b269e048c6008d830e6613f41e68193256204ccc518ab7040d064e08c89b682674ac487d82fe822f048c3ca879704ee17cc05d8f650a121efc00d934f1dd2360c3c99655022e62341ba4117822e1032091c6dd0be6006c3874117823a08dc02398a32bb902ee36e87bf0f2e05742f986852636442c3cb815d28661a1434682a70be61df43c48795003609dc3049835022e301c05d411782ba5a2cc508fb503b23e7205dc0bb198e5c5200dc70700361df43cb815d022e1a144d48956822f006c3cb815d0efa1e5438087070e121f449a7811719ce1f040e498093146438c39289a90e162b7cc19865324be33c4b458cc704ee04cc09194e92a92071a099c1330326419a13bd4932aae071a0c9cb7907222a9c8c98c48826716346258f988247048c2c68c4b219e42c485e88d72059048e86891011f5e45ac8af9047202e176c2e7411780361e5c0ae87950e021c1c384818913461c4c0f896cb01c63b3ca1c81330246065c02b988081630a9c01589808037006c3838701022e06241b1806f0f7e02c408d87990f020da41a787d1269e63ac3af8241047a1b34327871303265a2c13b94b31f8909de49b846d0672257c6ef8bfa832761249194179a35a005ca794117803624ac39387d10f0260243848ce70162046c3cc836306d21c1c9a783a5022e4f540d781a5270e534c4f5819324de05e474984330b0a10e4760914f1f4258f480641938e4e259487489a903be19c414496fe82f306940d7872702ea12044fa8aaa82eb610c32441178236421408b801b0f321c24495872706d24d3c8438eff099a2ecc0be880a822f02c408d801b0f321e043e8870919ce24ac1d28363301251e408b908709ce3bfc84582f9047605d4266846f1c1631920bac2f9211d045e3cc836306d24d3c19682f9047611bcb6384151c163af2058c11b00361e041b18369069e1c0438387090fa24d3c06297bb036e02c40c4892b19ce60243938acf0536045c11b97cf065a39ac8428a231419045e00d83690fa21c243c087070e0202c40c48ce7159e046c14d8363301251e4495872704f2045c4d481a9036606dcbdd80c50f320d3c12196ad2c0245dc338929b02ea45d420a89f3123e108c0bc84e715b902c600d81a903665eec3c087090fa202c46739809159e1e1cad087128163006c1b487010e0e064c01580b08327006c0d481b3036e5eec062811b0f320d8c1b4834f0e021c1c384934f01be036407181191ffe04744478c4d04ee193c14989a312d64b940c94293854e563407984e712ba)) (q (ReplayFast.packedGroup 6 0x12e48ab477984a60aaa2b6c0531ce9156e3bc86828a9b1534ade847907560ea48e1855b002e16ec2b647739c923c542258f348ec35e1c7448fe921164184051963e8ebf178c13994748e9725ac9e047358c221c92396c77d0f121f02392c25329d907ce14c96fc838707cc0e14701acb2114c36ec6cb0dc90aee19d95a5016a172415d81b3189900fe01f8039008a3722366cdd91bc51b1e40280bd1d351aae1ff94ec857f07ac0f28b8c84a345048a884c71e5d06561b5819524be4f7c15f8a0b04a246fcb5646a582ca59ca334c5f72826081a326c01b0fa24d3c589464b8056185a324c02b0d1a37bc66489a48c83603caba40bba6f602ec46746378efe1e2c3e0416f845a05ba30fc7d100361fda2f2c7d30ede4a9c91580bb0f81141612985048a6b14d4c1745cf935a1a1434585c3152e2b4a2c0c9a931f915f607883e280d712bcb23921080d301a403591868aeb1ee43df98ef1c9d158e644960f18bd1586ac1967e8a976024b7e82428a4b619c370966e8a0b28fc1214503a47e10ca250c7c907c50e7e24581df0a09094e12986410c9a0e7c32582a7005612846c18c070a4a1f7c2d3859f03ae07642be93330d8e46e422889b90026005c24485c90962140a292cd7b0a4a5542250c4a12666193450c823d04a619041cf86c9075246e422880150a96194c3e18fe72139152e358914f1f423d2c76044a184820a94999823d053a1904326839f0d920a9cc0a83a92b0211acc618ddf0941054677f908d1d12422c0a8908284a710e4129453382fa215227ec0371bb50cb6c608d7509de0cb2250cb3d18d23c5c9b2446d860a0d7c468439f8c9619345d143758082535a19cc5611aea630451084ef0ac50cb63b987c0863b112ca91430f8ea622acc3b951e841b17941cf41cd80de56c401282bb2ca1048e18e82ef0dc6041c0e6831d02465a6c1874123863a073437182ef2c4a1e643cb8781041a17e4024870f01320cb4af882cf24224f3cc6b8017004a007c8d68a8708d6048c49591cd13521c946df8412865b0bbc371870f0e52041cc75431d803607348428799039a1e343cb8ae300910a466039084839b1e643c6830f25f60ce42a286e3061e1e343cc92fb06720c7410682910f0214f4399892b130a263c0b982a705de0734a5089d92506050419684b086730c3c14886e305de589404c83392f762a1c18c82430dc628da19cc30f0f321b8c177962506c655845ee432da4664bda18ec7070a890c3e3cb804885230bbc1b1947884071b8c177870e83bb425483a8e0d0a663c220b5c42b08d5041e32793a880f3103ca6d841480931b8c106801b00920da41b5878d0f320d8cc1582d1059a009400f816b00f2080ca87929b08aa041c495831b03ba5f3c148420380920d8c03c86e306d60b44012879930561e3400d820d04060a46b098436840701241b483632ac21b8c1b5879929320764c1582d1004a01e4091926f059a24ac18d829705561e3400b956300364cfc7c893dd0bda090a091c6e3041a4b3cae385f9131d041e148812315f501e6371804906d60d8c16682d102d6007c012878d06d201e494d830f12560c9c101828f15f64b64083430f80920d8c371836b05a20094166816b00f24a6c15d950f0f3208346f885f908c90aee144825880f30124371836b0f32006c9bf804906c61b8c1b5879905a2005cab1878d06d2006c9a7807884071b8c106892b064e2604b1b40798dc60b440128017041a584c8d6825f126e3a4c60e4049a69e1b8c03c85b90bda1c342fc85fb0092558490182d1059a465c012816b2756097c10182bb0b1e543c729809a857716e48cb802502d6080c0e384652a1d080e21a858f26f642bc1938947199107262c68c9682471a8c08340498ee2497c03c85fb0bf21c342f685b900364d3c371820d31464aec02481c9046e080c12882bb2be20b3c90880171f2258b487f937b0b1e56b455781228577472c8df976c8407628c3b8925f269e0aacac3825d318643748908ecf004a44fc17382cf20fa3dcc29f8a630b0107262dc804931464d3cb56958731863b3c091d22f1d363072024c13502b627ac02493fa80f31b8c10680790fa6260409181c90b1e1dfc101825399724cca101c3a50f81077699983a4839358acab081c682471b8c10680791302048c86e863730b9048e371820d00f226043e9801b0efe06d48f3870f0f820bcc091831d05760c6c5579709113601a4023802e8247163c3e9829d266625d487d96fd0486011caf9407980f21e2c091407980364eac03c9531038d01e60e480e5043e4dec00d934f0dc60aac03c84552d160774a9891b91c4e45b410192010a0e23da101c3fd07f65ab20f1d19f2f8d077615590af0dc6083492f9561156e1aac728407983920aac072821f01ba10e4857937b269e1b8c23281dd03c60bd48b68ab700f249bc14b8237047225641f093171c1501e6106925f057e0a1c945802f00f201b430896ac80f3187c120807883c7006c9ee41dd80361b8c76141c980361b8c10681c924be311405a8b0f2be647dc029804f05560a1c12985d30e1e006c9a782d5048618f478141c9a6f61b8cab0916d039202d4af98259002e0a1c19382d2839342bc9bd86e33146539c87d4123822e48ac09186e300361bc49a7856f0efe54c438787c131460bcc38882ab065a505c10181e303ba) (q (ReplayFast.packedGroup 6 0x49fc07c94bc8d2f1214a56813523d50e4e0ae80b5034606b4549802f07260a243f444b5896a2252334c5f92d4a389c17f442388460d22326d59114ed173674e85cd1d423ee22e6c2711cc5172e99b908a8b0b00cc2eb8d0e83fb20e40fe883489f31a049029888863b09cc18e44f78ea6100c5d144c78c22194221fc5cd0b7e1a4216dd7fb144d0656012966b05a1060e2f58650817f193cb2640238b1e1e5401180bf0eba421427b879b032a02e404c8415292655640c14195a69e360a05fc0230f1e1e549a78b130f36057421f80bf0c12065406f80d90e9506563cd815d004613dc4bd843f017e1824134809905364de416d98fd2ab239e205fc43f017a497c0f885873146065401185cb0f361e3c3ca967924965934c018585269202fc408864d1d2a3a447428e8b1ce213e41318c491caa131ca518efe8c9b0264a4981ab0562103a21fd8a3269e065428484f712f6008c3cd878f0f061e542b780b9055659e492598031d1225d4a879493037206ac0da8d270d4210fcb8481e119f648f48fb821b2c0112ae5ef909a84d3026495a83c52e7106563ca878f00460654c0180c509ee1e6c9a7826903e22c4c04c829b05b6556492a840f26f213ccc7e42db8132060a134d34f09ee1e6c3ca8c6e832b008c3ca86092c9a59e428484f729be193416d8269017a504c389819510e509a63ca80232cf2593416d858731464d3c39b80c509ee1e6c2b7925f10e64a2425582690b0912ae4bd87130d2e19a2134c5f712f612ac0ae867302124ad413480e904f23b4c454956f0d7636e2134c23b20b6380c13482351fda3f9447f8fbe85b7161cc51934f09ee1e6c3c787830f2a15bc33982db1e4248f49408989019a496c05e81f124be02fca4888112ade33dc4878d0a85b725ec73d94a3282633c416d47519f0a103a27cc2d51d2a176436a84f91caa282411d8e871b96130c95e44f985aa3a5410788890612556474344f789ee1a14345879b02ba1e0c4ab910b0046173c30444f7a69e4214342868b0f3605743c189572216008c2e78c0080471b24451879b0f2a234416188ab31fa228c01183ff08121e9c46885cb0f3605749a7858f047214fc132921f09ee39fcb958192804722ac451934f210a23443c787832baa17ac310879b02ba1e54c7e88d7017a07dc1208bd91ab6300458b875126ea23bc344965527ea008c8e39557251222948d14023881a414427c83531c0a34ac0118d2e91af228c74c88d18c9e228e2c7878f0f0657542f5865111461a0c36196ca91471e3c3c195d50bd619442e58795210a1fdc9a78a168b971e3c3c183e10b96228c2f5841c91474d3c1f088a328de232ebc49084914760f42e5c3e10b96228c36188ab8bd6163cb6548a387c251bc3c787832baa17ac3cd815d31fa1a0c5528727210a198c973910c8b971e54925946f2d2263cc6f64585a69e16143ca879b02ba0a9c4bd95d331fa2e5c71f90848b0b1e543cd815d054e25ecae998fd0e4e1f443c198092d9e0a6c2b7879b03ee16143c180bd27ea0a9c339858726ca29fc7c685cb2fd63d2464443c18c760f02260c45b243d0dfe782837f0981225e5978bff17a255045fa4817ac762562405cdfd1bc518960d281af03c1159e0228dd68087010c02096068a9f17042dc865089e3304c61b8b3b312e30e220ed5d50ca10cfea638a7686333a2c74a83751ca90b4eb2c91d90909032e1698053235a4a2418c988f01950c6694483092aae4702169d289290a014c0db81b3083a077ca40988f235a16ec065835f060a594416983050632090a0cbcfe9211609ac82841538f820cfcad840cb80a6032c0d69589316204c408c92b08197065ca4085bb0152014c06581530962009400f854f01cd054e0cb94810b72489c99d80a901962adc8598a6f0e6233a467e8cf502a6509a065c197290216e491385bb292602a499d8053035206cc20e81df2bf642cc9138731019651043128153a69e1632065d5f30196561a054c0530ace014ca42933b032e4a248d68cdd23d2479c2dc85bf101657cc0de81b914de519c0d581b5244e175427890b324e60c2462680a9112e228c40b8152914738946169130912f4e2c6168f24902f29bc40b84c7185a449a40bd49504e2540a405c1ab01b22a1c4b5934f037a14fcacc924a832f161c0cb456783be4f02054d0cb2086404c79a8fa722ba44bc13180a8832f0354a4085bb032e15b4b454197832e046408f80d92bf634947c7856682a73b440a9903c8c4b44ac4a68c2c883b3ffc0d98a9a81ab0fe4988841d01aa451c1fc80c8883b0fe42768a1a81ab0fe466580d507f20eb406483a90b6e0eac00983dd09da3e7cc2c83f9075a4cec064948f12d211c41d485b70756004c1ee84ed229213ccbc78dc71d7e1074893847f0c4a3afc40b873110151076139841d114620f4891903b1e7903561fc83a90b6e0eac00983dd09da0324c2c914907f203241d485b70756004c1ee84ed21860fe4064978f075216dc1d5801307ba13b479683f926760324bc783a90b6e0eac00983dd09da00542dc8ebf01aa449c890843490ab010413882e329491dde0608777074d202e7968f9f1016452240bd143089a3afa405c27311951f0e3be87892ff627c22cfc7d50f2a167a3d1d2b309f241fa3c6c7950f3602e2328c2530ca11e1e1b585ef2a8652023c0cfab2286) (ReplayFast.packedGroup 6 0x322428b8562921f243c6358b9d11a2320cc83967d191a317c2878c7c921f2e744688c830db232348b7967d18bd093e1278f9c91a32e749a78c8911a232344f688c291ef15dc63e427d82c609f4486938d062e345cacb48d78ae231f2468c84918d64d3c6448a591187628c62f48498c9e1f445164487aade31f42918b9c890b1e7c1a4c0230f410b4e7d38e5d1eaa3e8c7d495e1109253f2081d3ed0e2503fe01585f52cb2121c24282d3069203fc3df87b9074611740158103005e510c85f962d0eb6100c3ac47578532004238fc71f04451c2e00d87d10b1e1d5c38592908d07263434142c5a5ba06f416246358036481c31a8686917b0f3486c48ab9c3622aa37cc64f0df11e063c0910e91573e847189151221e27f48a048a3881a1e1c2094829b01e090a3eed80f08291eb66dc8da12a82355a320d6552109061eb22818706d619020c3c64104a61a340c3475f80364ed2054c45f015112fe222875e85b71e2416d4375897e0dd2352c5110d4907060ec81c08f47178c72d478382e24c72305c2010c15129e39584a68eeb005445146c395de1e8a355c6110d55012608b804889fb011427e45758d8615d2391c5f92d4907560ea935a8043007c01047118b762c1a383d2490ba5094612889228b7b11149b9459d8d123fc22a6c3831dd914ee1368eaa8a6f09acb2144e980263fca26ec36d1db111b61f0940887571f44afb43558d1e54f20e2c1c52bdd0c6e03694f083331dd40cc4307a5aa2c520a9ca6d0636054a118c2e9215105e6a4d913b113505a60bc8bdb31462f340b48bf117d24d3c2de8bee83e71424a114179a69e07cc0bc98a3179905e60b4934f17de2cb45f881790f2623020f9cbef02f21e4c15197eb179905e69a781f302f22f0a0f9c77106c6006c55e81c9804648620bcc01b17de1f445f481792fbe0dac5e692a717da15c490e417980362fbc3e88169175e05e45c8871306aa193c14c8bcd2c1e1424c1489da82f32ebc5f7817905462f341a8960f17dd05e600d87d10a121fdc4ed4169854a2f349a78bef0f9e0a9c596921710fa239ca0d934f0f2614249a78bef13b605a4129899f0e4e3d9c3ec89b30e461c1c4c087c082d34d3c5f78bcd17b6257cbf5411b82d2193c08d928902d204fc0bc875d1562142406584050a76090c55f964d06c20d3c1b38231271105e6384811ba51205a43278169023610140268aea823705a40e4850902f21eb409f82a305320a94121811b0026534c8d694411751046e3ee811b1be507260bc87dd0eba49acc6f98db258e5fec41482cf003e07ca0bcc1690e6e04fc18381790196035420290891ede422c8378e89317a381a0bcc1c9060e05e41d5908482f3438c0bc43ab860e072496385f902d23bfc84184bb17d238041fe9834860f193c0b441c9860e015c61283070c66015c0b4875d1562142429d95471efe3c840e4856f1a490c1ea208ccf175e51040b4830708da1d741d580cb007511b6a4484031c010eae1f087370eba03542028e211bce597c71a430782d201ec70085090a765fac6774169a91a1e0cc2897e50f066144bc780d5019614241d683910a6e1f6c66583a9291a03241d587590b7659e455880170e221ca4455856f0b3a15345ed81691ace359427488c3117a13740a58cdf08da0c1a455d48d30a22ac409f97c48f0752343c148299c02139c5d74783b0a21d720f9c1f3048504fe09f86cb0d8a17d414e9557111e5204009804d0a0a35a4b7e8ed704c31e0c0e3413f8bea0ea42fa92cd11564d3c130802b0bea59644bd867311a20d3c09f8c4711ae3804c51882891af17d404b888e827f23444558797148a4d3c09f908491a323442fa94df04c2045c9eb80b891a317d445582610f2a0ea4522878c9157008c13088ab0bea537cb65923b0e4e00ac56a86832ce25934b2c897b2aae223c9448bbb002e510439890db19d122ae2fa83a904c200ac2fa94df15aa25ecb658527080622ac944871b19d62b82455c0cb25ea4a24c5188a99b7647c2452c78d2621098613095570196229445c97c084c317d4b2c96cb1022229415186732aae60bc1308e0117e22f9c4878bcc90532fc45f38bcd10522fba452c0991ebd228e01280b514a122562f385e322b922263f784d1a10a134477f482b9dfe0b8c82c48278046518a13fc69b04fd1b7632784148aff1ca4322897289074c34842447f95ca3d1478f84d322210cd619a908286e70dcc022803d1d4d0dce9d78f88807f00fc6e68de50066396218fc7d1129d09ee22d86dd1056116c8be921f04f6103c8be845b0cc61a4413d8edd036e5364a53879b090211fc1e28a470906543c0d9837325360da418f97ce89071e143c8879b023e2c0c692427b88b6537c41581b70f2e5364a53879b22fa19cc44a848315ea15fc6bb827b2e0a11fc523891f253509ee6bc834f018a4fb44518ca90d2609ec4138d3916d9120e22d878512f6537ca6c94a70f3622244518483114a076c0eb95fb0ad12296a6c84832535228e1b48174912b116c43985eb0b6e0f8470595bd11135c14b13929a90e7198c36e869087bf0f6c29c83de8f4f0594140452d87fe5372067c1090a5a033a3c7c3f30072178442291a7111623e41cd86772ae516161c285848e9731fc63d8c311882588c5ca455b8eaa156c3a68b468d771c24b208ac68d431f243e28c5e81f3)))) (q (q (ReplayFast.packedGroup 6 0x6c2a8802b0b0248641b582b10a961c4cae993ed0fa230bc59097ff0c4208f434182411efe381c837932b07d642122c0c76d0ed659ea2a8c02309074d3c00d87d1090608f44a144838906006c32581bb0ac5120e00d85510eba16041b583690aa24d3c00d802b0c8a18ec542856f0b1e5234a2084831d7116062a8801b00562af43b6876b138247ea2a8d8a30aa1158e3e896412fe515462a585510b1e15bc284934f003632dca20908b26da3c8433b90008aa3006c325454b8056094c2a8869f0a9660b22a8c02b1d3e18d22a5c68b0d0a1602216c42d237d062e9a798a31a7e062c2a58d65159a363c76997eb0ade14243c9864f13b61c9c91a89b300365f120c5c2a5053a00442a88d85269e05a469f854b1aca363c2b197eb0316276a2a8c2a716e234fc0f5854b1aca05a43578a4f03ea437cb4195d11b2614246c58d8d0f9254540b287150aa11abe0b482a716e203bc69f82530a9635946c785630f9e5faca1589db00f6508486a94b08a974d3c3578d911b1e1f2c0b4894111ca46742a586ef16e24d3407787568ddf0a8c2a5c3e10a9634fa357c2a51a7e0f849a7854a8c3f0904703454b9b1e56ccbf544c19c0e0f7e11d8f6e82e31bb40b843dd95661e5c0ae874e871717acb658bb486371e346904277af0e008c1a5402d83ce00b4a8a406980d24f32134c4392749091e34c87cb279107c61b38763262d0646c449533287e3c720b8c4ed3036517a07ccf952799037e12c8b23295503669a182cc8123008c04880d901320a9cace8fcf20720a6c12d94251966090a048c117054e10fc011897b01b202640488edd08261a4495a84150cc60a6ca49888f251222e400b824325c612c483f409182e20a9c4bd843f01be0a8c06c80911562008c3e898030cc62eec3ac88cf069e5934a318099017a07c492f836b01f2064437594932aae3f120c8cab12cf21424074941d04f237aca69854a82e30a9c21f80d90122008c3e88759119e0264a12836b28ee3f1206fc2a701b210fc0488ab12cf2537c04c838b0bee17d420787d101b2026406f80210536152a06fc31b07bd024604882a712f6008ca31853f01b209a415382a30a7e142405e867324be0a6c843908d26f240c406f84d909aa3bfcaab906081bf02f47f480e9189241448318a47048e1ccc6998bc51a5e588c68840918046518c29f836b01b202640f882770122064445e840e81b302f41ee802301b207dc0b88117292613040f8925f01be046462498b115f11306153817109820364011949307c22a9c071826488433fa47b78263231105c606c8023012103661b1879702e21e14011946301320a9c7e284c129260a8c0718fff01be03649838af90aea25ec2108a470c9e3b7a1eec64f022e0f7224ec3e10542119c13243dd87ba008c1b588ce87bb034c52380230122034c523872d07ba17ac153811f047a046418483010fd2038c0d18db287bb045c01194630bd6026415383dd0f6e3bdcb6c849d202a27740b9975b13f214fc451449d8d1226744cc43dd8c7a045c01185eb06d605749d341718046518c04c82a7069e1e5c3c88785036e575424e836930920a6c32783dd0d5e05c4284853f259213bc1aa86eb06963eda0b8c1711e250f76523879131de02641538e4f05365674b9d42b18dde0a9c3e8878513961e6c158934f03e2187c1ee949b190a004cace81a90a7a1d7484297a7243e0a845f5461f81f61f44c01861f09ea090494d98488ddf1f443c289cb05620da41b186ef30061b2411c97ce8ddf0f74009801d2f4e55c40bc80710e250cf600e957100e10ac61eb96eb05621f4419e8ef10a5a1d342f5985f0c2263bc2e9896f0dde008c787836327ad0ac639a95ed2eb20ac239ac73507b6570c158c619148e4d3c15847358b3a600400991fe8563151415883d7067a167462d93210d822f848c2459d8c22060a19ec75d0fa21fdcc2f42b182ba1e242f9877d13962bccbd78013003a0ac419e90e30e924b044b9433d8be64d72158c7890efa2bcc00989cb2bda600439a91fe8357183c0c14193a8a253fa0b8c7270f6e05c4a11976c82e305c446780232b3105c60d58193305e090439587270e660ac4944880d184a5d6c00b80570a02436c9088170856306ac0c9982f0e4e42143c9834b0f365e1a0d5c1930f7e60bc120872f0e4e1ccc3db84e3087206ac14d833d056208f424e859d210a2c24b2a449d86d6259219ec241032622e4c2381ab0f7e0fec280858f25220d5422988432df10ac62068fad0939064e071819283571cbc3df87b702ba1674acc41938482520c0c992a10232047c20687e91179064ea4187bf11de60bc120872b0e4e1ccc0c9823d081a0ac419e918b02e1064e0c9982f01320a9c3109483035657ac57a88ef1c0212f20d5c15d0356037c06c86a592d62a1a0c9c15d0132104c1e681928ac734fc6c989ed1b1d05c611e8deb1976421206dc171308e036c7a1450f826a4bb2243c8c30a1e31cc9a78c8911ee121a287cc7d0ac62e744688c830a1e317c4f38b9d0ac62344641850f18be1cdc487853f0d4a322428b8c87239212442b88c4f22be331c51746a591a2320c2b18715173a243c644851703d215bc2c196fb18fa321c47188c50d49158e64698a318be243c64484870ac60d3c46b8c87123f1f4400d92a691af243c46b8c888ac723446418b9d121e) (q (ReplayFast.packedGroup 6 0xca420683e1047a045c013825304724cc413b81b907d60f74a8f43eb891a18521eed3310f324ed433794c114761bfc78091888653036c842801b0f161e6411e8117004e131ca4b92c71d363bfc0be8169265a595419485a7086a10c40ec866709150e7e759911d088a444a09dc23d022e090409d801b01b6573c8428e0725de036c842801b0a9e0f84ae780270472131c9638eff02fa05a4600839f0e46520c16a85cb066d0e7ec25850103b610cc99a413b81b6573c58681170056090400d9085073e459426392c707722c7c09d43b98036036c2f68a130dc259b4600439f80361e4a19bcfcb214654a47ba413b803617b4328861101b61bc4310908509ee381c1cd8be5179604ec5df419784a6006c06d85ed032e10342a796cd22160e7a0cbc611078a19420b5d0510772422a059c6ff2b0e3a6a013c55704a6006c06d85ed210a009c0598651317e301c30794472cdd02ce06d80270482155c00a840d2f363092013c0db210a006c0b58c01016e02cc05a82410aae009c01280150036036c2f68d83081a524c6128b1b1086638c27f416b81b642142ab8027004a005400d85ed07ba0fac60097b50b8e638cb368dfb0a0217243448239308e05ac3cc8337032d171e3b7935287d709042ab801b01b610346c143dd8aae005406d82411c0e0fac8d6840d047a0f7428f45578036184411e81170bda19441f084c70a3f41848458f6f0a16281c6e08e89016e4cc2285d08b1ede4adc13980b51d1113de06d8e0088f7147c0084459934625ca213c50b0a191026993908487d7036c842839b87d641ba1bfd0851dfe3c040be889682771c5c09d4197a7221de209dc7432a36545206dc0db032e13dc08b813b087208f495b83e106b10c3e6e08f6e81b704ec2c780db09ee094c355811702761164237414186fe3bfa021c0431dc5036e37087532752045c12980db005604ec18794e50282638c2138a1315820ca42a24141828204dc11e836b05fd0c3e370811704a6036c015813b0736331cc7184ef002e2244234846f061e1e2c3358a128737045c129813b0ea6160c2378403044b52cc56081c681b704ec99c8225054e1aac3a985ed0e1e4a649da853f0ba21b84a2193c703ae036a112c225080604ec11e8e7c844b1d4c392860d0b8e153ca8f94630a8904ee09d81978ea62e8a09dc3ff0276065c9f698a30ef1065e1128795032e100c99882250f2a100c1f087990cfe161c11e92410dfe1d82112c403032e045c8b2413b8122065c20197870122065c1ff840307c2089407d972d047a0a5409d809122c904ee08f813b037241847b792b72a021fba112c0910212065c20483ff08060f843a991651c0e4cc4830906f211648c492085570bc2018c9da94eb05aa54048b082fd1edd065e11e819708e20ffc20183e1047241848378f6f22c63f220cbc753022e10241ff840307c217b48458e0720c241bc01c85e10736065c441888d20f220f432c847b20a2080c810823d04723dbc8d38fc90c160894a95447b847a0ee683093671edd065e20190610cfe0f842f08913110e24143398fe9138a61b47b7826d032e5eec7444351abd200a409b8af4856f4a6c55787a48393136c6ee418d8056120c00d87d1031a33fc1b595f5090a198401185510c722ac20c6c18d1a5e07246da848300360044c518d5716ea07ac1a892f310ea21ac9e280bf1a3507263e8801b090606346978b753146355c0f58011123e0d3c1b592f3017e193c67f88791a36600c43397011b5d06360c687090ee20d840e48abe831b628c1558cff3146355c0c6835718f5063639980113146355c3e68b7517fa203c43e88af10ea07ac57e8b010e6e1cd40b282b70f5a368434c92a510425e5c07889452b4e11ec1dc85d7014a00cc3f8881b11f222743f1818d083d0ade3998729020a1ab49f782270fa20adc1a287c08e6b120c6d787350a725ca2399d8a31aae33fc24187331b5e31ec1ab97c30e6b0044c518d570f9a2dd4407887d115e1cdc3d68da110422514ad385d711311cce68d80113146355c3e6880f10f2219c9d682ad27bd14ae0118a2e81d338243ad9903063e4a42069c53d210900460748d7900224d3c2418db91b7a14acbf580d281d32ffc074934f1b7103a60748d590b2227b4bf58dbd1092301235dc35d24f903a614c871300230a8c07480911ab200446808487269e0d5c6dc93e110f2219c35d87d1003632c405f8d311a3a2124b808db08d7735645ff934f1b7227b46de40119ab24d3c074809107c22ffc0848db9242e21e440f8867124e0dac35d8dbd1ab609f40088d1c81d335e415180e91ab107ce3ea81f281d32ffc9a78a591b710046008827901d22ddc5ff87351ab24d3c6dc8733242e61bc6de47358532004600880d3b1463562008c36d05562ffc58280d310c636f43e481e700220ddc43a9239269e388c84285450a7e23bcb2399271b451cce58296c110c658240c446ef9e8228c2357cfa522b645141ba91528d3f07fc1028f6088bb1174452464b80da545a2a8c117072d152e14c8c90898f17bc1fd84c68907628c241854b269e006c01585510b0248641b582b10e2609e432585c30b9216ec4bd913315a608e455284390a1208f4120828b211a41bc7e48f6f1c0e179c3f995af20c251f46dd464b803600ac2c084830fa2574c3e0864b0eba4d3c71f464b8906) (ReplayFast.packedGroup 6 0x3f8474182791ba1002628493210dee181c10089191242246c8d3883d11f63994109862b001200f48ee88ed04f2092432986752026561c7634193866e55dc319837f0e7e064c7cf84b90daa0e1c52188fd12161bd21c3c37f2aee18cc0c98f9f09720ce47d383370e7e0a5430382010a1202341f483f51f2e379c03686331f3e1b5402b81b71cba03a40dd8a931f46127c4838f9b01823d520c9c33706fe1cfc19c82950a1218cc0dd8781036e420c744908b0daa064a1bfc2950a120234990837f0376455a1bfc2952aee0ce404686331f5614240db95370eba31fa19cc337052a142404695590eba4c8438083390c661e042b29083210e36dc83c4339aab2421c176902105aa17d4846860709961b5cac98a24866f02348444295852a17e49ea432b8bae3e9a14ac2fb0c6652cc1f08057113e142404681bb052a0ff4121412fa0c204bc19594b321190cae842808d2aee1ada102c8b52a41064e0c995c4825f418409781d385da143a097c1b720c20cdc81086f100ae0234c068f7f0c66081436b8fc91ede3a2484490830c0e179c01e8387025e085c0e9883330825e3c737885f11da16e421c908b31a6196c139832b1fd2271c0058a7a866f418417b8f6f066e00f47444337a0420bdc04690850d6e1b5c16a85e7042e20dc482808d2f1e39bc7e48e892112422c30382731ffa41e4228908729fa3fa41b0926e83a7090c2029084811b4b2404682d505ee0bec1768787210a513484681d31c0e0cdc8d58f6f1f92179c10b8839121620cc3f285e720420e6c837944f286e144490643379f92381c810839b20de3dbc8d594b70bce20cca1b87e52c190a567e490852106421c81084b520dd023619b81b7067208f401381bb0c664b240468e930df2131c14a95cf2c2d0a5679c886d1efe43da046c339004e4b242f7808d148a6102046c23d004e06ec31992c9098e02347bf886d2b9e3002046c4c7052a0234538846a811b1ddc046932d1df10ce611e802725924c942878f7f0df232ea19bd2c921090cb6c0091db2cb90ca604882c28607631c49d41dd83ce058cba88302811b17bc1d492570bde522404684c707c2573c8428591259a3bfc0ee816902fa383c269818a83bb421499683c303ba041c5aa8eff1ede381c846817d1cbd065e83b8c690c7e31749b0936b20ed04361f89084814300cc2f38217106a23ec41987e5014a10e42fa85091dfe4b24c2083e107f241bc844946d10361c5439e8033042e20ec41a88fb0ffe20cc3f281ff0ce641bc03195c11c5651b4a7c94f5021a042ca078165014224520b5c5f528a6381a018c54708350066293816b032e471c00c8030832f05ac2939557019604fc7198dcf088638a42fa8873038d05ae9448f6f003205acaab80d50196523c09f83290046065a194c5f5111e00544399417297106763578f3282d7067400c80372aae035498883e101220ca4358816b041e555ca2090872cbe1cdc22e416b841e510488f911502d65412194c0370bba083ca208881106a23eca7a906e80330ca42fa888f0032005c3e986850d8a4d546ba876f162d0ca698880910bea223c00c801729be25ec8ec927b066e0cb20cec621041e149caab813f01aa032c2fa856f0486096c0ce888f2622004c00b80910652537c4bd91d924f60ce419bd34f0a721e4463743298bea1b2c14e86c51ad24d543b796fc8633177450e85b10df5067684685dd006e083c77f84d914ee0ba41ba819d106620ec41a9071082e1f943ff88fb07da231cae0422587da46d20ceceff06320dd4221907a832f42840cb84431d9a39341ba8eda832f44f47948375226905aeb519114820f421477f84bb1e4d03a63ae93211efe1b02070c7d101d1009e06d808d0546421401580270fae495c129801b0bda0a6431e810701c21c1c1e283b881c3036c00d808d022e08f4842925721163dbc070905104e25952083d08524ae3002070c5c9011a009c1b38106804f02343eb80db24ae009c129801b0bda08f45598ac1083a0a64336816a811b009c00d825301b6023414d982f01c208f42a78ab3158209740b5d0850dfe254a070c11701b60234c17824100364214070879302d6459496394831f8905ae00d80db210a60bc3c98c010482381c3cc815d047a0ca4b2a9331032e19fc37f40e181b60234c17801b210a300408b829b0482009c11c816b0f320574274823d2caa1bfc74d825901c20674352416b81b60234c17801b210a300408b80270bda05ac26383a3094e1c3c50a801b0bda036c046982f210a300401381170f5605ac1d184a70e1e0b5412982390482381c1f086211dfe05f425e84cd047a0cda0b5c0e308dd04ee95b9188811b04ec046816b0b9208941f08439047a17b400d89390e1d05ae112808d02d6036c09d979b022e00ac12080270036094c3108a130dc242147038c01032e129cb0a837e844b04ec06d979b00365daa046c01b098e05ac06d813b2f36045c0158027044a0e8c8428c012d5225ac046937a844b05ac129801b2f6e08920b5c0db02765e6c01585ed00361dfc2c1878b083a05ac1d190850036131c2f6877f0f1610743cc823d004e036c1dc8c010b9229d4943866882d704ec21c823d022e17b43bf801b0f1610741f0879902d504ee00d80db02761e2c84283dd23c61e4a1eec02b048217b409d877f00361e2c20e80db1c0e))) (q (ReplayFast.packedGroup 6 0x226c0bc829f0c96170c30c917d24d663f498d8351180e12e6884818a896b16dc2fa8178895f1b24957976b302a37dc84244a7a6020f64a62889a89030a74a5544798a8a11765a5908488870a3c8cc4433b0021674121441d9cde0b0e08b830501fe0b0c20e82e501d1107620e80ff017a0b0ca3e8117060a0b642fa868908661b045698dbb137910ce20e802328c603fc05e947d022e0c1416c8737054636ec619442b8d1a4c4220ec0ff022e0c1416c84070d1a1072203d47d080e008c0e34407b1464d3c24186c1069e57944c48a83210a0e0c71d816b010618fc5ac42c381fe51f4161802304823f12161c0ff090603fca3e97130356291cc7e81c681ff045c18282d90ce60244215843307f6100c203864f01fe0b0c1a78e0117722c945d8882106d22eaa219c42b012200ac08b85f50866101400c83f90d1203fc56982c30886442c9f1824288870244219811700324d3c01585f50d122b4c29f4433822e0c14074442b822e0c1434686c9003203a220ec117060a0b9436480e88837104c361824285b3106c6f582d90f2e3bea20dc11720520e440508e6e85b33bfc17182d91eb910362f3864c82c3422483783e92109057e0af81610fd90c4ea24831287db0fcc830439f829e2bd437487c10ab250f20e4c1c92e8d0e6671c84db28b50c3eb2384af279649ea064c43900f60fd406480d5073e0f0c23c40c9887261e41e180c922810c3679a914706ea45520f9c3912d220c3a0bfd1150986447a0a4d0612f0e0c3a033d22f02d2103469b81e7054e35b483080671ac6476c653954512a2175c0a483ed2da905260b48d6b1f82583a033cd3702d2079c1538d6d25e621ec4888875247221f44578879103e1f3434c939f0d7e0a6c653932925a218140338d6b2c1e27b4291839880cf07cc033860502d234dc08481491ade5c3c1869632829305a469b81e702121cdcb4388ff1ace062c0b2817f0292214a206c40d004e48bc928823d07d51036830922f1bda4b5c1f6c23b07d704247b78e89211641e413980d087bb3dac1f8880a8773335cb558cc487573ab47f543a992a6065a1cec03907390e6eb23964d0a8509fe110827e870f148c0084383976e583c5d5437f8c761d721a3c52303150ce63938524866f1f343508c6085cb614400c42959c8e009c73642499e0e1ca4013943083fb3f6475482731f1507de1ad834682bb42144658df90c3d02068308009026209240fe80570102026414a82b5269e07dcacc924b0f4a05749628c33060204d48e081b114a90a5602b829b2aba4a2444785b9016502068308009026207f402b82952aba4a240404295a69e4184004813103fa0924c51959924964e743d2856f056a4b1414a84050372090c155828704f24c5215ad55d25110a569908c8b243a3182124c1fd0bde015c3d2934f31720ec432192c9047a4b1474d96551d823e8489485bd229d07f60ae85f52ab2024408b8397259a1a3434481fd0c720b0a0fed559119e024492582c2834b175c423867a82634184bd28f6f20c20024a5980572f4a4b1409797a72f1e117c74d813108721144c2085d5145620dc48286810327196483c413180ae5e9c845412f9cde52cc3d240a585ca5c32040c6ff2be63a6a004d061001202840409085036e61042db80572f1e06ec0d281af2f5245dc1b5850f25da62c4098828d2e0a08ccc3a824881434184004812f03fa604c04885f50472064c1fc820900ae028431992ed13d61a5c0d793e5051a3b2a050d4253026524c11c8193080a381caac83f907c2082416a82ed014a3dbcc099493028a006474480a120f1029688f8fa922b64114764913100c6181401b96dd014a20cc84887e5229251ac27191f283fb41840048239025e064c84681fd05ee3dbc11c819303fa06dc17682f705aa0fe420283e10102051414a82b51d260a1cc6183370b724b340dd846a866f0d7c49442b5912a08841098833107620d43f2885f0ffe23ec19b8e451d1200f48458e07204241bca7c964b0dae07947478ffd056a231a19bc69f22b238d488d904123560e0c36b88ed1ffa196c8968a4d20210a568378605211107f611c83f903fa092631992ed29a604c49f28609281a141c3db87bb051a5bf20fec19303760eaa0c9c01b05f617e4104876507f2101402b934f107d04be0049061210a020604087370a12015c0c980810a1208e49904081810207f41f094b30a1204ba0fec08107c207f4a5985092ad22d2a0fec5ef0c261942097c2390eb902060408237025e07f42849569180107f614a98410a1208240fe94b507f6187496680572f364e4c7b994ab04920a349f24249836e06ec23585092f36056ca5d82f70856092214ac5fd0bde16e40fe850900ae55a4124c509036e09240ad835f2caa24a47494249826a055c07441fd8a12015c0c9c5f905f61e6438786332b9e28cc600412f8a1204bca598027082649ac17d8633258e06ec3af92ed1a4a27ac0db846b27ca120421b412f8a121be43ae40818a12015ca12808104721e5caa380e8810308e417d908d211250947b782d52ab208dc70390872dba132c0fe4009a0c204bc7e49577052a023419b83390326090c846850926420bb416a8fbd00ae3dbc00486d10daa1b5c821903d026e49ec04083e107d20ebc81a85b70b7e57b427d89e50c49020616a86071c8a5d9413382730102) (q (ReplayFast.packedGroup 6 0x16e415384870536061c0d241cd854e121c14d85b9047a17ac0d2c50b04ba4ada0c3c5d50212083c2fe9061046a08ec11e8ded09823d448444161812251f2088c04f072503268428e932c2d030619d81cc816303045ad40458a1a109c2898a16807b38f426184db1e59000e1299089053a000c7448481008a1ac401f8187034a3a4c257803d0cf6000c7448481089a12bc1d6803f0c42061c19581a51d26559c41a88fb20c2058435885af0cb618b46fa900f07c2287c0644045895e000c744803f030e0cac0d28e932ace20dc48284810d6216aa001c4b50006418425780b12a4a20ec44582a7007e18840c3832b071a04443588481106e241499e81a5054a111c02284392a1e12f48309007201e37d4470902f073a131480542a5aa4a20dc4828dc10f462382088c7d30c4202c403d800320c21ac42579525106a23ec152803f030e0cac15386cf24261a4c0888c1b18aa2d0c2cb957307c263c4b4841118c4200fc36786930006418435880b1095e549441a88fb0792120441b8905267a01ec062818706560a9c23b88b1102a044459c978d232a1e8cab9843907c2542a1c6c0b1000641840d284af0902188415386b12a4a20dc482838d074a37043d183e111c2290477743a5a0c200fc1538439088e44e4c118f30871b02c400190610d6212042578045034a06e425e8eee816300fc0c381a5256d000e25a81a5095e120401f8187054e0e442b6949700061bfc133894d0012401c7778481088219642fc9497007e18840c3832b054e00ac358863530ba268433c80b10e46240436887212015000e1d284b50bf2525c153856d00a612bc240802b007e1ac425c938100060b543708723071a327225cc0532d31000e2d58909107a3ad4af380031c5238cc6018e2e874b0e4425a9497054e15b401f8621074a13dc25c84fb00125154c0a8187007e595480144fb8c4200fc76244f7896a188401f8ec50bf20e442578621007e0e9400484b904062982274d2c5036e510225ac4b50c4200fc34344bd8cb619ea25ac1bd09690696310803f074a06944979586834b12bc24086210d623a2413981a5318612f2263c39f216912f625783ad0d6200fc0c3832b09023a241399567106e2414930906102c238a42638a1f097a444a263c6a9225112f613986b101aa10e42d544b58c4200fc9ce44af830e3dba253c3f502fa45c20d2ce8929fe20d447d803d034a4222240c03f21150eb6129839102c200fc744889b090200fc1f09691075a6002240ca072115058612984a702c10cae2ee832a82c3061c24083e1095e04c401d9061007e1ac425a90891ede422c77f81611d6a515441c9441121619eca2a908d0b66196449f9079210e12ee228988e89731f647a944b5854e596c83044af89020f840c3803f054e3a241c8969100da63c4367982d0fbe1084bc388cb2abe6094a8084ed075512060c3803f0d623a2424084a7095e0e44752987d310a549441a88fb2ae608dc28d44af894e120421c81870d623a24830804d21123dbc01e8eb5106a46b4c4788fb264216a2253c187007e3bca240c03f030e0a7474484a7084200fc35884811f4a45647a58659318644b2240c4af0bba00f475a8837106a241447d95730c5a16bc33e8480895f3e9c2eb84b5120623ecab984ae896b3e9c8fc98c31f35129e0c3803f0d623a2474984b5007a3e942538f54896b12d47aa90132022177475a94cb1e9512d62538fa5263e4562253c4a71f4e4d0430384af846e3d3a253c5dd2ace20dc41a890511f647d4ab98481846e3f6a215cdc11ea91086ad5908a85e31e3c24c416f932a0bc40b743cb843a0bc496d43ad8d4661720bcc22725f100fe3468179007e1a8cc7f93030fa61b942f2403fa6e200fc2f983cb054e00ac3e986850b3e1df43628b1707560f2c364803f0d1a17cc0bc9834807f0f2c36481790d161a34c1a803f075a0a9c346950a875b0f2c364875d26420eb40bc82a70842102c6368b6f0d1a2c2c6b7442188421a3409f442182f20f2c36485f5087256d21e5c03f047600fc46483ad0796108436286cb0f2a22cc0dd92c506a110861e58795007e232483083ad28824d6401f88c923350f2e01f8253119241841d681790d620f2ca6c8f6f211241bc8439079008a10ec54f43cb807e0eb4464906104a61ac411b834b1eb50eb601f8179075a094c4649690875b1b240bc8a5b0bea0f841d7803f807e05e412983e1085656f21cfd0d31c420fa471a403f8d1a094c01f81790d8a1b2c1cf841308550e7e00c97fb0a0a46f43be9282807f1b24346803e82a70b54a208f7f258a04d40a9403f82f2103c01f9371073e06e4679811708f10e7e0bc840f007e0a9c44d958512ea55d4365829d0d8a0eb476b82332dfa414430d877d08424d3c589839e875b1b146b4889a807f55d4830803f21123a240bc86b11ede381c8378a1f13f6033454f4351a0c24e549ac42618dd6062a0bcc1790d1a035413086a306a2226c6b4848086a30984351868b02f20a9c015806d0802094c6be85cf13563ac42a0426182f21a3406a87d3054e0d4444d806d0802542cc128d2304c22bca1a8c1790d162bbc4d5895682f30a9c01586c9269e05e42e78f12853f0d4460084b882f305e4153802b07961b144c141798d1a12bc89d86c902f23d7c1d6824282f312bc89d84b5094e1b2c36286c92aea) (ReplayFast.packedGroup 6 0x5b3c62c8c5d0a2e13aa047c0671c0e042405e8a4d211641e456583bd20c23a24029884128e202d40ea403b85463f2411a80671c0e0a9c243810905363dbcb2585dd22fe52fc02e803b2ef621d491c91fd1846305c4f6802d184214d460f403b98c23054628869b0506216442e88c511ce22bc8d0961d27363164a398c5c80730a9c24386270c52421401d8621066e019c084822100c200e404787f910021f9404a888d18a20244845809920c2103cb3395f907023c64744843922ca12b40dc95008133019c310824307f241bca3684e325124ce44aa4095a34e126404a8f48807300ec0848087302200e4744906101c6032a04ac6b32ef621e4493886710ea079c10086230c52189c8d388bb02c61c5cb1087fb121a0a0447986d70cae043c30588ed20c241bc1fc89ce811f4d3c9b240678132090403d80a10076023c033875d02d65a44c79924a80cf023c04c80952f4e023c03d803b023a019c050809904825a44c7980df08ce533439640df8046023e03d803b023a019c05080990482023c06f812108de5a44c7994cd0c6d048604c9469011d037ea348468811f0264050808f02a9019e0338099048201ec01d8ccb2d21019e12080a1013263cc925811d00ce0a9c12080a1013263cc41181210546023c11d807301be1b1c09694cd02a218dc49d415182d2314c40e8c70825b047411d82a70482028404c98f31046048414a922f07d5019e153824101420264c798823023a04b411d8066825b026412080a1024263ccb47893a82430354a4385f90eb9019e1a780a1013263cc151811b00ce4efc050824102421424c75412185464e24047c0df0482028412a81f90cba1f6c04c808f2d2263cca3d86370eb1037e03d803a81434d3c67c408f81324ce4665403b81be0e44703804d013204c4090811d011e126c7038237023a090411d834f00761cdc74480f71ede42240968fc88077381c04c80df05460a6c11b8391026208ec08e803b1d120904039810901ee3dbc8448eff171e02846288c6d1d6a19cc34e883b18ce2024b2383bd1d7630fc83c908712c60f0c2288d5502a1037e06f8e0681ef03dc74440df823a3a2411d80df01ef03dc21040df81320a8c14d823b01be0d3c08e8073014219cc0a440df81320474039823b05360a8c3638b8f182e31440a486731e9102865c78c1729f63142039c0a101be01cc11e823b046a04248458e0721123bfc7e48253006a175c2539085155a55fc83740a180e608ec050980f04a5028603980a129d2037c17b856281bf0a74039c2a7090e01cc08e80f70142037c36c82a7090e01cc08e86c7069e026412082a305363a4ca0f820b318615bc0dd846928d20ebca208b4b0b6e16e494696890e05055612097e50eb9037e0398099054e121c08e8ccb01be03de05e8dba81bf0a9c2438073023a1b1c1a7809905460a6c74998c300cd01ce153848701be02f46dd80730a12028415380df0122055407b807301be058483081a5054e01cc28480df014202440aa818681bf01cc28482a7090e0a6c05080df0d8e1bfc0598119016a51c4a9f81730dba193c209841b00a6090ca55807703ab095c1924173854e121c06f86ff05361b1c08c953f071e4afc05980a100e614240aa82a303aa090c110980102e60e7c6558d3b1b0235cc0f387cf050a4f620eac0df0142009cb2041a587e2381a0c3c3871b01037e06f80730a120a9c24381731c0206dc7794173814214240aa82a701ef2f8c23d8c0c81bf028403985090536193c209824324d6637c59094aa80e70a9c2438073256e037c121908500e60a9c24380f71b760d3c04882a7054602840b0811f023209ec3cd865d27fe2b44b4886df2cf103de06f8073054e121c15186c702c203dc82882a7012234ec243835324be34a206fc07301be0a9c95b848681bf421405087550e9a18ec1538645004e0a6cc7780232476527cace8e4e80e70a9c243829b0142042405e817302324afc05a838f2a7e01cc013838904863e84718914f229a27ec1389117218a037c9594073a10a0a6c0b9811928e24afc08f820b0142156c121818700e64fda0c3c29b01421f446f94173854e121c05e8ef281430e4c15384870536042484583a51c0e0e741f080a120c2094c28f8421256e06947b792b91d12630c2e082711022047c08c933120a25da40ea8adb1f923fec0b9935e81430e741f082a7090e0e4c1d28e0721160a6c0848391030e108428592b7034a3dbc74482590b8209c408f811900a6414419d80a103aa298455c8fc31f91061e1ce83e1054e121c0c38393074a381c8458109046a08f47e490890bae2a7401a8eff27aa53a415a439d854e121c1c983a5073a5e941a0d08b0536108428592b7034a3dbc744825924a61704138811f0232014c1218ab9068241421d2c11d04763bca1ced06107260a9c243829b1c0e00e412984210a164adc74492b93186494c4089331211237b41219801153e41ba129c235047a094c7e44393854e121c04880bd053a3fa47b78dbb04c6058408e905120c2385c13d879b1bda41e48438797087606dca9d438d848603dc13d8ad0853b08f411a823b01223f24bd28253a112381c08490611bda00e47fa41cdaf06422a0c3c2a7090e07340c38253017a17cc2fa9061053a04748468f6f1fd237b455482631dfe0a960db9050853b0a9c6dd848684a7))))) (q (q (q (ReplayFast.packedGroup 6 0x1fe442f842911da634c3b3893488b3489c92085c10b724ed423d845889fb3bfc7ba82e320ad010e2b384fd0085150682191471f4e404c93690ca81632e9460486bd178d02a661b95a9182500ae01580b0807300e4054408f8072023a29ac0391981101e01c8406879700ac1e54179805605e2293c0391ed1149601c8af68a3f00ac4b8445980561162034c03900d1063601c818c852700e4149431b80720c6a070c02b01c1146e0158580890700e424142c580560b1207cc03901f1040e01c81028a2f00ac341451380564aa2286c02b10dd142e015870a863f00ac18f4507805615fa211c02b0845141601c96848a0300e42b644f1807213c227fc02b0f8513ee01c877889ef00e43c644f380722902024c039009113a601c8648898300e4656423f807208fa25ec0392c6d12e6015954e896b00ac86b44af80721a9a254c03929cd129e01c8c6e849f00ac127449b8056415224cc02b142512060158b1888fb00ac9bb447b80561d9223bc039199111a60158fee87a700e41e9445180724f32190c0390641113601c94e087ef00e41fb4441807242b221fc0392c0910ee01c961e885700ac56a442780562b4a20dc02b2cd9103601c960a87d700e438942078072081a1e4c039101d0d560158354877b00ac89943af80562a121d6c03916190e9601592a2828700e40a1439f805615aa1cec02b150102e601c80b8872700e47c8438f805651121c5c02b22150e2601c8974870f00ac53a438180562e9a1b8c02b21e90d060158fe2864b00ac552430b807257ca17bc02b13850bae01589c085bf00e4c35419f8056067a15ac02b30650aae01c950e854f00ac4d342a380725f3a14ec039227d0a6e015896e852b00ac4b64285805625aa073c03901cd0a0e01c82aa84f700e4597426f80722cd2131c03912f9096e01c897884b300e45a7425780722d4212ac0391699094e01c8b56849b00e45ac420d80722c92017c02b005d082e01c8b44841300e459d420180722ca20fcc02b0ba5075601c8b48838b00e45c041c380722db20d2c039167d061e01c8b7a82e700e45b1416b80722df20b0c03916fd055601c8b6882a300e45b9413380722d7a096c03916dd048601c8b52823f00e4599411d80722c9a08cc039166d043e01c8b5c821300e45c140fb80722caa07bc03916c9038e01c8b6681bf00e45b540d580722d82069c0391681034601c8b30805700e401540cf85d21032022c04501a502f617e815a81631df455189f081530aac0e19470814342ac16f90268133163479040959ec65872048d34f314600446c08be30a465fac69d408fa7be0d8c02487a4810b53542154077804e090a039c27104de3aba033d7e50a89017627992f080b71fa49764059804e00ee1c88080807301740398391001200ec0338039047a422470382351f923a2402e807305f24234c0782eb20421b5c02c85fd00b6422c77f812900ee41e41d88fc480ef08042c2407380b6422c0338e07007600e411a8fc900c208f4744810920c237b4b33405d8072019c45c95ef00ce381c01d82351f92018411e9089021253a402a805d301e515c8309395314d0176033803911725d6c0e2405b8076019c01c88b92eb6016ca5194250389016e01d813301225e940338e07007608d47e48061047a422408490612336629a01cc03b0072016c84585d72351016e01c803b02c241842ed91a8807300ec8d4803b00ce381c0848621046a3f24030805d20c237b4b1488ff29d61cdc02d8737007601cc11a8fc9054600e202ec0e3007617f4028888e8073142401c867721160244413854480b7019c842841509a263a46c1403b80ce381c7b7805b00760f8414d805d2112090c12d8ded15e20fd4b2e861d00ee600484280fb010a047c029964f244502167b7805b0076019c02e8af11bda381c84483f5210a035421c824307c2600407d829b02123a2407b976701a23fa4058907880bb3dbc02d803b00ce381c0848027211a01741c883f12c7642140428e8901ee09dc1b8952301a213549ca9079210e13b4a57408580ce381c7b7805b007601741f89085072258ec1f08027211a00dc15384e9042e20e4485808f0872021402f9331095a53dc841408f80b6019c7038037042e20ec4458391211a27bc106919b011706e48434085854e10e48b2805f887e0e2a02ecf6f00b600ec1f090612f6e017484580671ede016c01d83e10262042470382391f9201840139441010a380477f9061211a3a2407b84a9100e41e48438451291d01767b7805b00760f84013908d02623bfc53b883b1012019c0848e0704723f240309441010a38048308037054e02f40b0965900323a2421c80ce80b7178c2f3908b022e423201dc05b1f9208e402e805b0076422202ecf6f00ba41441388263211602f47f4405d81ee06dc02e94410246139a02ec0671c0e3dbc07b805b1f9208e484481b7023e046410480370212085cae0883b20de1ffc0458e0100ba41840b083f9068202a4b34861680bb3bfc1c88aa914964234185950080b73dbc0338e0702120884abd8de1048603dc01384e880773f2401d82a30e6e019c70382a7090e04247b7964b006e3ad42ee917f20de4a54419883b297e002c02d805d00be16bc300860323a22024445829b29561ca40478fe9049a0a0c42c885d24722314457887508fa5dec62a8c51078a) (q (ReplayFast.packedGroup 6 0x3e452280270efa637c18f40f9825e4d3c09a8097242200fc3398329069e03e41419085020e30045ec80d71ab65f0c6d240f9812e00fc194921106f259449a782990a0a615c7894097a69e017c04b80f902031a3c34481f9045e460c0eb8139323d03e69a7805f0b861bb41de91d51e2503860118a27145d025e070934f00be03e401f828308ee17cc37180770312025c0ca84e881f300fc9a784772c8e291478940e181c204040fd80f8825f17cc9ee410181c21f5408040f9827e03e2080c0230b4503e6070964701f23c1c14840f98492060c30981ab064e075c01f858929bd038602f802b02020384231845b01f21994ac297e10576090cb2382c70b6a4b1445582eb1505038607081018056040402f40f98056017c07c810180ee1b8c51340f9805603e402f846324d20404121822d025e4e3c5178d0c825f21b41d5410181f249a4015805f08c600fc2ce8e170ef62c7c45540f98056017c22d846308c2031401f828308ee544c7ab824300ee01c42da862101e600a404881c31ae20cbc6bb40e180be03841bf83bc81c300ac02f803f01c203e4802833b02025ab4c5f95ff1d9d0406332803f04ba0074012927081f30384c51802b007e0a0c23b96ad0bd6385c53c8023231d038601f80e131460a0ca8983aa81c3628c02f803f050611e42f582391c2e5b3414b844f299102ee9e197ff0f223b3a036c23b01d100ae015803f00da0a0c1b380f90f22017c03387850902008c3cb80e104765104a77406d8056019c14e806d046e00fc3c8805f0f0a1204011879701c208ec7ab80bb2eb2497c1b583ab2afa03a205dc0670056017c3cb802301c20d541d5406d86c655c2015c0670476017c01f98a30506090411b80bb1eae4fb4036802b089a316a05dc03f00be1a3c03398a30d120a0c011823b08720a74080957101761304279812f08a205e4c40806d03420dbc49c40bb82020e4c02f8ecf048208ec02f8461303a045c05d4101872600fcc5182410506017c0118067047610e408081c70aa24aaa080c4f3025e201408b8100825b00fc0ec810524fa0a0a080d06118b607cc036844c8177017c21c96912a7502e693397c680cf0904033405f81fe0064120805f00cf045c033405f822e006404b823b00be0b54a2095471efd017e00c80ff00be609c120802301720d3c464850931460dac1a58ee080bf008c00c80970126090405c8785073e017a05cc03f18c602e202fc03f12f6017c94380ff003223240db826080bf00fc07f80190802040c1f088c9047651041a8803f12f6006407f83e1119208ec71384b12c320094155858d04d21ea200cc0ff007e017c4bd94df017600642f58403243e10ac28b831b0939006608b803f07d603fc02f81010a72006401f94df12f60a6409685f72826081c9228cec825b0a6401f843f048608a407f812d00be057408080bb003214e4b26826484c30d2c13042658f761edc011834b090a062c5558af8820303fc00c805f025a05743dd87b7007e25ecc518283020210fcb5693ef0ea1040601f94130bee25ec07f82070202041402e8cec82bb00fc4118f87148e02e2096c575007e197c9f4803f314612f412140bb822e017c01f98a3050602ec07f815d01960f848308eff1ede2aa484640bb87120aac01f80ba80bf00fc09682ab0712628c141805f017717dc11a9477132a5b2c3ba405f81fe04b40ae803f3146120c02f811705ca02eca20803f048611dc25e822105065ab421f8c33071a32fa0aec11705560c8405d958882a300fc4bd94130bee008cc518ac3040d04fe01f8476825b3a2407f82e520c204b42248023210d04b601f80ff00be03fc17285091bda628c75e40ff807e537c09f80ff022e09942dc85eb0a3e3a24990815102ba04b20a8c2650bd6045c990813f007e537c2dc851f01fe19cc27b840b07660a7c1508d9b02a236743e591df1b12628c8ed8282853f099476e80970bd603fc205806d007e537c2dc851f09ee045c05c897b027e12a41a0829f1faa19fca0a953521ca07841bc834b11510a7e01f84f7022e04fc07f83c5053d099608b826508db29142414265827e3a2401f86910cc612a407f811708da0f8427b82a104ca04fc07f803f0d22198c08b84a91d1211b427b82a11eca4c846dd8c7488db00fc34886632d96537c4bd8ca5264204b4b48846d1c165e4c8ed8489046e591c14181d924fa0d741b382cd01d112a607f8117047608f43ae84151c163a24990812d9ade31b4066812c827f00fc155838912f6537cc518283027e17dc11a94772722265209fc117027e02eec518389007e0dac65b830102b204440dc84af072e02ec254413f807e628c14183890556045c09f81b7022206e4027839718b608e4528413f822e510409f875d29dd04fec51803f0ce618841208e01075a2ee48b38baa81ff524c01181170722020409f803f0bea4c444479289038e03fc00b944112f65964b3b8a4524520a0c6008cbb2a26436a292c29503c107260e4906082ff05fc1f38f0a89b75874471892710ce14bc3e381630ff650d4426960284fb447c26d8f2284ab3f7426d8eea830b08ec7b78eff047651040ce85dd030a420c1ba9086830b45247ac915683030934a01825481af149413d408790ce1fec40f816303ce1f24496871703020614b1080d70e8a09f40948061006a181c2ec86d7010e) (ReplayFast.packedGroup 6 0x2343e8879106520244015808d0fa201b402f8689008a1a3c1c5803f31460a0c037801d272e167401181f92a5a4f9c04b8242804702343e8804500be1a24347838b003a4e5c2ce8091308200ac3dc803f31460a0c011806d04562c741ea824304360c841ce84672a9a62040128a50812f017c3dc803f31460a0c14680450d121a3c1c587d10456025c245806d0f220a1c0378301026a02ec21294ba8177056403640978a8a5afa00ec08d0f2201b402f8689008a1a3c1c5803f31460a0c037801d046a08acb5d8300803b017c3478091308200ac04687d100da0b5421c801d047a167440b401d826e017c347984100561e443dc80450d1201b4c518997007e0a0c011824304360c849918a51012e128c05d801d07a2620205dc05f007e628c141806d04361e4401181991bd1025e0fc928713c226d41ea819f26c50246046806d00be1a24022868f071600fcc51828300de1e4418487d1047a11e2046c03f00be628c14186890d1e0114011806d071601bc3d0836b00d901be3c4877d30c61432036c05f008a628c01f8283002601b400f868f079e0a6c356831f09fe0d54253406d807e040c009406783c6594a022c06f00be1a3c033806d0f2e1a24022406f8a7a019e03687850f22019c02f803f003e0d9c1b08283020a1ab4037848b067a545a037c03f05061ab408284890546114c45b406d80ce00fc036805f025a1a3c3448023022e109c9eb8397307d019e02f80230d121a3c009806700de00fc036c06d075501be38483c1084d01b608b832880cf0dac00940458a7e193c2134019a6d2152a009c01300da01143cb87910f0a1e6c033806f07c20064a20808d0a1e4c2c01581af2c76272c1eb970714510066022879100324c2c0098045003210e403783e10f2e01b4015809701220ac42194097807e01bc1f080130a1e101a037c067008a1e143c8801300321a2404b833b200a01bc1c04097812e006421c806d003e14249a798a312b240042308dba812f004c022879700da510404080670f361e440468439035e03040db8f6f1b763702046c03f00be5b2c38d85a502a607647fb828280cf1a3c00c4045803210e403681170026008c34788cf00ce1dac14d877101b20114168406780da045c9628013003e00fc90c87a10faa0ca4033808d08660244c20840681234184b488f6d047227bc035817e80db17dc009801f007e4ecc00a8017047a08d404886631c825ec422b91e5279e591c8c181db03ae077c9e8856926121aec16394f307360a0c03682068123528ca3b8151301e51dc011846680db08f42fb803f0cca0a2c1a284b5067612e43c4832880274d3c08b8013005601b411e980f294637b4046908d20420b8477f406d8122004c7bf841d20c201b4191808d007e00ac00f8509048640dc29694d3007a628c11f406d8026017c20e802b20c23dfc04684392e8e3db44f784d5004601b2048c013300208d47bf841d011a08e4b48408d803e142401f86730122095c671940b19c101b67199119087210747d1906107ce3d3202ec6f32119004e9a7801300da017c02e82392cf22ac418f406d80be10e4009805d07c200fc19482351efe3dbc7a6906100120b0a02ec04b007e1df42f9801f08f61e2422182da8027045c009404b8be6007c01f847b1f0d004e1f0806d0026012c06b843900334d3c02f4013803e004c11e83ff00da017421c934f003101767bf8816802701b400f840f048617dca3b93b30026005402e803f24960ca43cd87850f22291c1d296cb2e661c449de406d803e100c2028828803f007c08b806d012e4d3c02f843901760f8411c80f901ae023416140f9807e02ec08b8a45065103a604b8117003e3dfa05dc06d0176167400f8097269e017c20e802b0872045c07980d79efe256205dd34f022e640c02f8e09063d025e11e806d822e01b405d8097007e0a0c08b925708b9025e04b80d681c30f7453940d7822e007c0744097a8ee025c08b875d2766528c00980d701c25e6c23c40e1820a17dc01f80ff1eca25ec92b820681af03e404b80d7210a045c3ae8479180e162c2d040d787b20f6cae1872f31fa0d540e34097812e02ee08b801f082a603c0744097822e01b6036801f807e007c2fb934f00be4ecc00b80970dc65cbc05d828303121a2428940bb803e4d3c9d98017012e5cbc371810100bd025e9a7801f047a1d74c07823b082a11e2022c017004a08bc4d2401f808a025c00f82cf0dce5cbc165803f0a5612f4523823918b5011604b801f059e16ec2e485c32e5e01147048324808b4d3c04b801f059e170cb9782cb007e01141b18328808b00ac0c18242803f011400f822b012e03e405d8025002e484414780d70b9216ec9b7832508fa1f541d540d7808a007c11580f90d1e1a240fc401f812e011407c801f007e035a05dc01f007e02ec06bc2830466533c2e180e0817708dc11c822b051e0a6414680d70176118420a40d7826a4d3c76e802510a204f490882c9069a093c1a78139274604bc01f8673210a041c0088bd91b4a035a09cd2b3082503e607f80232b9d0116022843901fe04f40128097242203e4c26988281f3011407c813881eb03d427d4139802e10e4bfe82ab1cfd011607c80172f4e04d409c80f90726007c04b92110486009c09f814f10da062c842804512c2301a09fc59d31ae517207cd34f00be))) (q (ReplayFast.packedGroup 6 0x42242eb802b292e049c84381cb042e215495b82d509ce0aec828404d9ede12fc7448eff289a42242eb90850e6e4c842fc9497210e215426690510406408427395ba800b513484485d71ede041c842804d014a42349219087013e033c0028127906a23eca2690890c5e62bc83740cfa9fe140474440059dfe17e47b78737000a139c17180ce800b1cdc26680410bf2513484488812b7620ec8108005019f080c828400591b2206426682e3000a3d64add852f21064084b578578813f0134a268107014a423420b8f6f2112421400494b32bae4b1c82883e120de10e422a889f04e21814744917b3112391497f88330e761d0432a865714f61f9447a800b013e55b41df40a5a112175c7b790850e7e033c84384cb0216002482882710149042e3788f6f1dfe5104a0840cf8de20f0c84180cf01023bfa083c10702163dbc25d840502623bfc843808d311e16cc21c84551c5a3a22085d4552119041ea2a908d02163bfca269455020e049c28c988f21123dbc83c906f03fe29dc1c286590c0a20cc476889d0dae408471382370a8e3d0406a818325ed049e2028127239e042c77f8f6f066a3a22093c10b28aa51340c2411b85d23bfa08ac02b2115042e202804d00d2114465788db2f510356222950881574d3c0018d4302d20d1c6a18d450f9603540f6859b11ca23ac8ce811b1a8e02ac0e781150216314a08dcc5302d203546a181ed012a042e06a816900fe01f46a18d450f96076408d81ed1522057c063810b02da193c3e8813d0036054c080836b017e166c68f80d71a2a238c47582af02c662b44338311062a580c093871e82db03540af80c702d201fc03e8d431a8a1f2c0f68a8d1522351c9ab961d0342238c3118627124e06646a093992aca272492c816d0cea266a0ccc1691a86035408d8d472c3a237c4538d4503da4d5c0d0862102be01ec0ec8ca307c2138c0cc95a725d2266c1d99675097e103cb3292891a2a089c7a741998236076465197c31a79057e06a816900fe01f40ec8ca31a8635143e5811b03da057c6a3935700ce149c0d081d101d634f4b0197c302db05a46a1811b1a8e587447188c507c22a345488ed51a822374095939882bf350c6a287cb01aa046c0f6864f02a6166c0af806682a714248719680823734dc0a9811a82bf23ac0e780aa823703546a18d371a8e07b40b48083012902ae0558d41038605b408d815e82db1cdc06a8d4303da3514b3188df114e1f2c69e86992ad6569c1db961b110a066208dc3e102d202ac6a081650e6e03546a181ed1a8a070cb3188e3118a2a34548811b076613ac3d887190e3a586c35c85d718a619d48c6411b83b24fb465140ab82d207646518d4301aa07b405580f11a7a1ab40af920f02da193c1e2853902362914208842d0671057e0a98d36815762b4b618d1481471a6c07781ed2cc602e49b49105312e019c46f88eb00fa01fc91c926524ee196c051815f0156200a0afd8ad0fe222ec0af884480c301840cf41d984f20a0a0e1c169068e350a0cfc65b014600cc04482a90ff21ff48e888ed0a6e0accac74199823641820cac64f02b9060e22f8e8881af334c12c8bab0006336c0cf934f19b2148c12384172d162eac9a78cd90a46060c666819f0006035c66a84710332065432785390a1506569a7819f08e2000c0cc858f0d82336466b8571033e09640018cdb17561f2c2ca88df114e569c1d988cd11c6249c29180d719aa0654378808f286a0ee4b498cbc832b067c23880030332335c5d58cdb19b21f2c12c859511ca467446f886b0a46079407c808f18520d3c662899b25864e820c1c19f0306096206bd34f01ae335c5d5851104b2000c66d819f19b2091c20b968a81af2eac28884e304b2000c66d819f032a1b040e18cd925c2035c66641c3832a1b040cf84710006151c36c8198832b12445d593990329067e0cf81c3149e070c00d81511489070e0a98ccc8357000c141419f99a2067c360934f17563364b0e88e3124e000c669849519aa5f0c14141a1b12a598c3d88746833f1b040018cdb04b233345d586290f8a14c40cf8917125a5fc46bf419f902a20949a681d127a5060e04181828333096466b8cdb199e334420c88a711be567c0cad34f19b1062e28a871527620744033418399b2060cab5825883071f1c0bfc1530d8105e600d87d11abd059e001848682bb006c3ae415387c2120a0a8c483027f04f41b598a3027d053e1b4813c827f14e428480d7827a006c3e88101003a0d3c05f813f0f3a568c3b780d71c7650741c184412ef6583c43c88c519fe330c68385551a0904fe2b78587247a5244ab78528827b006c3e885630a360d2209cc1670b3102f60158fb080ab015405e41378d620cda097c02b056d04b601584a4822f00acafa41078ce63eea081c02b313901162dc8044820300ac65840ff8056470207cc02b2ab903ce015968c81d300acc0240d780562522060c02b2455023e015808e81770b54074409780560da43eb922a812316441e9400187d20002046c2e9067d01be1b780f280db09ac10c405f8c76141a022c5c9084500feb9e906107e64892015d34f0039008e8308e3921e6130c827401d80da011402f803f0d121a3c1c598a30506265c037801d0f7a0a6c3c287710a36392c115823d162211e200ec06d00be1a24022868f071600fcc51828300de) (q (ReplayFast.packedGroup 6 0x104013805100c602041d1802b009201941b590511ede40847f4806d211501969a785f900a2012400d819b02b60192040c0510092006c018934f00564b1c0e38e9306d601962738c3280c700ac49d8e6d20c23a24749808480a306ac018823529d202f4c46980f0382558c0968297002a1232020c031269e00ac94880e90082603c11e812d1276492c79591f0808306ac13c8031004200ac1f080410722018c1d08e9301d200ac9a78081158609241d7805080c703a401592912b4600c49a78c9f1d2602043e88051a88230ca020c02b127641841698e931b8100c6ad6808f24dd0086018802103561ab40ba97c31eae08d402883f9008101469a7802b148a0322020c1ab1eae08d4010934f005604b47499787183900c60d597c3269e006cb16402183561ab401080410c8e00c428081ab020a00ac09785ff03ae08d402881f31eae5a5c9ef404183561ab40ba83c72f864d3c0158031058a1f44b1640318a0206acbe1804927be07cc45b801b0c11008e9ef926f109e03fc015850107c2008c986813a804703949ef926f01fe4d3c01580b70a02008c2b781bd0aba252c3cf87d70dfe4a02011c0ff269e00ac3d2834f06d237ac8b28ee0801f000c23280b7001e1724c2a8436801f006c387836b0036000c232870f016e000c013840f00364d3c02497b3093614fc5ef916d079a050a006c02313dd000e02980cb00625154b348a7d07c2000c0068f6f006e381a001d49321160be422a905120f2009c00185d72111000e22f843900a6087c11a82f9064241bc8108fc914d23fa40018279269e04f4b3a84e32c5900360068f6f0196115421c949300824142006c0cb08aa41e404680310246014c2738f6f03fe59a41f08a7d28aa009ca498385001a38dc71a8e210bc619646ea86052cbe20f441887370da20dac9be400d8062048c7b7808d2cd20f840298a7d004e032c21c845f292603142738063001e00340929089065622048738833107620d43f2889d0ffe23ec04481e500ca597c715946d29ea11d423984e30f8a53cc923942d1e5a107c2a48f3080cb3c8c094903480c741bc1c281ff018a018c84488812b82089441981e50fca1f8c032946d015a0594416408d8722032c22a8439292600248288f6f0083422c1388193077500c684680cb08aa117c029949300620c8411a980f0bfa0b5402098392afe56e484590210bbe1b5ca93891920f241bc7e486590c150106aa180ca80630e4404080cb08aa117c0299493008200c44a68fa322aa3cc405a8003051209c48638dd3068606cc94d9143260e0a14bbb40318082032c22a843908be014ca49803127163c947728f35016a000c143828903fe09c47758f0d068606cc94d9307050a0a54bbb87311e5a152424f82050c0e3bd40ce87871ccd00c606584550872524c26c8185112a0ba453b883310722274485825929ca0234897803122b1023626c82e914ee20ec46c808d0da251947d9857a84b30dd4841418589b2032c22a84391f3606147cf88f10a9222d20c2c0cb08be524c0c2834f0f490616a728fa50196474c22a8f7d035213640088f9b0cb20e142ef934f1086389c6f5869f1e36054449f891911da188c1b586c080833dbc06584550872117ca498895030a539412e825900823c948db8909107a51045154041808202342d983ba84bb225479a912f22aa456426c82e911a620cc41c889d121600c600885ad0dfa27dc3e287390b661b4c82193831c4e1a6401841858196117ca49830d0196117c39884550872096412e82610cb20eec0c28a5c84c33c941ba912684bb5134a3394412a0a52948934259a2563cc432c80410775095e7e6906b0fe641d2127c2790355031e06380eb07c506fe0f3837710f2207c4f1942a836b14740b294052832496414040c1829614443d340998b1e1e2c3cc80c1269e1e2c3cc8795003602640da81bf258e0bf4acd8e9b2f0e47c20dfc1b5013201241d3878b0f320704a6087050e1a566c10141b5813201241d387990efe4fd43c59241037206d4a60837d046a07ca04cc01b276a0e9c9a787990f2a006c2af9227086a49cc00a8025248640bcaa5824f0baa17ec7298e8906e641844f596550a8206fc72b844b0131093e3cc855f086a489c217878b00361c3cbfd89eb0d5a06fc0d54039ad924212001c0030071092600185348023000c008418d8006063211fc003052508ce00184f082eb000c0ba422f800611da116c003087d0866001840c840f000c1f542038006081a0fdc00309b907ce00182a283c7000c13741df80062f220edc0031aa107660018daa8397000c60841c3800630320b5c00302d50586001816082ab000c0aa419f80062ee20ccc0031ac1060e0018d0a8213000c084416d8006302a0afc0031b89054e0018bd6824f000c6cc40d38006121c6388c1901a6274c051816882170a6c33881f8820f134400240cf800a0fd484240a580e6396204fc389253613d49c7404da0d23ddc8538a071d21001683080019c0e08ec7038115020e4214a2690891ede175c00290790cb20134004813120a20f841fe827120de181404f80011c8a138c27292c5270e420a04fcf6f20a209c484485d70e6e4c842fc92c72a6210e48bd84f8809b41e477f8f6f210a12fc744804d013e134c266908d292e421a04fc09f0216423204fcf6f097e3a2477f8041289a) (ReplayFast.packedGroup 6 0x4f7a032c48f0066148437982d52406628c04980a3011a10ec2a380652add028e46097c711c6249ca1a91ed1779024e290815312ee55bc0b480618ae20182046c5210f8e0804068818f0ae21da42a988cd11be164a040d40d23aa01ee2a2801307f20ffc25540338a4200cc2b880658aee05a4030d8a32fd603ec0a98bd32cfe5a2c9a588df082e57645e740338a421f1c37982d50e6e164c47188bf09c2137c2478032808b628c5de40338722164400e8033276a465c022816900c227ac21a9139037248b2030cf2f280e11643b940458b1e421a019cf3722ae03fc2c7988702d100669a78033003230c2019c0190066304c040807900c2011400c8209259623ac43f88ac80c301e42b88019186a026404b8483186500ce00c807900c215c40198097186900ce03c80610aee011400c80d700f600cc2918b86806703bc0f7869b10b602e4c4a910500ce237c01985d7247214ec9324061849e09e403c80450032053c36085212cc2237c91c820900ca07b49328061048a497c04c8c270fea30d203dc0190411018600c89bb137e082403c804524c6237c435923900ca08cc60980a907c2188c313869b24ca4414318927701460182032c045003230ac3148232808b059c00cc079011a628c06b801913da02d200cc19f011a01e409e86c1003208344f680d70126023409e86c100f20064106961d11ca24444f680d70a5e02b433b81210d3635fc0324019811a04f403c80cb127a4da400c8ba105325fac06b401980f2023409e80cb127a5f1c47188c526d2006436080ad0cee020c4f680d710e2032408280f323420ecc14c808d027a24f400c807b003a08fc4aa8045047a02ca079c29919310326046813d00f2032c49e9369015a5f1c472919d003a4e8429f80c881970064046813d0d8202b433b807901964da4079808313da035c0328870820b0a6464a40658532023409e801d00ca08fa079d36903da1b045d080f317625f0c31f8bac81e74da45d097c711ca4674249960f0101032e046813d19750066046813d1976023409e86c1015a01e400e8019041a27b4b0e818101ae237c91c80cb020a03cc122826b1e8e08ec70941058032023409e86c100f20834b0e88e3103e07a498782528197023409e86c100f20834b0e88df247227b406b8181015a032c709826b0a7e03ce14c81d504fe591a065c013046e0f9200cc08d027a1b040568079003a4da42b080c504ea0324b078e1301ae08ec009824100321732064c0c504ea298c11d980f047a08d470990b12192212c7e840b5827a1b02056c01d21150266007968a803301e43608a830c520062046d8a30119024e14c81d4811b0d3c03c80d727c221f4473808d1976216c03c408d82a2006c23640798306093403c8c9b0d3603bcc5180d70f9a07ac9ed92fd07c609b461b4079853201e2040c29901ad01e65db807907c2035c0c1824d035609e40408cc3115a21e4433808d0a120654360893d062e1474049967507dd024ebe18cf6811b09340c180d7010222b443c8867186e1f340638cc302c606ac13c807900da01f403f8a3d1876421404581510d81022e18b87fb25be181c8f04081835601e4036822f2a26020403d8509127a05f45228eff010b53a403b40818356544c84281512c5901e606b824d19c657340bf406d800a381a032c36901e6163c07c876b001e4df4232406387e241a2018ca0720c100b663c802d172900161ef80631dfe08ec0158065000a20ac57382e902464572002c3df006201ec00283e129a1019603d800507be0f8401891c5111a20f40318eff1422004c444831d29a2099c16a82dd1d12408482882bb1fd1018e11d8f6f0062045403d800507c20c743f78271054a3a22018c07b000a004c842823b00560f8408384cf099200c48558f7b214a01ec00281b9140e3a52018c07b000a004c84284b70992041c1c8823b00560f8401882d50126018c7bc90a3212a3d340dc952f245d018e17d82d5011601ec00285e107223a6c0319073140e48bc87e952f1d15018e03d800507223dc49268e5505ee0274681403180f6004c0838005210a12dc1c8823b00560f84a2c909523263dc4a2c807b000a06e45038e8a802708ec0098f6f006210141f0843920c23a246e0802b0841014683086ff1b81004e0078031002606e401596ee80273dbc0188439080a0f84009846320c237047a681bd105609c482840139ede00c421c8401080a0f84b77801d217e004c023c2d500833d34830403180623a242008405005633b421083e1029100c620290610056011c20083e1304e0c2c6768f6f006206f489c92b71b8100c6023830b080a10046768f6f304e418401583e10dfe4cc46e0402382964d92010c3ad23de41da007d8a30042026400740218062008401583e100a2008c2c397251ce6490421784311d1216e42e498e1002a009478883b104060734a17402380620084028923f24be010407480b70556490491880e727a216e401140518062497c01583e10872163c07c81030082568c94881b70a020394a9d81ab047608f411a8ced109e299420a82970b6e544456c400f8082140401880210056009c0318051047617ec007841480c702dc28082ab304e01e42814051808214041f0843906b2010421c802b0a02012401883e10dfe06dc2738958808300c4015804100a23a4c1f080310042)))) (q (q (ReplayFast.packedGroup 6 0x628c01a908d29d201dc110822f00364d3c0088509028a008201ad8a303564d3c00880190a1200d429f951319421d2a01ac01731464d3ca6989eb0022004c02e8509028a14e4045816726ca310c01a82810f963172045c22f0e524d4465a405da69e17c401392c931460174051407f82ce0eb40cb405d803214241f080110c9e41dc02e918880fb275c0694069802601a203cc2311dfd019e0049440808b0f840158148805b315c0168c7e806b30ecb018c5c8023004400bd34f09061512008d8a3001e004c008802b00fa02ac00b922f08064a240524017802201f4055800f0056000c99840118a125fac1b681ab002e028c00791db269e00ac03e8079002214e409f813d031a0d5c0dd800913a22a2c6ca401786da06ac051801304f200ac00b8e891c0e422c2108275047a4144033836b301d005e1b681ab0146023405a801706d6006400980772881005e1b681ab0146031400791db269e04f400880170f9a00942be8bf68023003c0158011006a01140af81d901e2128406280cd0966049a022c1e703f621ec488887d102621e44938867103e00d400885090f9a01141a7835706a6006403f940f1a5a36b43b896db03ba346203fc2750cee044c0788d2d011e361a022c04506c6414203ec02b001e163c232800308d501160d58045002200d4bbd887b122221d4435887d115e1f3405182790a1202340df80c700fe01f404c808b2f2e5504a0792e92b4e09b4302853f012234d498c8dc281230ecc43a886b10f2219c1f084e32cea51ac18b88931142035498c8d13252e55e2045d77b10ea21ac43c8867118a1f340d58279011a2bb45748dad1a5a36a496f92152632188c31382ad049606d46d395791a32058c0458c3a808b0234bd040358022142402288c1017e004402287cb075a06ac05182790a1200ac046800f0132476c6a68d53152a2a640d080950c4601fc03e80c10b1e543423580c5012207440759603006a138c6a481470ae215341118fd6818300ac74680aa817f004428480452f8e23948ce87cb0056149c1238861018a105c25980aa808b03240cc87c7002206ac0518509005614fc02297c303b6149c0628087801e12ca022c7c7002206ac051850901560334293804503b50046051808702c2055400889ed021100460b087cf0a1214e4008816b027e052c36d4087814602fc07180870a7206340c380c102a1021e05f80e304b6098c05183e10a1202340e2977b10f221fc433853f2c8e04cc0438316817f02fc064c5092fd502fe05f80f70f9614fc064843b1391032616a8150817f028c046853901be02fcb23810f06d6136a05fc0a302e614e406f87cb075a142400c843b0de646ec087808d2c8d02e63d983cb01fa05ba05ac0b5014609e411e800300da019e015808d20c2422c7e482f1211100d603e817b006a354c6a78d4b152a06840339399031638ac075812a816b08f411d80a3082a08ec1909085014601b477f817d00f2009400b823d0bfa140422f902b23b6421c1d984cd17a20fbc5fa40b38092025a031ce0700c6421202dc1af00b5023e2c7808e8147120cbb74073805601cc05182751f250216046808481630c048148018815b00ac7be8e9704e642da054cf79023642aa052c08d0485028e0528e96812f0bfc72b80188127039406e802e811b4d3c11a98a30356007414392b681030c146f5801880f7380403cc00702d10196a20801880c329bc184801880674d3c3eb835d0ee200743cf804927bd005e0088167000e05a49a7801d0386005c2b7857102da023c3b780970132077c0bc815327fa295a00bd34f002d001e003934f038600442bb80178022070c90e815306d204f40e5801700f1001e019802500c2033433b806500f602043e28025269e023c4d789b1075a2f5406390990ade161c45692fd22ce0f8c0038bfd181221f43d78629039e03b4154849724350206030807b00ca1f1433b8025019a00cc9a789af13620eb45ea8bc7018e426445692fd22ce0f8c1a9800710ea18a431380ed01120aa443587f9056610a203dd34f0fae01ec9ef8049020101ee019809700c2009414c80b100f34edc00c40658066009403d834f06d201949a78bd50f9a5e74241836b06c6006c43a8079013202fc5e3886b18124f145e0407b806604f4032d34f181d0186019934f173500ce0128033019a01845c689771729018614c8025006603344c3898b03da1f2c5c281ab06d2025c5cc85730fea04e45c540338066164433b80ac808b003c8ed4033804a07b40198483171e18fc5cf40338f96009404c800f173215ccad49385170a03c48ed8b92804b011404c8033008a078c9a7811f0f96009400c80d1003604f43e88101069e0da410080fb017e0f2443b811c8067009400c934f0066047a022d34f023e009400c84830067046400b827a804b4edc07d8025269e040c08f801b04f6046429080612add00969a78169023e09ec2bb921d276e03ea00bc7370b2258b40328033028a164416a8737011a005c8f6873705aa1644019814500ca023400b801d004a0b542739549301e04b4744906117e605a2012c5210de60b5482282df2cfe5fac4718927286a011200bc04901020b34165872b002e0094a21807b06e102360328033028a164400e85210e6e023c9ef856f0b1e0124ab7816915760204892871717790196032808f05ce) (q (ReplayFast.packedGroup 6 0x57848354033800202641078857014203845038f6a80630264703402da1920b5c812401b841e026402a8019003606ac13c96ad22f20064000820f012e40a496384390032083c00082d9204e0cc47ef401b841e026402a8017045a016a00bc00114c20062005c001013238441f983f505ae40ca000c001002e1b8c005801b26f9005e107800b002e0184000850e802f000400c800b03a6083ca204001841e002c0008017276e06ac001805300aa0264121822d011a089c10c8091026a0bd40d681b901261d7444785bb210a27a43da9654802f012400b4029a69e190200bc20f0016015404c8243011a00040308057002e1d7401496ad2c0208a41138a93210a030cb2a96c92f3624cc0fa92cd071e16e4a39842e80531d741078099048602340d587630c81005e000820f00c2002c02a801701d10006015820f0016015404c8243011a0bbc176834f07220ab4014875d00023bfc842817d173e628c0468167044208bc5c68b890626541a014c36705aa06ac107800b00aa0264010d6ad04f2000c989401587ee31a2005c029004200ac0058027002a083c039958b00c100a601080190016009c00a8099041e08e403480590072381c501806b1c09008600580270042028c31e8647002a081c051820f061204d404682d5013200b40ac8029058217140454029814600441f0802b002a083c06c948b0b9200a4ad286fe805b005410380a307c200441078309011a0b5415e830f272200a402781ad03460a9c29240298056083c02581fd29a100860148207053200540058027041e0c24156802d0062008407f804480630f849a7808e805b005409e40298016538c15c82bd0472081c14c8015004e083c18482d504f200cc09e803d0056391c1098833234e0c3c01680291fb206e40188ea8805b1fbc054802c807b0f842a7806f0132083c9c792eb00e100cea71934f007900860b38137034a30fc6288c6d171e0afca6187fa8017081c00a8099041e090c0468227001600640199211028a004c8c88e1b00f200e450087ef099e425a005c207041e026412182272d5a00540058a5300420bd470280170dd500861078099040e5ab400a8243044e002c52982ad00fa083c04c8243011a089c1108299004222dc0b38509269e00741d68141212642e42b786b526ca30f4b9b886910ca239c43a9663203100860b381a5187e31445c788ad28925cda005c2d5040e0a64005814505ea010c1078099048602348b4882f042620e448582270442381c836906906321cdc010873f21090086284934f0041017661f805d02c62e3a021c20f0132090c0468b951c0e020c105400b840e083c04c824304565ab413c801500c21b8c03e820f0132090c0468b9505aa45a40c8883323a23f9400588e9056a417a005c20f1cda0b548b481911076206441991d10132010c7f28e071dfe41ac48e95df02ee05ecc66800b014e20b4873407d813237b2039c20f1d3501a628480db00b1012e03980ac807b283c29f403b807a381a01ccefd209500ce04c80191c0e3bfc171904b21920fcc1078061213e4cbc444814b098a135c21c804b2cae414c27e974f095a413200ac03305da00ec01c8239036e551c00a80a500d20dec14c807d03ee4f0a03ec03305da551c00a806b0026006405d8135041e591c0dd835b21f21f84ad88c011d2611bc967913700f901a601982ed2a8e00540528099036e373401c823900d6009c00980190176051410781ab01ea09e474980190176083c7238099042a059c703805f1c0a20cc0348a03234e02a68248fc6814b0bb419d947f04bd00e601982ed0026026420a803305da083c04c8243011a00ec009803880f30264703805f007b0fd4031403b80660bb40098135007a009c704803b0fa229b201ec03305da004c04c820f04861d748c898db045d00ce0918065006600f4107802b00f2006415d80b31dfe22241748e2480f3083c0158e470132010c16a82171076222c83091c5037a2bd2032c3e1014500ce0158065041e391c04c804320c201e411c80a50066004401e87ef037a1bba052c1ab04f2028c1ff8011042a1fbc419827d2c92095203cc03d0132083c121808d0fde06f434a81a903661bb4c51822d2bf50196107806505aa026401e906100f2027c4f781c902e2426a04fc1bd22c901e603c801906ca027a03cc099041e1b341f98078813f0264107822d07c202641078399253a27bc21c809e807b00ac83080a307c20264107803d014a02ac3f786cd015242140468273264e27fc734403d8bd20f8410780990086004410a87ef1b8220ec44580b9060600f205cc43d14721f9a059c11b20d902aea6880a5860e281c23f4099800a028a04ac20f15fd02461b580b3196d023e1d683a902cd022e24c824280f70234002824280d3082c62b83ef18ed017e84280131dfd016600c8e1b0026018202ad8a300b2028c1fd84fb0806513411c823d004e193c9a7802b0bde0e44030808100f60e8c700805500be00641af8f4104a230041c380fd0835019e7008b8e80bf0e443c3801900ab019c962403b804e382402f401780264edc00b8011034e06c4009815900d214240a281ab054e4d3c01d8243044245dc11784690a72008201dc01303560a9c8c3801702ae08d402a80b900ea00ec676405d82ce31441408b8e806b39b40268dc112624172009c0170026) (ReplayFast.packedGroup 5 0x9cc05881b70025006e00f8017087200dc00582d51baa20ec445883323a2001c00d8acb088e008402798a3061606e407381ab013a02dc13c95df20110086010801f801a00240869060801b005c0038001041e003406d80b1036e002413b40178012019400b400d800e1424004803700160b546ea883323a2051404c820f04860234006801f009e628c0d18157035a08bc10c81ab045a00bc0f0811104f2027403a95df072a103c02e401f8132002400f803f0043006c5038e88803f083c00680990012007c01096ad00a10086000820f001a026412181ab0ec6008446a94ab066614fa010c009001a007c003820f0132090c046800101621bc40a28034803f003410780990012007cb5683ed2192000404c8dff11c2440c744401f87c2000410780b1001607c40d5400d800e00240db97850016002416a8041000e083c04c824300160bec00482d507c25a441da800d20c1004e0098e86803700248304017808e002a004c017000e083c04c8055048602341c880370016000409884130c3a002405892c708720eec329850c802f083c04c805500160b540108206800f422c00b8eff003e102410780010102001c204820f013200040408077011a006c11c8099082a2e3a00dc099004e382a003c007041e026401285e3006e002c16a8077011a084441d87ff02d2006c1f08055011a000404c914d2082131c29984cd0fd60cb200fc20f0132188400b8001010201dc046801f1c161054033401f802e3bfc107800101020e4404c85e3006e002c16a8077011a084441d87ff1c020094067801b829a022200bc20f013200040408077006e002c16a808d042220ec445801b002e00b41c88031018a007a018c01700160b5410780990002020403b8037011a084441d888b003600b4a6090fc805b0e4410780010102036c04c962f2bc5006e00b83910036112c00fc20f0002025c04f8e888037005c1c8820f01320004040803700160b5403b808d042220ec44595e3041e000404080db00f9005e830820f0002005c04b83670015005e10780010102026406d800b05aa00840d54013b10e56dcb63400bb1460064000820f0016004c81480270059004e00c800b002e004c00f801b0132083c0db8033004e018c02640178002083c6f580270129002e00d80190002026410786210486023400b80970026007c018800b210a083c0009029012e026401c82d7265e28149a2952f2e9d00e60188001041e025c80f90272a72281c2238e810372408a00bc20f01321884121808d0bba006c00b8013003e06ac13c96ad036e373475a81bb106620ec8e8888b210a0d2c01d91a50072244c70340399fca))) (q (ReplayFast.packedGroup 3 0x264000823d0016004c11a8019004a005ca74801d000e01b41f0824f001214fc00f800f09c62c4408581f90036003432982850f06050c27684ef0c6e02f41858003087239dc96b80af04ad009600c80990146000411e80070047007400780f923e24a2499840198146026432780070031008605a8206803f0624103401ba722081a00cc1170031005e17980188027087400c400d8512081a005c21b003100263828018800b0014003c00906d600640088509269e0d3c0039062801300041b587dc800f0b54011805e80033dbc04c8e070056422c00b800d001200dc00582d51baa20ec445800700020264107801b010a) (q (ReplayFast.packedGroup 2 0x292411d84150145001e0028007014601ec014400782ba00160018011000229240038009269e0074002800b316a003c043809a80174d3c00880228013001c0088509269e01fa003c007000a04f2003d34f000208ec0088509002a381a001d34f003a028c04c8001047a001c001802124f1000e00c86410146) (ReplayFast.packedGroup 0 0x628c001823d0001000e00280070006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37195 : (runProg 6 (evenMask 217) (s37195,get4 s37195 0) p37195).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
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
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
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
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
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
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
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
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z6465 := (m.poolC false [27, 39] [30] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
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
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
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
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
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
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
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
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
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
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h28 h40 h76 h78 h84 h86 h88 h92 h104 h106 h126
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R (R (R (R Z6465 u28 28) u40 40) u92 92) u104 104)
  have u95 := (R (R (R (R Z6466 u28 28) u40 40) u92 92) u104 104)
  have u47 := (R (R (R (R Z6467 u28 28) u40 40) u92 92) u104 104)
  have u111 := (R (R (R (R Z6468 u28 28) u40 40) u92 92) u104 104)
  have good : Claims4 f s37195 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3359,(R (R Z7454 u40 40) u104 104),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4326,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1853,(R (R Z5040 u76 76) u106 106),Z1853,Z1853⟩,⟨(R u49 Z2595 49),(R (R Z6818 u28 28) u92 92),(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨Z154,Z3620,(R (R Z7666 u28 28) u92 92),Z154⟩,⟨(R (R Z1153 u24 24) u31 31),Z4502,(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨Z2016,(R Z5404 u86 86),Z2016,Z2016⟩,⟨(R Z2778 u62 62),(R (R Z6959 u28 28) u92 92),(R Z2778 u62 62),(R Z2778 u62 62)⟩⟩,⟨⟨(R u79 Z343 79),Z3810,Z7759,(R u79 Z343 79)⟩,⟨(R Z1336 u92 92),(R Z4659 u106 106),(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨(R Z2237 u111 111),(R Z5569 u106 106),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u126 Z2992 126),(R (R Z7112 u28 28) u92 92),(R u126 Z2992 126),(R u126 Z2992 126)⟩⟩,⟨⟨(R Z588 u28 28),Z4038,(R Z588 u28 28),(R Z588 u28 28)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z4899,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u78 Z2378 78),Z5783,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R u126 Z3210 126),Z7244,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3436,(R (R (R (R Z7571 u28 28) u40 40) u92 92) u104 104),(R u65 Z26 65)⟩,⟨Z917,Z4354,Z917,Z917⟩,⟨Z1899,(R Z5323 u86 86),Z1899,Z1899⟩,⟨Z2647,(R (R Z6849 u40 40) u104 104),Z2647,Z2647⟩⟩,⟨⟨(R u1 Z199 1),Z3665,(R (R Z7682 u28 28) u92 92),(R u1 Z199 1)⟩,⟨(R u88 Z1218 88),Z4530,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2109,(R Z5447 u106 106),Z2109,Z2109⟩,⟨(R u127 Z2837 127),Z6989,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u88 Z396 88),Z3849,Z7788,(R u88 Z396 88)⟩,⟨(R (R Z1388 u92 92) u95 95),Z4716,(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨Z2254,(R Z5656 u106 106),Z2254,Z2254⟩,⟨(R u63 Z3037 63),Z7136,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4088 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1750,(R Z4952 u76 76),Z1750,Z1750⟩,⟨(R (R Z2502 u104 104) u111 111),(R Z5819 u106 106),(R (R Z2502 u104 104) u111 111),(R (R Z2502 u104 104) u111 111)⟩,⟨(R u126 Z3226 126),(R (R Z7273 u40 40) u104 104),(R u126 Z3226 126),(R u126 Z3226 126)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3500,(R (R Z7615 u40 40) u104 104),(R u1 Z43 1)⟩,⟨(R u88 (R u84 Z1015 84) 88),Z4410,(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨Z1932,(R (R Z5345 u86 86) u106 106),Z1932,Z1932⟩,⟨(R u84 Z2686 84),Z6882,(R u84 Z2686 84),(R u84 Z2686 84)⟩⟩,⟨⟨(R u65 Z239 65),Z3716,Z7710,(R u65 Z239 65)⟩,⟨Z1268,Z4572,Z1268,Z1268⟩,⟨Z2143,(R Z5514 u106 106),Z2143,Z2143⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z7017 u40 40) u104 104),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z452 65),(R Z3911 u86 86),(R (R Z7818 u40 40) u104 104),(R u65 Z452 65)⟩,⟨Z1481,(R Z4790 u86 86),Z1481,Z1481⟩,⟨(R (R Z2292 u76 76) u106 106),Z5719,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3088,Z7162,Z3088,Z3088⟩⟩,⟨⟨(R u78 Z719 78),(R Z4260 u86 86),(R u78 Z719 78),(R u78 Z719 78)⟩,⟨Z1789,(R Z4987 u76 76),Z1789,Z1789⟩,⟨(R u113 Z2530 113),Z5858,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 (R (R Z3263 u95 95) u111 111) 127),(R (R Z7300 u40 40) u104 104),(R u127 (R (R Z3263 u95 95) u111 111) 127),(R u127 (R (R Z3263 u95 95) u111 111) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3555,(R (R (R (R Z7645 u28 28) u40 40) u92 92) u104 104),(R u1 Z91 1)⟩,⟨Z1075,Z4460,Z1075,Z1075⟩,⟨Z1969,(R Z5371 u86 86),Z1969,Z1969⟩,⟨(R u113 Z2731 113),Z6913,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z286,Z3759,Z7738,Z286⟩,⟨Z1298,(R Z4624 u106 106),Z1298,Z1298⟩,⟨Z2162,Z5543,Z2162,Z2162⟩,⟨(R u113 Z2946 113),Z7042,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z517 15),Z4006,Z7835,(R u15 Z517 15)⟩,⟨(R u126 Z1533 126),Z4850,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2338,Z5750,Z2338,Z2338⟩,⟨(R Z3123 u92 92),(R (R Z7220 u40 40) u104 104),(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨(R (R (R u79 Z757 79) u95 95) u111 111),(R (R Z4288 u86 86) u106 106),(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨Z1818,(R Z5017 u76 76),Z1818,Z1818⟩,⟨(R u49 Z2547 49),Z6746,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3300 127),(R (R Z7416 u40 40) u104 104),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3378,Z7464,(R u1 Z7 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4334,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1864,(R Z5047 u76 76),Z1864,Z1864⟩,⟨(R u49 Z2609 49),(R (R Z6823 u28 28) u92 92),(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨(R Z165 u20 20),Z3637,(R (R (R (R Z7670 u28 28) u40 40) u92 92) u104 104),(R Z165 u20 20)⟩,⟨(R u88 Z1158 88),Z4514,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R (R Z2027 u104 104) u111 111),(R Z5412 u86 86),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R u126 Z2787 126),(R (R (R (R Z6975 u28 28) u40 40) u92 92) u104 104),(R u126 Z2787 126),(R u126 Z2787 126)⟩⟩,⟨⟨Z353,Z3817,Z7764,Z353⟩,⟨(R Z1340 u92 92),(R Z4666 u106 106),(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨Z2242,Z5579,Z2242,Z2242⟩,⟨(R u126 Z3004 126),(R (R Z7116 u28 28) u92 92),(R u126 Z3004 126),(R u126 Z3004 126)⟩⟩,⟨⟨Z618,(R (R Z4058 u76 76) u86 86),Z618,Z618⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z4939 u76 76) u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u126 Z2388 126),Z5794,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨(R u126 Z3214 126),(R (R Z7250 u40 40) u104 104),(R u126 Z3214 126),(R u126 Z3214 126)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3462,(R (R Z7577 u28 28) u92 92),(R u65 Z30 65)⟩,⟨(R u84 Z949 84),Z4364,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z1906,(R Z5329 u86 86),Z1906,Z1906⟩,⟨Z2664,(R (R Z6856 u40 40) u104 104),Z2664,Z2664⟩⟩,⟨⟨(R u1 Z207 1),Z3682,(R (R Z7686 u28 28) u92 92),(R u1 Z207 1)⟩,⟨(R u88 Z1228 88),Z4538,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2128,(R Z5466 u106 106),Z2128,Z2128⟩,⟨(R u127 Z2849 127),Z6995,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z414 1),Z3861,(R (R Z7798 u40 40) u104 104),(R u1 Z414 1)⟩,⟨(R Z1393 u95 95),(R Z4739 u76 76),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2258,Z5669,Z2258,Z2258⟩,⟨(R u127 Z3051 127),Z7149,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u78 Z705 78),(R Z4098 u76 76),(R u78 Z705 78),(R u78 Z705 78)⟩,⟨(R Z1759 u106 106),(R Z4967 u76 76),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2509 49),Z5828,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3233 63),(R (R Z7277 u40 40) u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3517,Z7631,(R u65 Z63 65)⟩,⟨Z1027,Z4422,Z1027,Z1027⟩,⟨Z1942,(R (R Z5356 u86 86) u106 106),Z1942,Z1942⟩,⟨Z2690,(R (R Z6894 u40 40) u104 104),Z2690,Z2690⟩⟩,⟨⟨Z251,Z3722,(R (R Z7715 u40 40) u104 104),Z251⟩,⟨Z1280,Z4590,Z1280,Z1280⟩,⟨Z2147,Z5528,Z2147,Z2147⟩,⟨(R u88 Z2898 88),(R (R Z7021 u40 40) u104 104),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨Z474,Z3954,(R (R Z7822 u40 40) u104 104),Z474⟩,⟨(R Z1495 u95 95),Z4799,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2300,(R Z5725 u106 106),Z2300,Z2300⟩,⟨Z3099,Z7169,Z3099,Z3099⟩⟩,⟨⟨(R u78 Z723 78),(R Z4270 u86 86),(R u78 Z723 78),(R u78 Z723 78)⟩,⟨Z1798,(R Z4999 u76 76),Z1798,Z1798⟩,⟨(R u113 Z2534 113),Z6714,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3271 63),(R (R (R (R Z7336 u28 28) u40 40) u92 92) u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3578,(R (R Z7649 u28 28) u92 92),(R u65 Z115 65)⟩,⟨Z1084,Z4476,Z1084,Z1084⟩,⟨(R Z1973 u104 104),(R Z5378 u86 86),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u113 Z2739 113),(R (R Z6920 u28 28) u92 92),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z300,Z3763,Z7746,Z300⟩,⟨Z1308,Z4633,Z1308,Z1308⟩,⟨(R Z2212 u47 47),(R Z5552 u106 106),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u113 Z2955 113),Z7052,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z531 15),Z4018,Z7842,(R u15 Z531 15)⟩,⟨(R u126 (R u78 Z1542 78) 126),Z4856,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R Z2344 u111 111),Z5756,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u63 Z3140 63),(R (R Z7227 u28 28) u92 92),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z765 15),(R Z4296 u86 86),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1826,(R (R Z5022 u76 76) u106 106),Z1826,Z1826⟩,⟨(R u49 Z2551 49),Z6759,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3320,(R (R (R (R Z7427 u28 28) u40 40) u92 92) u104 104),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3395,(R (R Z7471 u40 40) u104 104),(R u1 Z18 1)⟩,⟨(R Z885 u20 20),(R Z4341 u106 106),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1868,(R Z5054 u76 76),Z1868,Z1868⟩,⟨(R u113 Z2623 113),Z6829,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨Z174,Z3644,(R (R Z7674 u28 28) u92 92),Z174⟩,⟨(R u88 Z1165 88),Z4519,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2084,Z5421,Z2084,Z2084⟩,⟨(R Z2802 u86 86),(R (R Z6979 u28 28) u92 92),(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3829,Z7768,(R (R Z376 u24 24) u40 40)⟩,⟨(R (R Z1362 u28 28) u31 31),Z4684,(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨Z2246,(R Z5591 u106 106),Z2246,Z2246⟩,⟨Z3018,Z7127,Z3018,Z3018⟩⟩,⟨⟨(R u79 (R u78 Z645 78) 79),(R Z4064 u76 76),(R u79 (R u78 Z645 78) 79),(R u79 (R u78 Z645 78) 79)⟩,⟨Z1712,(R (R Z4943 u76 76) u86 86),Z1712,Z1712⟩,⟨Z2454,(R Z5799 u106 106),Z2454,Z2454⟩,⟨(R u126 Z3218 126),Z7254,(R u126 Z3218 126),(R u126 Z3218 126)⟩⟩⟩,⟨⟨⟨Z35,Z3467,(R (R Z7590 u40 40) u104 104),Z35⟩,⟨(R u84 Z953 84),Z4384,(R u84 Z953 84),(R u84 Z953 84)⟩,⟨Z1919,(R (R Z5333 u86 86) u106 106),Z1919,Z1919⟩,⟨(R Z2672 u20 20),(R (R Z6864 u40 40) u104 104),(R Z2672 u20 20),(R Z2672 u20 20)⟩⟩,⟨⟨(R u65 Z221 65),Z3688,Z7692,(R u65 Z221 65)⟩,⟨Z1239,Z4546,Z1239,Z1239⟩,⟨(R Z2134 u106 106),(R Z5488 u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2859,Z7000,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z434 65),Z3868,(R (R Z7802 u40 40) u104 104),(R u65 Z434 65)⟩,⟨Z1454,(R Z4746 u76 76),Z1454,Z1454⟩,⟨Z2262,(R Z5690 u106 106),Z2262,Z2262⟩,⟨(R u127 Z3062 127),(R (R Z7154 u40 40) u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u78 Z710 78),(R Z4107 u76 76),(R u78 Z710 78),(R u78 Z710 78)⟩,⟨(R Z1763 u106 106),(R Z4971 u76 76),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2515 49),(R Z5840 u106 106),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3241 63),Z7284,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3527,(R (R (R (R Z7636 u28 28) u40 40) u92 92) u104 104),(R u65 Z67 65)⟩,⟨Z1063,Z4432,Z1063,Z1063⟩,⟨Z1955,(R Z5363 u86 86),Z1955,Z1955⟩,⟨Z2694,Z6901,Z2694,Z2694⟩⟩,⟨⟨Z270,Z3738,Z7723,Z270⟩,⟨Z1286,Z4600,Z1286,Z1286⟩,⟨Z2151,Z5534,Z2151,Z2151⟩,⟨Z2912,Z7028,Z2912,Z2912⟩⟩,⟨⟨Z483,(R Z3988 u86 86),(R (R Z7826 u40 40) u104 104),Z483⟩,⟨Z1501,Z4816,Z1501,Z1501⟩,⟨Z2314,Z5729,Z2314,Z2314⟩,⟨Z3109,Z7191,Z3109,Z3109⟩⟩,⟨⟨(R u15 Z735 15),(R Z4276 u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1809,(R (R Z5005 u76 76) u106 106),Z1809,Z1809⟩,⟨(R u113 Z2538 113),Z6726,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 (R u126 Z3291 126) 127),Z7348,(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3602,(R (R Z7654 u28 28) u92 92),(R u65 Z127 65)⟩,⟨Z1094,Z4484,Z1094,Z1094⟩,⟨Z1977,(R Z5386 u86 86),Z1977,Z1977⟩,⟨Z2750,(R (R Z6934 u28 28) u92 92),Z2750,Z2750⟩⟩,⟨⟨(R u15 Z309 15),Z3769,(R (R Z7750 u40 40) u104 104),(R u15 Z309 15)⟩,⟨Z1322,Z4638,Z1322,Z1322⟩,⟨Z2219,Z5556,Z2219,Z2219⟩,⟨Z2965,(R (R Z7095 u28 28) u92 92),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z556 79),Z4026,Z7848,(R u79 Z556 79)⟩,⟨(R (R (R Z1628 u24 24) u28 28) u31 31),(R Z4869 u106 106),(R (R (R Z1628 u24 24) u28 28) u31 31),(R (R (R Z1628 u24 24) u28 28) u31 31)⟩,⟨Z2349,(R Z5761 u106 106),Z2349,Z2349⟩,⟨(R u127 (R u126 Z3154 126) 127),(R (R Z7232 u28 28) u92 92),(R u127 (R u126 Z3154 126) 127),(R u127 (R u126 Z3154 126) 127)⟩⟩,⟨⟨(R u79 (R u78 Z786 78) 79),(R Z4304 u86 86),(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨Z1833,(R Z5026 u76 76),Z1833,Z1833⟩,⟨(R u113 Z2571 113),Z6783,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3327,Z7434,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3418,Z7481,(R u65 Z22 65)⟩,⟨Z889,Z4346,Z889,Z889⟩,⟨Z1873,(R Z5318 u86 86),Z1873,Z1873⟩,⟨(R u113 Z2634 113),Z6839,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u84 Z186 84),Z3651,(R (R Z7678 u28 28) u92 92),(R u84 Z186 84)⟩,⟨(R u88 (R u84 Z1213 84) 88),Z4523,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2104,Z5425,Z2104,Z2104⟩,⟨(R u63 Z2814 63),Z6984,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u88 Z382 88),Z3842,(R (R Z7778 u40 40) u104 104),(R u88 Z382 88)⟩,⟨Z1381,Z4700,Z1381,Z1381⟩,⟨Z2250,Z5628,Z2250,Z2250⟩,⟨(R u63 Z3030 63),Z7132,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4078 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1733,(R (R Z4947 u76 76) u86 86),Z1733,Z1733⟩,⟨(R (R Z2478 u40 40) u47 47),Z5811,(R (R Z2478 u40 40) u47 47),(R (R Z2478 u40 40) u47 47)⟩,⟨(R u126 Z3222 126),Z7262,(R u126 Z3222 126),(R u126 Z3222 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3493,(R (R Z7605 u40 40) u104 104),(R u1 Z39 1)⟩,⟨(R u88 (R u84 Z1003 84) 88),Z4402,(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z1924,(R Z5337 u86 86),Z1924,Z1924⟩,⟨Z2681,(R (R Z6868 u40 40) u104 104),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z232 65),Z3704,Z7704,(R u65 Z232 65)⟩,⟨Z1262,Z4560,Z1262,Z1262⟩,⟨Z2139,(R Z5492 u106 106),Z2139,Z2139⟩,⟨(R Z2881 u24 24),Z7012,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u65 Z446 65),Z3882,Z7813,(R u65 Z446 65)⟩,⟨(R Z1471 u31 31),(R Z4784 u86 86),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2276,(R Z5710 u106 106),Z2276,Z2276⟩,⟨Z3073,Z7158,Z3073,Z3073⟩⟩,⟨⟨(R u78 Z715 78),(R Z4254 u86 86),(R u78 Z715 78),(R u78 Z715 78)⟩,⟨Z1783,(R Z4976 u76 76),Z1783,Z1783⟩,⟨(R u113 Z2526 113),(R Z5847 u106 106),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3250 127),Z7290,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3539,(R (R Z7641 u28 28) u92 92),(R u65 Z71 65)⟩,⟨(R Z1070 u86 86),(R Z4444 u106 106),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1959,(R Z5367 u86 86),Z1959,Z1959⟩,⟨(R u49 Z2706 49),Z6907,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u78 Z275 78),Z3747,Z7733,(R u78 Z275 78)⟩,⟨Z1294,Z4608,Z1294,Z1294⟩,⟨Z2155,Z5538,Z2155,Z2155⟩,⟨(R u49 Z2927 49),Z7034,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u78 Z502 78),Z3996,(R (R Z7830 u40 40) u104 104),(R u78 Z502 78)⟩,⟨(R (R Z1525 u14 14) u62 62),Z4822,(R (R Z1525 u14 14) u62 62),(R (R Z1525 u14 14) u62 62)⟩,⟨Z2327,(R Z5735 u106 106),Z2327,Z2327⟩,⟨(R Z3119 u92 92),Z7198,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4280 u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1813,(R Z5010 u76 76),Z1813,Z1813⟩,⟨(R u49 Z2543 49),(R (R Z6736 u28 28) u92 92),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3295 127),(R (R Z7380 u40 40) u104 104),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨Z139,Z3616,(R (R (R (R Z7660 u28 28) u40 40) u92 92) u104 104),Z139⟩,⟨Z1129,Z4492,Z1129,Z1129⟩,⟨(R (R Z1999 u40 40) u47 47),(R (R Z5397 u86 86) u106 106),(R (R Z1999 u40 40) u47 47),(R (R Z1999 u40 40) u47 47)⟩,⟨(R Z2774 u62 62),(R (R Z6939 u40 40) u104 104),(R Z2774 u62 62),(R Z2774 u62 62)⟩⟩,⟨⟨(R u79 Z334 79),Z3793,Z7754,(R u79 Z334 79)⟩,⟨Z1332,(R Z4654 u106 106),Z1332,Z1332⟩,⟨Z2229,Z5564,Z2229,Z2229⟩,⟨(R Z2988 u62 62),Z7106,(R Z2988 u62 62),(R Z2988 u62 62)⟩⟩,⟨⟨Z574,Z4033,Z574,Z574⟩,⟨(R u88 Z1646 88),(R Z4887 u106 106),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R (R Z2371 u14 14) u62 62),(R Z5771 u106 106),(R (R Z2371 u14 14) u62 62),(R (R Z2371 u14 14) u62 62)⟩,⟨(R u127 Z3165 127),(R (R Z7236 u28 28) u92 92),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z793 79),Z4316,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1846,(R Z5034 u76 76),Z1846,Z1846⟩,⟨(R u113 Z2575 113),Z6790,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3351,Z7440,Z3351,Z3351⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3372,Z7458,(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4328,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1858,(R Z5043 u76 76),Z1858,Z1858⟩,⟨(R u49 Z2596 49),(R (R Z6819 u28 28) u92 92),(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨Z159,Z3632,(R (R (R (R Z7667 u28 28) u40 40) u92 92) u104 104),Z159⟩,⟨(R (R Z1154 u24 24) u31 31),Z4504,(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨Z2019,(R Z5405 u86 86),Z2019,Z2019⟩,⟨(R Z2779 u62 62),(R (R Z6964 u40 40) u104 104),(R Z2779 u62 62),(R Z2779 u62 62)⟩⟩,⟨⟨(R u79 Z344 79),Z3811,Z7760,(R u79 Z344 79)⟩,⟨(R Z1337 u92 92),(R Z4660 u106 106),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨(R Z2238 u111 111),(R Z5570 u106 106),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z2995,(R (R Z7113 u28 28) u92 92),Z2995,Z2995⟩⟩,⟨⟨(R Z589 u28 28),Z4040,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z4901,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u126 Z2382 126),Z5784,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨(R u126 Z3211 126),Z7245,(R u126 Z3211 126),(R u126 Z3211 126)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3437,(R (R Z7574 u28 28) u92 92),(R u65 Z27 65)⟩,⟨(R Z940 u20 20),Z4356,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1900,(R Z5325 u86 86),Z1900,Z1900⟩,⟨Z2652,Z6851,Z2652,Z2652⟩⟩,⟨⟨(R u1 Z200 1),Z3670,(R (R Z7683 u28 28) u92 92),(R u1 Z200 1)⟩,⟨(R u88 (R u84 Z1225 84) 88),Z4532,(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2121,Z5455,Z2121,Z2121⟩,⟨(R u127 Z2840 127),Z6990,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z401 u104 104),Z3854,Z7794,(R Z401 u104 104)⟩,⟨(R (R Z1389 u92 92) u95 95),Z4724,(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨Z2255,Z5658,Z2255,Z2255⟩,⟨(R u127 Z3045 127),(R (R Z7138 u40 40) u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u78 Z702 78),(R Z4092 u76 76),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1751,(R (R Z4959 u76 76) u106 106),Z1751,Z1751⟩,⟨(R Z2503 u111 111),(R Z5820 u106 106),(R Z2503 u111 111),(R Z2503 u111 111)⟩,⟨(R u126 Z3227 126),(R (R Z7274 u40 40) u104 104),(R u126 Z3227 126),(R u126 Z3227 126)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3501,(R (R Z7616 u40 40) u104 104),(R u1 Z44 1)⟩,⟨(R (R u84 Z1020 84) u92 92),Z4412,(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨Z1933,(R Z5346 u86 86),Z1933,Z1933⟩,⟨Z2687,Z6884,Z2687,Z2687⟩⟩,⟨⟨Z244,Z3718,(R (R Z7712 u40 40) u104 104),Z244⟩,⟨Z1271,Z4576,Z1271,Z1271⟩,⟨Z2144,Z5517,Z2144,Z2144⟩,⟨Z2886,(R (R Z7018 u40 40) u104 104),Z2886,Z2886⟩⟩,⟨⟨Z455,Z3930,(R (R Z7819 u40 40) u104 104),Z455⟩,⟨Z1482,(R Z4791 u86 86),Z1482,Z1482⟩,⟨(R Z2293 u76 76),Z5721,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R Z3093 u28 28),Z7163,(R Z3093 u28 28),(R Z3093 u28 28)⟩⟩,⟨⟨(R u78 Z720 78),(R Z4262 u86 86),(R u78 Z720 78),(R u78 Z720 78)⟩,⟨Z1791,(R Z4993 u76 76),Z1791,Z1791⟩,⟨(R u113 Z2531 113),Z5864,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3264,Z7302,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3557,(R (R Z7646 u28 28) u92 92),(R u1 Z92 1)⟩,⟨Z1081,Z4470,Z1081,Z1081⟩,⟨Z1970,(R Z5373 u86 86),Z1970,Z1970⟩,⟨(R u113 Z2732 113),Z6914,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u78 Z288 78),Z3760,(R (R Z7741 u40 40) u104 104),(R u78 Z288 78)⟩,⟨Z1305,Z4628,Z1305,Z1305⟩,⟨Z2189,Z5547,Z2189,Z2189⟩,⟨(R u113 Z2947 113),Z7043,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z518 15),Z4008,Z7836,(R u15 Z518 15)⟩,⟨(R u126 (R u78 Z1536 78) 126),(R Z4852 u106 106),(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨Z2340,Z5753,Z2340,Z2340⟩,⟨Z3124,Z7222,Z3124,Z3124⟩⟩,⟨⟨Z758,(R Z4290 u86 86),Z758,Z758⟩,⟨Z1820,(R Z5018 u76 76),Z1820,Z1820⟩,⟨(R u49 Z2548 49),(R (R Z6752 u28 28) u92 92),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3317,(R (R Z7423 u28 28) u92 92),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3380,(R (R Z7468 u40 40) u104 104),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4336,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1865 u104 104),(R Z5048 u76 76),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u49 Z2610 49),(R (R Z6826 u28 28) u92 92),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R Z166 u20 20),Z3639,(R (R (R (R Z7671 u28 28) u40 40) u92 92) u104 104),(R Z166 u20 20)⟩,⟨(R u88 Z1159 88),Z4516,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R (R Z2028 u104 104) u111 111),(R Z5413 u86 86),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R u126 Z2790 126),(R (R Z6976 u28 28) u92 92),(R u126 Z2790 126),(R u126 Z2790 126)⟩⟩,⟨⟨Z354,Z3823,Z7765,Z354⟩,⟨Z1355,(R Z4668 u106 106),Z1355,Z1355⟩,⟨Z2243,Z5581,Z2243,Z2243⟩,⟨Z3006,(R (R Z7117 u28 28) u92 92),Z3006,Z3006⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4059 u76 76) u86 86),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z4940 u76 76) u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u78 Z2389 78),(R Z5796 u106 106),(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨(R u126 Z3215 126),Z7251,(R u126 Z3215 126),(R u126 Z3215 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3463,(R (R Z7581 u40 40) u104 104),(R u65 Z31 65)⟩,⟨(R u84 Z950 84),Z4374,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1907,(R Z5330 u86 86),Z1907,Z1907⟩,⟨(R Z2669 u20 20),Z6860,(R Z2669 u20 20),(R Z2669 u20 20)⟩⟩,⟨⟨(R u1 Z211 1),Z3683,(R (R Z7687 u28 28) u92 92),(R u1 Z211 1)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z4540,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R Z2130 u106 106),Z5470,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z2850 127),Z6996,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z415 1),Z3863,(R (R Z7799 u40 40) u104 104),(R u1 Z415 1)⟩,⟨Z1447,(R Z4740 u76 76),Z1447,Z1447⟩,⟨Z2259,(R Z5680 u106 106),Z2259,Z2259⟩,⟨(R u127 Z3056 127),Z7150,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u78 Z706 78),(R Z4100 u76 76),(R u78 Z706 78),(R u78 Z706 78)⟩,⟨(R Z1760 u106 106),(R Z4968 u76 76),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2510 49),Z5832,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3234 63),Z7278,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3519,(R (R Z7633 u28 28) u92 92),(R u65 Z64 65)⟩,⟨Z1032,Z4424,Z1032,Z1032⟩,⟨Z1943,(R Z5358 u86 86),Z1943,Z1943⟩,⟨(R u84 Z2691 84),Z6896,(R u84 Z2691 84),(R u84 Z2691 84)⟩⟩,⟨⟨Z259,Z3725,(R (R Z7716 u40 40) u104 104),Z259⟩,⟨Z1282,Z4592,Z1282,Z1282⟩,⟨Z2148,Z5530,Z2148,Z2148⟩,⟨(R u88 Z2900 88),Z7022,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨Z475,(R Z3974 u76 76),(R (R Z7823 u40 40) u104 104),Z475⟩,⟨(R Z1496 u95 95),(R Z4806 u106 106),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2303,Z5726,Z2303,Z2303⟩,⟨Z3100,Z7172,Z3100,Z3100⟩⟩,⟨⟨(R u15 Z727 15),(R Z4272 u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1799,(R Z5002 u76 76),Z1799,Z1799⟩,⟨(R u113 Z2535 113),(R (R Z6719 u28 28) u92 92),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3272 63),(R (R Z7339 u28 28) u92 92),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3589,(R (R Z7650 u28 28) u92 92),(R u65 Z116 65)⟩,⟨Z1085,Z4478,Z1085,Z1085⟩,⟨(R Z1974 u104 104),(R Z5379 u86 86),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u113 Z2743 113),(R (R Z6925 u40 40) u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u15 Z302 15),Z3764,Z7747,(R u15 Z302 15)⟩,⟨Z1319,Z4634,Z1319,Z1319⟩,⟨(R Z2214 u47 47),Z5553,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u113 Z2956 113),(R (R Z7061 u40 40) u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z550 79),Z4020,Z7843,(R u79 Z550 79)⟩,⟨(R u126 (R u78 Z1545 78) 126),Z4857,(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨(R Z2345 u111 111),Z5757,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u127 (R u126 Z3151 126) 127),(R (R Z7228 u28 28) u92 92),(R u127 (R u126 Z3151 126) 127),(R u127 (R u126 Z3151 126) 127)⟩⟩,⟨⟨(R u15 Z766 15),(R Z4298 u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1827,(R Z5023 u76 76),Z1827,Z1827⟩,⟨(R u113 Z2568 113),Z6761,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3324,(R (R Z7429 u28 28) u92 92),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3397,(R (R Z7472 u40 40) u104 104),(R u65 Z19 65)⟩,⟨(R Z886 u20 20),(R Z4342 u106 106),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R Z1869 u104 104),(R Z5313 u86 86),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u113 Z2624 113),(R (R Z6832 u40 40) u104 104),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u84 Z177 84),Z3645,(R (R Z7675 u28 28) u92 92),(R u84 Z177 84)⟩,⟨Z1167,Z4520,Z1167,Z1167⟩,⟨Z2087,Z5422,Z2087,Z2087⟩,⟨Z2806,(R (R Z6980 u28 28) u92 92),Z2806,Z2806⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3830,(R (R Z7769 u40 40) u104 104),(R (R Z377 u24 24) u40 40)⟩,⟨(R (R Z1363 u28 28) u31 31),Z4688,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2247,Z5594,Z2247,Z2247⟩,⟨(R u63 Z3023 63),Z7129,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 (R u78 Z646 78) 79),(R Z4068 u76 76),(R u79 (R u78 Z646 78) 79),(R u79 (R u78 Z646 78) 79)⟩,⟨Z1723,(R (R Z4944 u76 76) u86 86),Z1723,Z1723⟩,⟨(R (R Z2475 u40 40) u47 47),(R Z5800 u106 106),(R (R Z2475 u40 40) u47 47),(R (R Z2475 u40 40) u47 47)⟩,⟨(R u126 Z3219 126),Z7255,(R u126 Z3219 126),(R u126 Z3219 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3488,Z7592,(R u1 Z36 1)⟩,⟨Z969,Z4386,Z969,Z969⟩,⟨Z1920,(R Z5334 u86 86),Z1920,Z1920⟩,⟨(R Z2673 u20 20),(R (R Z6865 u40 40) u104 104),(R Z2673 u20 20),(R Z2673 u20 20)⟩⟩,⟨⟨(R u65 Z225 65),Z3697,Z7693,(R u65 Z225 65)⟩,⟨Z1254,Z4548,Z1254,Z1254⟩,⟨Z2135,(R Z5489 u106 106),Z2135,Z2135⟩,⟨Z2860,(R (R Z7002 u40 40) u104 104),Z2860,Z2860⟩⟩,⟨⟨(R u65 Z437 65),Z3875,Z7804,(R u65 Z437 65)⟩,⟨Z1464,(R Z4747 u76 76),Z1464,Z1464⟩,⟨Z2264,(R Z5691 u106 106),Z2264,Z2264⟩,⟨(R u127 Z3063 127),(R (R Z7155 u40 40) u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u78 Z711 78),(R Z4108 u76 76),(R u78 Z711 78),(R u78 Z711 78)⟩,⟨Z1765,(R (R Z4972 u76 76) u106 106),Z1765,Z1765⟩,⟨(R u49 Z2518 49),(R Z5841 u106 106),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 (R (R Z3247 u31 31) u47 47) 63),Z7285,(R u63 (R (R Z3247 u31 31) u47 47) 63),(R u63 (R (R Z3247 u31 31) u47 47) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3531,(R (R Z7637 u28 28) u92 92),(R u65 Z68 65)⟩,⟨Z1064,Z4436,Z1064,Z1064⟩,⟨Z1956,(R Z5364 u86 86),Z1956,Z1956⟩,⟨Z2700,Z6902,Z2700,Z2700⟩⟩,⟨⟨(R Z271 u14 14),Z3739,Z7724,(R Z271 u14 14)⟩,⟨Z1287,Z4602,Z1287,Z1287⟩,⟨Z2152,(R Z5535 u106 106),Z2152,Z2152⟩,⟨(R u49 Z2917 49),Z7029,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R Z484 u14 14),Z3990,(R (R Z7827 u40 40) u104 104),(R Z484 u14 14)⟩,⟨Z1502,Z4817,Z1502,Z1502⟩,⟨(R Z2318 u47 47),Z5730,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3111,Z7192,Z3111,Z3111⟩⟩,⟨⟨(R (R (R u15 Z741 15) u31 31) u47 47),(R Z4277 u86 86),(R (R (R u15 Z741 15) u31 31) u47 47),(R (R (R u15 Z741 15) u31 31) u47 47)⟩,⟨Z1810,(R Z5007 u76 76),Z1810,Z1810⟩,⟨(R u113 Z2540 113),Z6728,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 (R u126 Z3292 126) 127),(R (R Z7355 u40 40) u104 104),(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3613,(R (R Z7657 u28 28) u92 92),(R u65 Z128 65)⟩,⟨Z1095,(R Z4486 u106 106),Z1095,Z1095⟩,⟨Z1989,(R Z5387 u86 86),Z1989,Z1989⟩,⟨Z2753,Z6935,Z2753,Z2753⟩⟩,⟨⟨(R u15 Z320 15),Z3771,(R (R Z7751 u40 40) u104 104),(R u15 Z320 15)⟩,⟨Z1323,Z4640,Z1323,Z1323⟩,⟨Z2223,Z5557,Z2223,Z2223⟩,⟨Z2981,Z7096,Z2981,Z2981⟩⟩,⟨⟨(R u79 Z557 79),Z4028,Z7852,(R u79 Z557 79)⟩,⟨(R (R Z1629 u28 28) u31 31),Z4874,(R (R Z1629 u28 28) u31 31),(R (R Z1629 u28 28) u31 31)⟩,⟨Z2350,Z5765,Z2350,Z2350⟩,⟨(R u127 Z3162 127),(R (R Z7233 u28 28) u92 92),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 (R u78 Z787 78) 79),(R Z4306 u86 86),(R u79 (R u78 Z787 78) 79),(R u79 (R u78 Z787 78) 79)⟩,⟨Z1834,(R Z5027 u76 76),Z1834,Z1834⟩,⟨(R u113 Z2572 113),Z6784,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3328,(R (R Z7437 u40 40) u104 104),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3420,Z7484,(R u65 Z23 65)⟩,⟨(R u84 Z904 84),Z4348,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1892,(R Z5319 u86 86),Z1892,Z1892⟩,⟨(R u113 Z2635 113),(R (R Z6841 u40 40) u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R Z189 u76 76),Z3656,(R (R Z7679 u28 28) u92 92),(R Z189 u76 76)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z4524,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2105,Z5427,Z2105,Z2105⟩,⟨(R u63 Z2815 63),(R (R Z6985 u40 40) u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u88 Z385 88),Z3843,(R (R Z7779 u40 40) u104 104),(R u88 Z385 88)⟩,⟨Z1382,Z4704,Z1382,Z1382⟩,⟨Z2251,(R Z5634 u106 106),Z2251,Z2251⟩,⟨(R u63 Z3031 63),Z7133,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4080 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1735,(R (R Z4948 u76 76) u86 86),Z1735,Z1735⟩,⟨(R (R Z2479 u40 40) u47 47),Z5812,(R (R Z2479 u40 40) u47 47),(R (R Z2479 u40 40) u47 47)⟩,⟨(R u126 Z3223 126),(R (R Z7265 u40 40) u104 104),(R u126 Z3223 126),(R u126 Z3223 126)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3495,Z7611,(R u1 Z40 1)⟩,⟨(R u88 (R u84 Z1008 84) 88),Z4406,(R u88 (R u84 Z1008 84) 88),(R u88 (R u84 Z1008 84) 88)⟩,⟨Z1929,(R Z5338 u86 86),Z1929,Z1929⟩,⟨(R u84 Z2682 84),Z6875,(R u84 Z2682 84),(R u84 Z2682 84)⟩⟩,⟨⟨(R u65 Z233 65),Z3706,(R (R Z7705 u40 40) u104 104),(R u65 Z233 65)⟩,⟨Z1264,(R Z4561 u106 106),Z1264,Z1264⟩,⟨Z2140,Z5509,Z2140,Z2140⟩,⟨(R (R Z2882 u24 24) u40 40),Z7014,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z447 65),Z3884,Z7815,(R u65 Z447 65)⟩,⟨Z1478,(R Z4785 u86 86),Z1478,Z1478⟩,⟨Z2285,Z5714,Z2285,Z2285⟩,⟨Z3079,Z7159,Z3079,Z3079⟩⟩,⟨⟨(R u78 Z716 78),(R Z4257 u86 86),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1786,(R Z4977 u76 76),Z1786,Z1786⟩,⟨(R u113 Z2527 113),(R Z5848 u106 106),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3253 127),Z7291,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨Z88,Z3540,(R (R Z7642 u28 28) u92 92),Z88⟩,⟨(R Z1071 u86 86),Z4452,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1960,(R Z5368 u86 86),Z1960,Z1960⟩,⟨(R u49 Z2707 49),Z6909,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z277,Z3749,(R (R Z7734 u40 40) u104 104),Z277⟩,⟨Z1295,Z4612,Z1295,Z1295⟩,⟨Z2156,Z5539,Z2156,Z2156⟩,⟨(R u49 Z2932 49),Z7035,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z3998,(R (R Z7831 u40 40) u104 104),(R (R Z509 u76 76) u106 106)⟩,⟨(R u78 Z1529 78),Z4824,(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨Z2328,(R Z5736 u106 106),Z2328,Z2328⟩,⟨(R Z3120 u92 92),Z7200,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4282 u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1814,(R Z5012 u76 76),Z1814,Z1814⟩,⟨(R u49 Z2544 49),Z6738,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3296 127),(R (R Z7381 u40 40) u104 104),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨Z141,Z3617,(R (R Z7661 u28 28) u92 92),Z141⟩,⟨Z1141,Z4496,Z1141,Z1141⟩,⟨(R (R Z2001 u40 40) u47 47),(R (R Z5399 u86 86) u106 106),(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨(R Z2775 u62 62),Z6941,(R Z2775 u62 62),(R Z2775 u62 62)⟩⟩,⟨⟨(R u79 Z335 79),Z3794,Z7755,(R u79 Z335 79)⟩,⟨Z1333,(R Z4656 u106 106),Z1333,Z1333⟩,⟨Z2230,(R Z5566 u106 106),Z2230,Z2230⟩,⟨Z2989,(R (R Z7107 u28 28) u92 92),Z2989,Z2989⟩⟩,⟨⟨Z576,Z4034,Z576,Z576⟩,⟨(R u88 Z1647 88),Z4890,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R (R Z2373 u14 14) u62 62),(R Z5772 u106 106),(R (R Z2373 u14 14) u62 62),(R (R Z2373 u14 14) u62 62)⟩,⟨(R u127 Z3166 127),(R (R Z7237 u28 28) u92 92),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z794 79),Z4318,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1847,(R (R Z5036 u76 76) u106 106),Z1847,Z1847⟩,⟨(R u113 Z2576 113),Z6791,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3352,Z7444,Z3352,Z3352⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3375,Z7460,(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4330,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1859,(R Z5044 u76 76),Z1859,Z1859⟩,⟨(R u49 Z2597 49),(R (R Z6820 u28 28) u92 92),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R Z162 u20 20),Z3633,(R (R (R (R Z7668 u28 28) u40 40) u92 92) u104 104),(R Z162 u20 20)⟩,⟨(R Z1155 u31 31),Z4506,(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨(R (R Z2024 u104 104) u111 111),(R Z5406 u86 86),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u126 Z2781 126),(R (R Z6971 u28 28) u92 92),(R u126 Z2781 126),(R u126 Z2781 126)⟩⟩,⟨⟨(R u79 Z346 79),Z3813,Z7761,(R u79 Z346 79)⟩,⟨(R Z1338 u92 92),(R Z4662 u106 106),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨(R Z2240 u111 111),Z5573,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u126 Z2998 126),(R (R Z7114 u28 28) u92 92),(R u126 Z2998 126),(R u126 Z2998 126)⟩⟩,⟨⟨(R Z590 u28 28),Z4044,(R Z590 u28 28),(R Z590 u28 28)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z4937 u76 76) u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u78 Z2383 78),(R Z5789 u106 106),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R u126 Z3212 126),Z7247,(R u126 Z3212 126),(R u126 Z3212 126)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3439,(R (R Z7575 u28 28) u92 92),(R u65 Z28 65)⟩,⟨(R Z941 u20 20),Z4358,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1901,(R Z5327 u86 86),Z1901,Z1901⟩,⟨Z2653,Z6853,Z2653,Z2653⟩⟩,⟨⟨(R u1 Z201 1),Z3672,(R (R Z7684 u28 28) u92 92),(R u1 Z201 1)⟩,⟨(R u88 (R u84 Z1226 84) 88),Z4534,(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2122,(R Z5457 u106 106),Z2122,Z2122⟩,⟨(R u127 Z2846 127),Z6993,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z406,Z3858,Z7795,Z406⟩,⟨(R (R Z1390 u92 92) u95 95),(R Z4737 u76 76),(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨Z2256,Z5659,Z2256,Z2256⟩,⟨(R u127 Z3049 127),(R (R Z7145 u40 40) u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u78 Z703 78),(R (R Z4094 u76 76) u106 106),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1754,(R Z4962 u76 76),Z1754,Z1754⟩,⟨(R (R Z2504 u104 104) u111 111),(R Z5821 u106 106),(R (R Z2504 u104 104) u111 111),(R (R Z2504 u104 104) u111 111)⟩,⟨(R u126 Z3228 126),(R (R Z7275 u40 40) u104 104),(R u126 Z3228 126),(R u126 Z3228 126)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3505,(R (R Z7617 u40 40) u104 104),(R u1 Z45 1)⟩,⟨Z1023,Z4414,Z1023,Z1023⟩,⟨Z1934,(R Z5348 u86 86),Z1934,Z1934⟩,⟨(R u84 Z2688 84),Z6891,(R u84 Z2688 84),(R u84 Z2688 84)⟩⟩,⟨⟨Z247,Z3719,(R (R Z7713 u40 40) u104 104),Z247⟩,⟨Z1273,Z4578,Z1273,Z1273⟩,⟨Z2145,Z5521,Z2145,Z2145⟩,⟨(R u88 Z2889 88),(R (R Z7019 u40 40) u104 104),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨Z459,Z3934,(R (R Z7820 u40 40) u104 104),Z459⟩,⟨Z1491,(R (R Z4792 u86 86) u106 106),Z1491,Z1491⟩,⟨(R (R Z2294 u76 76) u106 106),Z5722,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨(R Z3094 u28 28),Z7165,(R Z3094 u28 28),(R Z3094 u28 28)⟩⟩,⟨⟨(R u78 Z721 78),(R Z4266 u86 86),(R u78 Z721 78),(R u78 Z721 78)⟩,⟨Z1796,(R (R Z4995 u76 76) u106 106),Z1796,Z1796⟩,⟨(R u113 Z2532 113),Z5869,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3269 63),(R (R Z7325 u40 40) u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3572,(R (R Z7647 u28 28) u92 92),(R u1 Z101 1)⟩,⟨Z1082,Z4472,Z1082,Z1082⟩,⟨(R Z1971 u104 104),(R (R Z5375 u86 86) u106 106),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u113 Z2733 113),Z6915,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u78 Z291 78),Z3761,Z7742,(R u78 Z291 78)⟩,⟨Z1306,Z4630,Z1306,Z1306⟩,⟨Z2191,Z5548,Z2191,Z2191⟩,⟨(R u113 Z2952 113),(R (R Z7046 u40 40) u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z519 15),Z4012,Z7838,(R u15 Z519 15)⟩,⟨(R u78 Z1538 78),Z4853,(R u78 Z1538 78),(R u78 Z1538 78)⟩,⟨(R Z2342 u111 111),(R Z5754 u106 106),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u63 Z3137 63),Z7224,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z763 15),(R Z4292 u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1821,(R Z5019 u76 76),Z1821,Z1821⟩,⟨(R u49 Z2549 49),Z6754,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3318,(R (R Z7424 u28 28) u92 92),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3392,(R (R Z7469 u40 40) u104 104),(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4338,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1866 u104 104),(R Z5051 u76 76),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u113 Z2621 113),(R (R Z6827 u28 28) u92 92),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R Z167 u20 20),Z3641,(R (R (R (R Z7672 u28 28) u40 40) u92 92) u104 104),(R Z167 u20 20)⟩,⟨(R u88 Z1161 88),Z4517,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2029 u111 111),(R Z5415 u86 86),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u126 Z2793 126),(R (R Z6977 u28 28) u92 92),(R u126 Z2793 126),(R u126 Z2793 126)⟩⟩,⟨⟨Z364,Z3826,Z7766,Z364⟩,⟨Z1356,Z4676,Z1356,Z1356⟩,⟨Z2244,Z5582,Z2244,Z2244⟩,⟨(R u126 Z3009 126),(R (R Z7121 u40 40) u104 104),(R u126 Z3009 126),(R u126 Z3009 126)⟩⟩,⟨⟨(R u15 Z631 15),(R (R Z4060 u76 76) u86 86),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z4941 u76 76) u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u126 (R u78 Z2390 78) 126),(R Z5797 u106 106),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨(R u126 Z3216 126),Z7252,(R u126 Z3216 126),(R u126 Z3216 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3464,Z7583,(R u65 Z32 65)⟩,⟨(R u84 Z951 84),Z4376,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z1912,(R Z5331 u86 86),Z1912,Z1912⟩,⟨(R Z2670 u20 20),Z6861,(R Z2670 u20 20),(R Z2670 u20 20)⟩⟩,⟨⟨(R u1 Z212 1),Z3684,Z7689,(R u1 Z212 1)⟩,⟨Z1235,Z4542,Z1235,Z1235⟩,⟨(R Z2131 u106 106),(R Z5474 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z2852 127),Z6997,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z424 1),Z3864,(R (R Z7800 u40 40) u104 104),(R u1 Z424 1)⟩,⟨Z1452,(R Z4742 u76 76),Z1452,Z1452⟩,⟨Z2260,Z5683,Z2260,Z2260⟩,⟨(R u127 Z3057 127),(R (R Z7152 u40 40) u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u78 Z708 78),(R Z4104 u76 76),(R u78 Z708 78),(R u78 Z708 78)⟩,⟨Z1761,(R Z4969 u76 76),Z1761,Z1761⟩,⟨(R u49 Z2511 49),Z5833,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3237 63),Z7282,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3521,(R (R Z7634 u28 28) u92 92),(R u65 Z65 65)⟩,⟨Z1046,Z4426,Z1046,Z1046⟩,⟨Z1944,(R Z5359 u86 86),Z1944,Z1944⟩,⟨(R u84 Z2692 84),Z6898,(R u84 Z2692 84),(R u84 Z2692 84)⟩⟩,⟨⟨Z263,Z3733,(R (R Z7717 u40 40) u104 104),Z263⟩,⟨Z1283,(R Z4594 u106 106),Z1283,Z1283⟩,⟨Z2149,Z5532,Z2149,Z2149⟩,⟨(R u88 Z2903 88),Z7024,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R Z480 u14 14),(R Z3976 u76 76),(R (R Z7824 u40 40) u104 104),(R Z480 u14 14)⟩,⟨(R Z1497 u95 95),Z4813,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2304,Z5727,Z2304,Z2304⟩,⟨Z3105,Z7173,Z3105,Z3105⟩⟩,⟨⟨(R u15 Z728 15),(R Z4274 u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1800,(R Z5003 u76 76),Z1800,Z1800⟩,⟨(R u113 Z2536 113),Z6721,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3273 63),(R (R Z7341 u28 28) u92 92),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3591,(R (R Z7651 u28 28) u92 92),(R u65 Z118 65)⟩,⟨Z1086,Z4480,Z1086,Z1086⟩,⟨Z1975,(R Z5380 u86 86),Z1975,Z1975⟩,⟨(R u113 Z2744 113),Z6927,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3765,(R (R Z7748 u40 40) u104 104),(R u15 Z305 15)⟩,⟨Z1320,Z4635,Z1320,Z1320⟩,⟨Z2217,Z5554,Z2217,Z2217⟩,⟨(R u113 Z2958 113),Z7071,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4022 u106 106),Z7845,(R u79 Z551 79)⟩,⟨Z1606,(R Z4861 u106 106),Z1606,Z1606⟩,⟨(R Z2347 u111 111),Z5758,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u127 (R u126 Z3152 126) 127),(R (R Z7229 u28 28) u92 92),(R u127 (R u126 Z3152 126) 127),(R u127 (R u126 Z3152 126) 127)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4300 u86 86),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1828,(R Z5024 u76 76),Z1828,Z1828⟩,⟨(R u113 Z2569 113),Z6777,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3325,(R (R Z7431 u28 28) u92 92),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3399,(R (R Z7473 u40 40) u104 104),(R u65 Z20 65)⟩,⟨(R Z887 u20 20),(R Z4343 u106 106),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1870 u104 104),(R Z5316 u86 86),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u113 Z2632 113),Z6834,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u84 Z179 84),Z3647,(R (R Z7676 u28 28) u92 92),(R u84 Z179 84)⟩,⟨Z1171,Z4521,Z1171,Z1171⟩,⟨Z2089,Z5423,Z2089,Z2089⟩,⟨(R u63 Z2808 63),(R (R Z6981 u28 28) u92 92),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3831,(R (R Z7776 u40 40) u104 104),(R (R Z378 u24 24) u40 40)⟩,⟨(R (R Z1364 u28 28) u31 31),Z4694,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2248,Z5599,Z2248,Z2248⟩,⟨(R u63 Z3024 63),(R (R Z7130 u40 40) u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 (R u78 Z647 78) 79),(R Z4074 u76 76),(R u79 (R u78 Z647 78) 79),(R u79 (R u78 Z647 78) 79)⟩,⟨Z1729,(R (R (R Z4945 u76 76) u86 86) u106 106),Z1729,Z1729⟩,⟨(R (R Z2476 u40 40) u47 47),Z5803,(R (R Z2476 u40 40) u47 47),(R (R Z2476 u40 40) u47 47)⟩,⟨(R u126 Z3220 126),Z7256,(R u126 Z3220 126),(R u126 Z3220 126)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3489,(R (R Z7598 u40 40) u104 104),(R u1 Z37 1)⟩,⟨(R u88 (R u84 Z997 84) 88),(R Z4394 u106 106),(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨Z1922,(R Z5335 u86 86),Z1922,Z1922⟩,⟨Z2678,(R (R Z6866 u40 40) u104 104),Z2678,Z2678⟩⟩,⟨⟨(R u65 Z226 65),Z3701,Z7694,(R u65 Z226 65)⟩,⟨Z1259,Z4554,Z1259,Z1259⟩,⟨Z2137,(R Z5490 u106 106),Z2137,Z2137⟩,⟨Z2870,Z7006,Z2870,Z2870⟩⟩,⟨⟨(R u65 Z440 65),Z3880,Z7805,(R u65 Z440 65)⟩,⟨Z1465,(R Z4748 u76 76),Z1465,Z1465⟩,⟨Z2273,Z5703,Z2273,Z2273⟩,⟨Z3068,(R (R Z7156 u40 40) u104 104),Z3068,Z3068⟩⟩,⟨⟨(R u78 Z712 78),(R Z4112 u76 76),(R u78 Z712 78),(R u78 Z712 78)⟩,⟨Z1770,(R Z4973 u76 76),Z1770,Z1770⟩,⟨(R u49 Z2524 49),(R Z5843 u106 106),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3248 127),Z7286,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3536,(R (R Z7638 u28 28) u92 92),(R u65 Z69 65)⟩,⟨Z1065,Z4440,Z1065,Z1065⟩,⟨Z1957,(R Z5365 u86 86),Z1957,Z1957⟩,⟨(R u49 Z2701 49),(R (R Z6905 u28 28) u92 92),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R Z272 u14 14),Z3741,Z7725,(R Z272 u14 14)⟩,⟨Z1288,Z4604,Z1288,Z1288⟩,⟨Z2153,Z5536,Z2153,Z2153⟩,⟨(R u49 Z2920 49),Z7030,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z485 u14 14),Z3992,(R (R Z7828 u40 40) u104 104),(R Z485 u14 14)⟩,⟨Z1505,(R Z4819 u106 106),Z1505,Z1505⟩,⟨(R Z2319 u47 47),(R Z5733 u106 106),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3114,(R (R Z7195 u40 40) u104 104),Z3114,Z3114⟩⟩,⟨⟨(R u79 Z742 79),(R Z4278 u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1811,(R Z5008 u76 76),Z1811,Z1811⟩,⟨Z2541,Z6729,Z2541,Z2541⟩,⟨(R u127 (R u126 Z3293 126) 127),(R (R Z7363 u40 40) u104 104),(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3614,(R (R Z7658 u28 28) u92 92),(R u65 Z129 65)⟩,⟨Z1096,(R Z4488 u106 106),Z1096,Z1096⟩,⟨Z1990,(R Z5388 u86 86),Z1990,Z1990⟩,⟨Z2757,Z6936,Z2757,Z2757⟩⟩,⟨⟨(R u79 Z328 79),Z3773,(R (R Z7752 u40 40) u104 104),(R u79 Z328 79)⟩,⟨Z1324,Z4644,Z1324,Z1324⟩,⟨Z2224,(R Z5559 u106 106),Z2224,Z2224⟩,⟨(R Z2986 u62 62),(R (R Z7100 u40 40) u104 104),(R Z2986 u62 62),(R Z2986 u62 62)⟩⟩,⟨⟨(R Z562 u76 76),Z4030,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R (R Z1630 u24 24) u31 31),(R Z4885 u106 106),(R (R Z1630 u24 24) u31 31),(R (R Z1630 u24 24) u31 31)⟩,⟨Z2353,(R Z5768 u106 106),Z2353,Z2353⟩,⟨(R u127 Z3163 127),(R (R Z7234 u28 28) u92 92),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 (R u78 Z788 78) 79),(R Z4308 u86 86),(R u79 (R u78 Z788 78) 79),(R u79 (R u78 Z788 78) 79)⟩,⟨Z1838,(R (R Z5029 u76 76) u106 106),Z1838,Z1838⟩,⟨(R u113 Z2573 113),(R (R Z6786 u40 40) u104 104),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3335,Z7438,Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3432,(R (R Z7567 u28 28) u92 92),(R u65 Z24 65)⟩,⟨(R u84 Z905 84),Z4350,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1894,(R (R Z5320 u86 86) u106 106),Z1894,Z1894⟩,⟨(R u113 Z2636 113),Z6843,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z194,Z3661,(R (R Z7680 u28 28) u92 92),Z194⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z4526 u106 106),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2107,Z5429,Z2107,Z2107⟩,⟨(R u63 Z2826 63),Z6987,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u88 Z391 88),Z3847,(R (R Z7780 u40 40) u104 104),(R u88 Z391 88)⟩,⟨Z1383,Z4710,Z1383,Z1383⟩,⟨Z2252,(R Z5635 u106 106),Z2252,Z2252⟩,⟨(R u63 Z3035 63),Z7134,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4084 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1736,(R (R Z4949 u76 76) u86 86),Z1736,Z1736⟩,⟨Z2493,Z5814,Z2493,Z2493⟩,⟨(R u126 Z3224 126),Z7268,(R u126 Z3224 126),(R u126 Z3224 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3496,(R (R Z7612 u40 40) u104 104),(R u1 Z41 1)⟩,⟨(R u88 (R u84 Z1009 84) 88),Z4407,(R u88 (R u84 Z1009 84) 88),(R u88 (R u84 Z1009 84) 88)⟩,⟨Z1930,(R Z5341 u86 86),Z1930,Z1930⟩,⟨(R u84 Z2683 84),Z6876,(R u84 Z2683 84),(R u84 Z2683 84)⟩⟩,⟨⟨(R u65 Z237 65),Z3708,Z7707,(R u65 Z237 65)⟩,⟨Z1265,(R Z4564 u106 106),Z1265,Z1265⟩,⟨Z2141,Z5510,Z2141,Z2141⟩,⟨(R (R Z2883 u24 24) u40 40),Z7015,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z449 65),Z3885,Z7816,(R u65 Z449 65)⟩,⟨Z1479,(R Z4788 u86 86),Z1479,Z1479⟩,⟨(R (R Z2290 u76 76) u106 106),Z5717,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z3082,Z7160,Z3082,Z3082⟩⟩,⟨⟨(R u78 Z717 78),(R Z4258 u86 86),(R u78 Z717 78),(R u78 Z717 78)⟩,⟨Z1787,(R Z4980 u76 76),Z1787,Z1787⟩,⟨(R u113 Z2528 113),(R Z5850 u106 106),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3254 127),Z7292,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3542,(R (R Z7643 u28 28) u92 92),(R u1 Z89 1)⟩,⟨(R Z1072 u86 86),Z4454,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1967,(R Z5369 u86 86),Z1967,Z1967⟩,⟨(R u49 Z2719 49),(R (R Z6910 u40 40) u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u78 Z282 78),Z3756,Z7735,(R u78 Z282 78)⟩,⟨Z1296,Z4616,Z1296,Z1296⟩,⟨Z2158,Z5540,Z2158,Z2158⟩,⟨(R u113 Z2940 113),Z7036,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z512,Z4000,(R (R Z7832 u40 40) u104 104),Z512⟩,⟨(R u126 Z1530 126),Z4827,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2329,Z5747,Z2329,Z2329⟩,⟨(R Z3121 u92 92),(R (R Z7215 u28 28) u92 92),(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4284 u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1815,(R (R Z5014 u76 76) u106 106),Z1815,Z1815⟩,⟨(R u49 Z2545 49),(R (R Z6741 u40 40) u104 104),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3297 127),(R (R Z7382 u40 40) u104 104),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨Z146,Z3618,(R (R Z7663 u28 28) u92 92),Z146⟩,⟨Z1142,Z4498,Z1142,Z1142⟩,⟨(R (R Z2002 u40 40) u47 47),(R (R Z5400 u86 86) u106 106),(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨Z2776,Z6942,Z2776,Z2776⟩⟩,⟨⟨(R u79 Z340 79),Z3797,Z7757,(R u79 Z340 79)⟩,⟨Z1334,(R Z4657 u106 106),Z1334,Z1334⟩,⟨Z2235,(R Z5567 u106 106),Z2235,Z2235⟩,⟨(R Z2990 u62 62),(R (R Z7108 u28 28) u92 92),(R Z2990 u62 62),(R Z2990 u62 62)⟩⟩,⟨⟨Z580,Z4035,Z580,Z580⟩,⟨(R (R Z1655 u92 92) u95 95),Z4891,(R (R Z1655 u92 92) u95 95),(R (R Z1655 u92 92) u95 95)⟩,⟨Z2376,Z5775,Z2376,Z2376⟩,⟨(R u126 Z3208 126),(R (R Z7241 u40 40) u104 104),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z811,Z4320,Z811,Z811⟩,⟨Z1848,(R (R Z5038 u76 76) u106 106),Z1848,Z1848⟩,⟨(R u113 Z2577 113),(R (R Z6806 u28 28) u92 92),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3353,(R (R Z7446 u40 40) u104 104),Z3353,Z3353⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3376,(R (R Z7461 u40 40) u104 104),(R u1 Z6 1)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4332,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1860,(R Z5045 u76 76),Z1860,Z1860⟩,⟨(R u49 Z2598 49),(R (R (R (R Z6822 u28 28) u40 40) u92 92) u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R Z164 u20 20),Z3635,(R (R (R (R Z7669 u28 28) u40 40) u92 92) u104 104),(R Z164 u20 20)⟩,⟨(R u88 Z1156 88),Z4508,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R (R Z2025 u104 104) u111 111),(R Z5409 u86 86),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨Z2782,(R (R Z6972 u28 28) u92 92),Z2782,Z2782⟩⟩,⟨⟨Z349,Z3814,Z7762,Z349⟩,⟨Z1339,(R Z4664 u106 106),Z1339,Z1339⟩,⟨(R Z2241 u111 111),Z5577,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u126 Z3002 126),(R (R Z7115 u28 28) u92 92),(R u126 Z3002 126),(R u126 Z3002 126)⟩⟩,⟨⟨(R Z591 u28 28),(R (R Z4057 u76 76) u86 86),(R Z591 u28 28),(R Z591 u28 28)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z4938 u76 76) u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u126 (R u78 Z2384 78) 126),Z5792,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨(R u126 Z3213 126),Z7249,(R u126 Z3213 126),(R u126 Z3213 126)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3460,(R (R Z7576 u28 28) u92 92),(R u65 Z29 65)⟩,⟨(R u84 Z948 84),Z4360,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1905,(R Z5328 u86 86),Z1905,Z1905⟩,⟨Z2658,Z6854,Z2658,Z2658⟩⟩,⟨⟨(R u1 Z206 1),Z3680,(R (R Z7685 u28 28) u92 92),(R u1 Z206 1)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z4536,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2125,Z5464,Z2125,Z2125⟩,⟨(R u127 Z2847 127),(R (R Z6994 u40 40) u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z411 1),Z3860,(R (R Z7797 u40 40) u104 104),(R u1 Z411 1)⟩,⟨(R (R Z1392 u92 92) u95 95),(R Z4738 u76 76),(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨Z2257,Z5663,Z2257,Z2257⟩,⟨(R u127 Z3050 127),Z7147,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u78 Z704 78),(R (R Z4096 u76 76) u106 106),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1757,(R Z4964 u76 76),Z1757,Z1757⟩,⟨(R (R Z2505 u104 104) u111 111),Z5824,(R (R Z2505 u104 104) u111 111),(R (R Z2505 u104 104) u111 111)⟩,⟨(R u126 Z3229 126),(R (R Z7276 u40 40) u104 104),(R u126 Z3229 126),(R u126 Z3229 126)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3506,Z7623,(R u65 Z62 65)⟩,⟨Z1025,Z4416,Z1025,Z1025⟩,⟨Z1941,(R Z5352 u86 86),Z1941,Z1941⟩,⟨(R u84 Z2689 84),Z6893,(R u84 Z2689 84),(R u84 Z2689 84)⟩⟩,⟨⟨Z250,Z3721,(R (R Z7714 u40 40) u104 104),Z250⟩,⟨Z1274,Z4580,Z1274,Z1274⟩,⟨Z2146,(R Z5525 u106 106),Z2146,Z2146⟩,⟨(R u88 Z2892 88),(R (R Z7020 u40 40) u104 104),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨Z463,Z3950,(R (R Z7821 u40 40) u104 104),Z463⟩,⟨(R Z1494 u95 95),(R Z4795 u86 86),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨Z2295,Z5723,Z2295,Z2295⟩,⟨(R Z3096 u28 28),Z7166,(R Z3096 u28 28),(R Z3096 u28 28)⟩⟩,⟨⟨(R u78 Z722 78),(R Z4268 u86 86),(R u78 Z722 78),(R u78 Z722 78)⟩,⟨Z1797,(R Z4998 u76 76),Z1797,Z1797⟩,⟨(R u113 Z2533 113),Z6713,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3270 63),(R (R Z7333 u28 28) u92 92),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3575,(R (R Z7648 u28 28) u92 92),(R u1 Z104 1)⟩,⟨Z1083,Z4474,Z1083,Z1083⟩,⟨(R Z1972 u104 104),(R Z5376 u86 86),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u113 Z2738 113),Z6917,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R Z296 u86 86),Z3762,Z7744,(R Z296 u86 86)⟩,⟨Z1307,Z4632,Z1307,Z1307⟩,⟨Z2197,Z5549,Z2197,Z2197⟩,⟨(R u113 Z2953 113),Z7048,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z524 15),Z4016,Z7839,(R u15 Z524 15)⟩,⟨(R u126 Z1539 126),Z4855,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R Z2343 u111 111),Z5755,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨(R u63 Z3139 63),Z7226,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u15 Z764 15),(R Z4294 u86 86),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1822,(R Z5021 u76 76),Z1822,Z1822⟩,⟨(R u49 Z2550 49),(R (R Z6757 u40 40) u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3319,(R (R Z7426 u28 28) u92 92),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3394,(R (R Z7470 u40 40) u104 104),(R u1 Z12 1)⟩,⟨Z864,Z4340,Z864,Z864⟩,⟨(R Z1867 u104 104),(R Z5052 u76 76),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u113 Z2622 113),(R (R Z6828 u28 28) u92 92),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u84 Z173 84),Z3642,(R (R Z7673 u28 28) u92 92),(R u84 Z173 84)⟩,⟨(R u88 Z1162 88),Z4518,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2083,Z5420,Z2083,Z2083⟩,⟨(R u126 Z2796 126),(R (R Z6978 u28 28) u92 92),(R u126 Z2796 126),(R u126 Z2796 126)⟩⟩,⟨⟨(R Z374 u24 24),Z3828,Z7767,(R Z374 u24 24)⟩,⟨Z1361,Z4680,Z1361,Z1361⟩,⟨Z2245,Z5584,Z2245,Z2245⟩,⟨(R Z3015 u106 106),Z7123,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4062 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z4942 u76 76) u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u126 (R u78 Z2394 78) 126),(R Z5798 u106 106),(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨(R u126 Z3217 126),Z7253,(R u126 Z3217 126),(R u126 Z3217 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3465,Z7587,(R u65 Z34 65)⟩,⟨(R u84 Z952 84),Z4378,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1918,(R Z5332 u86 86),Z1918,Z1918⟩,⟨(R Z2671 u20 20),(R (R Z6863 u40 40) u104 104),(R Z2671 u20 20),(R Z2671 u20 20)⟩⟩,⟨⟨(R u1 Z213 1),Z3686,(R (R Z7690 u40 40) u104 104),(R u1 Z213 1)⟩,⟨Z1236,Z4544,Z1236,Z1236⟩,⟨(R Z2133 u106 106),(R Z5481 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2855,Z6999,Z2855,Z2855⟩⟩,⟨⟨(R u1 Z426 1),Z3866,(R (R Z7801 u40 40) u104 104),(R u1 Z426 1)⟩,⟨Z1453,(R (R Z4744 u76 76) u106 106),Z1453,Z1453⟩,⟨Z2261,(R Z5689 u106 106),Z2261,Z2261⟩,⟨(R u127 Z3061 127),(R (R Z7153 u40 40) u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u78 Z709 78),(R Z4105 u76 76),(R u78 Z709 78),(R u78 Z709 78)⟩,⟨(R Z1762 u106 106),(R Z4970 u76 76),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2514 49),(R Z5839 u106 106),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3238 63),Z7283,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3524,(R (R Z7635 u28 28) u92 92),(R u65 Z66 65)⟩,⟨Z1048,Z4428,Z1048,Z1048⟩,⟨(R Z1948 u40 40),(R Z5360 u86 86),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u84 Z2693 84),Z6899,(R u84 Z2693 84),(R u84 Z2693 84)⟩⟩,⟨⟨(R Z269 u14 14),Z3735,Z7718,(R Z269 u14 14)⟩,⟨Z1285,(R Z4596 u106 106),Z1285,Z1285⟩,⟨Z2150,Z5533,Z2150,Z2150⟩,⟨(R Z2906 u104 104),Z7026,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R Z482 u14 14),(R Z3986 u86 86),(R (R Z7825 u40 40) u104 104),(R Z482 u14 14)⟩,⟨Z1500,Z4815,Z1500,Z1500⟩,⟨Z2313,Z5728,Z2313,Z2313⟩,⟨Z3108,(R (R Z7181 u40 40) u104 104),Z3108,Z3108⟩⟩,⟨⟨(R u15 Z732 15),(R Z4275 u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1808,(R Z5004 u76 76),Z1808,Z1808⟩,⟨(R u113 Z2537 113),(R (R Z6724 u40 40) u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3274 63),(R (R Z7346 u40 40) u104 104),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3598,(R (R (R (R Z7653 u28 28) u40 40) u92 92) u104 104),(R u65 Z126 65)⟩,⟨Z1093,Z4482,Z1093,Z1093⟩,⟨(R Z1976 u104 104),(R (R Z5383 u86 86) u106 106),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u113 Z2745 113),Z6933,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3767,(R (R Z7749 u40 40) u104 104),(R u15 Z308 15)⟩,⟨Z1321,Z4636,Z1321,Z1321⟩,⟨Z2218,Z5555,Z2218,Z2218⟩,⟨Z2961,(R (R Z7075 u40 40) u104 104),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z555 79),(R Z4024 u106 106),Z7846,(R u79 Z555 79)⟩,⟨(R (R (R Z1627 u24 24) u28 28) u31 31),Z4866,(R (R (R Z1627 u24 24) u28 28) u31 31),(R (R (R Z1627 u24 24) u28 28) u31 31)⟩,⟨Z2348,Z5759,Z2348,Z2348⟩,⟨(R u127 (R u126 Z3153 126) 127),(R (R (R (R Z7231 u28 28) u40 40) u92 92) u104 104),(R u127 (R u126 Z3153 126) 127),(R u127 (R u126 Z3153 126) 127)⟩⟩,⟨⟨(R u15 Z768 15),(R Z4302 u86 86),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1832,(R Z5025 u76 76),Z1832,Z1832⟩,⟨(R u113 Z2570 113),(R (R Z6781 u28 28) u92 92),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3326,(R (R Z7432 u28 28) u92 92),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3417,Z7479,(R u65 Z21 65)⟩,⟨(R Z888 u20 20),(R Z4344 u106 106),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1871,(R Z5317 u86 86),Z1871,Z1871⟩,⟨(R u113 Z2633 113),Z6836,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3649,(R (R Z7677 u28 28) u92 92),(R u84 Z183 84)⟩,⟨(R Z1181 u95 95),Z4522,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2090,(R Z5424 u106 106),Z2090,Z2090⟩,⟨(R u63 Z2811 63),Z6982,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3832,(R (R Z7777 u40 40) u104 104),(R (R Z379 u24 24) u40 40)⟩,⟨(R (R Z1366 u28 28) u31 31),Z4696,(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨Z2249,Z5611,Z2249,Z2249⟩,⟨(R u63 Z3025 63),Z7131,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 (R u78 Z648 78) 79),(R Z4076 u76 76),(R u79 (R u78 Z648 78) 79),(R u79 (R u78 Z648 78) 79)⟩,⟨Z1730,(R (R Z4946 u76 76) u86 86),Z1730,Z1730⟩,⟨(R Z2477 u47 47),Z5805,(R Z2477 u47 47),(R Z2477 u47 47)⟩,⟨(R u126 Z3221 126),(R (R Z7258 u40 40) u104 104),(R u126 Z3221 126),(R u126 Z3221 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3491,Z7604,(R u1 Z38 1)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R Z4396 u106 106),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z1923,(R Z5336 u86 86),Z1923,Z1923⟩,⟨(R u84 Z2680 84),(R (R Z6867 u40 40) u104 104),(R u84 Z2680 84),(R u84 Z2680 84)⟩⟩,⟨⟨(R u65 Z227 65),Z3703,Z7695,(R u65 Z227 65)⟩,⟨Z1260,Z4558,Z1260,Z1260⟩,⟨Z2138,(R Z5491 u106 106),Z2138,Z2138⟩,⟨(R Z2880 u40 40),(R (R Z7009 u40 40) u104 104),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u65 Z441 65),Z3881,Z7810,(R u65 Z441 65)⟩,⟨(R Z1470 u31 31),(R Z4749 u76 76),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2274,Z5708,Z2274,Z2274⟩,⟨Z3071,(R (R Z7157 u40 40) u104 104),Z3071,Z3071⟩⟩,⟨⟨(R u78 Z714 78),(R Z4116 u76 76),(R u78 Z714 78),(R u78 Z714 78)⟩,⟨Z1782,(R Z4975 u76 76),Z1782,Z1782⟩,⟨(R u113 Z2525 113),(R Z5845 u106 106),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3249 127),Z7288,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3538,(R (R Z7639 u28 28) u92 92),(R u65 Z70 65)⟩,⟨Z1069,(R Z4442 u106 106),Z1069,Z1069⟩,⟨Z1958,(R (R Z5366 u86 86) u106 106),Z1958,Z1958⟩,⟨(R u49 Z2705 49),Z6906,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R Z273 u14 14),Z3745,Z7730,(R Z273 u14 14)⟩,⟨Z1293,Z4606,Z1293,Z1293⟩,⟨Z2154,Z5537,Z2154,Z2154⟩,⟨(R u49 Z2921 49),Z7032,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u78 Z491 78),Z3994,(R (R Z7829 u40 40) u104 104),(R u78 Z491 78)⟩,⟨Z1511,Z4820,Z1511,Z1511⟩,⟨Z2326,(R Z5734 u106 106),Z2326,Z2326⟩,⟨Z3118,Z7197,Z3118,Z3118⟩⟩,⟨⟨(R u79 Z743 79),(R Z4279 u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1812,(R Z5009 u76 76),Z1812,Z1812⟩,⟨(R u49 Z2542 49),Z6731,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 (R u126 Z3294 126) 127),Z7366,(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3615,(R (R Z7659 u28 28) u92 92),(R u65 Z130 65)⟩,⟨(R Z1100 u24 24),Z4490,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R (R Z1998 u40 40) u47 47),(R (R Z5390 u86 86) u106 106),(R (R Z1998 u40 40) u47 47),(R (R Z1998 u40 40) u47 47)⟩,⟨Z2769,Z6938,Z2769,Z2769⟩⟩,⟨⟨(R u79 Z331 79),Z3774,(R (R Z7753 u40 40) u104 104),(R u79 Z331 79)⟩,⟨Z1331,(R Z4652 u106 106),Z1331,Z1331⟩,⟨Z2225,Z5562,Z2225,Z2225⟩,⟨(R Z2987 u62 62),Z7102,(R Z2987 u62 62),(R Z2987 u62 62)⟩⟩,⟨⟨Z567,Z4032,Z567,Z567⟩,⟨(R (R (R Z1631 u24 24) u28 28) u31 31),(R Z4886 u106 106),(R (R (R Z1631 u24 24) u28 28) u31 31),(R (R (R Z1631 u24 24) u28 28) u31 31)⟩,⟨Z2359,(R Z5770 u106 106),Z2359,Z2359⟩,⟨(R u127 Z3164 127),(R (R Z7235 u28 28) u92 92),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z792 79),Z4314,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1843 u40 40),(R Z5032 u76 76),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u113 Z2574 113),Z6788,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3341,Z7439,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3434,(R (R Z7568 u28 28) u92 92),(R u65 Z25 65)⟩,⟨(R Z915 u86 86),Z4352,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1896,(R Z5321 u86 86),Z1896,Z1896⟩,⟨Z2645,Z6845,Z2645,Z2645⟩⟩,⟨⟨(R u1 Z195 1),Z3663,(R (R Z7681 u28 28) u92 92),(R u1 Z195 1)⟩,⟨(R u88 Z1217 88),(R Z4528 u106 106),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2108,(R Z5436 u106 106),Z2108,Z2108⟩,⟨(R u127 Z2834 127),Z6988,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u88 Z393 88),Z3848,(R (R Z7781 u40 40) u104 104),(R u88 Z393 88)⟩,⟨Z1387,Z4712,Z1387,Z1387⟩,⟨Z2253,Z5654,Z2253,Z2253⟩,⟨(R u63 Z3036 63),Z7135,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4086 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1737,(R (R Z4950 u76 76) u86 86),Z1737,Z1737⟩,⟨(R (R Z2501 u104 104) u111 111),(R Z5817 u106 106),(R (R Z2501 u104 104) u111 111),(R (R Z2501 u104 104) u111 111)⟩,⟨(R u126 Z3225 126),(R (R Z7272 u40 40) u104 104),(R u126 Z3225 126),(R u126 Z3225 126)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3498,(R (R Z7613 u40 40) u104 104),(R u1 Z42 1)⟩,⟨(R u84 Z1012 84),Z4408,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1931,(R Z5342 u86 86),Z1931,Z1931⟩,⟨Z2684,Z6881,Z2684,Z2684⟩⟩,⟨⟨(R u65 Z238 65),Z3710,Z7708,(R u65 Z238 65)⟩,⟨Z1267,Z4568,Z1267,Z1267⟩,⟨Z2142,Z5511,Z2142,Z2142⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z7016 u40 40) u104 104),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z450 65),Z3886,Z7817,(R u65 Z450 65)⟩,⟨Z1480,(R Z4789 u86 86),Z1480,Z1480⟩,⟨(R (R Z2291 u76 76) u106 106),(R Z5718 u106 106),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨Z3085,Z7161,Z3085,Z3085⟩⟩,⟨⟨(R u78 Z718 78),(R Z4259 u86 86),(R u78 Z718 78),(R u78 Z718 78)⟩,⟨Z1788,(R Z4981 u76 76),Z1788,Z1788⟩,⟨(R u113 Z2529 113),Z5857,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3257 127),(R (R Z7295 u28 28) u92 92),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3553,(R (R Z7644 u28 28) u92 92),(R u1 Z90 1)⟩,⟨(R Z1074 u86 86),Z4456,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1968,(R Z5370 u86 86),Z1968,Z1968⟩,⟨(R u113 Z2727 113),Z6912,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u78 Z284 78),Z3758,Z7736,(R u78 Z284 78)⟩,⟨Z1297,(R Z4622 u106 106),Z1297,Z1297⟩,⟨Z2159,Z5542,Z2159,Z2159⟩,⟨(R u113 Z2943 113),Z7040,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z513 15),Z4002,Z7833,(R u15 Z513 15)⟩,⟨(R u78 Z1532 78),Z4834,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2330,Z5748,Z2330,Z2330⟩,⟨(R Z3122 u92 92),Z7216,(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4286 u86 86) u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1817,(R Z5015 u76 76),Z1817,Z1817⟩,⟨(R u49 Z2546 49),Z6743,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3298 127),(R (R Z7411 u28 28) u92 92),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨Z152,Z3619,(R (R Z7665 u28 28) u92 92),Z152⟩,⟨(R (R Z1151 u24 24) u31 31),Z4500,(R (R Z1151 u24 24) u31 31),(R (R Z1151 u24 24) u31 31)⟩,⟨Z2015,(R (R Z5401 u86 86) u106 106),Z2015,Z2015⟩,⟨(R Z2777 u62 62),Z6944,(R Z2777 u62 62),(R Z2777 u62 62)⟩⟩,⟨⟨(R u79 Z341 79),Z3799,Z7758,(R u79 Z341 79)⟩,⟨(R Z1335 u92 92),(R Z4658 u106 106),(R Z1335 u92 92),(R Z1335 u92 92)⟩,⟨(R Z2236 u111 111),(R Z5568 u106 106),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R Z2991 u62 62),(R (R (R (R Z7111 u28 28) u40 40) u92 92) u104 104),(R Z2991 u62 62),(R Z2991 u62 62)⟩⟩,⟨⟨Z587,Z4036,Z587,Z587⟩,⟨Z1659,Z4898,Z1659,Z1659⟩,⟨(R u126 Z2377 126),Z5777,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R u126 Z3209 126),Z7243,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4322,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1852,(R (R Z5039 u76 76) u106 106),Z1852,Z1852⟩,⟨Z2593,(R (R Z6811 u40 40) u104 104),Z2593,Z2593⟩,⟨Z3357,Z7450,Z3357,Z3357⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37195 ok37195)
