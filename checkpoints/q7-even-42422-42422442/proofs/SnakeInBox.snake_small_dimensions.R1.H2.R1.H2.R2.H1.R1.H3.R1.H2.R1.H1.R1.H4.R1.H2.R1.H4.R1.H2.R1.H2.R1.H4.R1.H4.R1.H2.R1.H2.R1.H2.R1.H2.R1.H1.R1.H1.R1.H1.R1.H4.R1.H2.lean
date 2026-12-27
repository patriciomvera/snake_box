import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1
import Mathlib
namespace Q7.Orbit003356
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
def fstPort (b : Bool) : Nat := if b then 0 else 28
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [12,60]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [20,24,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [36,40,45,46]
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

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,28,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  have dl := demand w (common b ++ exclL b) (fstPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have dr := demand w (common b ++ exclR b) (sndPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at dl dr bound
  exact ⟨eight,by omega,by omega,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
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

end Q7.Orbit003356
namespace Cert003356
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
end Cert003356
namespace Cert003356
open Q7.Orbit003356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,28,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,31,35,37,38,41,42,47,55,59,61,62]
  else [3,5,6,9,10,15,17,18,23,27,33,34,39,43,51,53,54,57,58,63]
def which (s t x : Nat) := if x < 32 then s else t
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
end Cert003356
namespace Q7.Orbit003356
open Cert003356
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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 28 44 48 = [0,0,3,3,5,6] := by decide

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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,28,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit003356
open Q7.Orbit003356 Cert003356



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
private def s28875 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309863) (lf 57349) (lf 57349)) (node (lf 84122707067016) (lf 92368640737296) (lf 84122707067016) (lf 84122707067016)) (node (lf 1548461) (lf 819754092523339828) (lf 1548461) (lf 1548461)) (node (lf 12986944728738600517712) (lf 130856380121176) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 1122313) (lf 3309929) (lf 1122313) (lf 1122313)) (node (lf 30239724216359) (lf 7527082313574408159256) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729796874309) (lf 1269883) (lf 57729796874309) (lf 57729796874309)) (lf 15638257831)) (node (node (lf 95118293049477) (lf 89620801388574) (lf 95118293049477) (lf 95118293049477)) (node (lf 12684992653) (lf 819740898383806492) (lf 12684992653) (lf 12684992653)) (node (lf 130855441318030) (lf 135249057988616) (lf 130855441318030) (lf 130855441318030)) (lf 1648378493627318318)) (node (node (lf 46731190509573) (lf 123156241842240) (lf 46731190509573) (lf 46731190509573)) (node (lf 1098981675319459988) (lf 810740296198815784) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 53332287332425) (lf 91269397528596) (lf 53332287332425) (lf 53332287332425)) (lf 17248919741))) (node (node (node (lf 1335435) (lf 3506497) (lf 1335435) (lf 1335435)) (node (lf 10478164980977407000588) (lf 98965710602256) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 614467) (lf 123157382692916) (lf 614467) (lf 614467)) (node (lf 106994141370981130044981282) (lf 17181884534) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 92918464454789) (lf 3449251) (lf 92918464454789) (lf 92918464454789)) (node (lf 2751782949) (lf 7896125281440327368728) (lf 2751782949) (lf 2751782949)) (node (lf 128107668906181) (lf 11007123492) (lf 128107668906181) (lf 128107668906181)) (lf 132506789388457)) (node (node (lf 25840603750407) (lf 92369916002344) (lf 25840603750407) (lf 25840603750407)) (node (lf 16040583343) (lf 123155772080156) (lf 16040583343) (lf 16040583343)) (node (lf 5839167571) (lf 891787498379329544) (lf 5839167571) (lf 5839167571)) (lf 1657386792662138960)) (node (node (lf 810733705035423876) (lf 117653516222499) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 9076653868811560468630) (lf 109962437656616) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123159866572952) (lf 108861718052886) (lf 123159866572952) (lf 123159866572952)) (lf 3293443))) (node (node (node (lf 10000343173) (lf 3293515) (lf 10000343173) (lf 10000343173)) (node (lf 86441664369572064459407374) (lf 963849490866536464) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1026932878649893058) (lf 13422362688) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1876069) (lf 972885277557784644) (lf 1876069) (lf 1876069))) (node (node (lf 1006739467) (lf 13087408144) (lf 1006739467) (lf 1006739467)) (node (lf 15637749925) (lf 6346436651858344083484) (lf 15637749925) (lf 15637749925)) (node (lf 1925323) (lf 16509788278) (lf 1925323) (lf 1925323)) (lf 16040943787)) (node (node (lf 11745353871) (lf 1008913530458210348) (lf 11745353871) (lf 11745353871)) (node (lf 16174620817) (lf 783713202218582046) (lf 16174620817) (lf 16174620817)) (node (lf 48934106587207) (lf 7969660049559096819724) (lf 48934106587207) (lf 48934106587207)) (lf 16443662515)) (node (node (lf 118208171548823) (lf 6198790635077291409424) (lf 118208171548823) (lf 118208171548823)) (node (lf 532521) (lf 100067101294636) (lf 532521) (lf 532521)) (node (lf 1827019) (lf 107763280150566) (lf 1827019) (lf 1827019)) (lf 3244303))) (node (node (node (lf 2617368583) (lf 3424599) (lf 2617368583) (lf 2617368583)) (node (lf 29140078338053) (lf 7379454317788934766616) (lf 29140078338053) (lf 29140078338053)) (node (lf 15503909063) (lf 13422461000) (lf 15503909063) (lf 15503909063)) (node (lf 15906676901) (lf 1044953867785797712) (lf 15906676901) (lf 15906676901))) (node (node (lf 42333143932933) (lf 810737553593761820) (lf 42333143932933) (lf 42333143932933)) (node (lf 24741897609229) (lf 8855211860285916020764) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306960629957) (lf 81372987424776) (lf 130306960629957) (lf 130306960629957)) (lf 15906726061)) (node (node (lf 1204243) (lf 11678277678) (lf 1204243) (lf 1204243)) (node (lf 29140480991253) (lf 109961766567966) (lf 29140480991253) (lf 29140480991253)) (node (lf 118211661586583) (lf 1098955282677628940) (lf 118211661586583) (lf 118211661586583)) (lf 135805928259798)) (node (node (lf 1253401) (lf 702640712344371216) (lf 1253401) (lf 1253401)) (node (lf 1564843) (lf 7896026214343152943150) (lf 1564843) (lf 1564843)) (node (lf 1810637) (lf 17181474884) (lf 1810637) (lf 1810637)) (lf 3522845)))) (node (node (node (node (lf 548871) (lf 3457325) (lf 548871) (lf 548871)) (node (lf 118757524684936) (lf 7527046280379342618640) (lf 118757524684936) (lf 118757524684936)) (node (lf 4362592303) (lf 918833285130879028) (lf 4362592303) (lf 4362592303)) (node (lf 1585320401323098192) (lf 129757942218856) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 79791760533807327459983364) (lf 3195245) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 88859811120685952352403462) (lf 100065759117336) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729259970569) (lf 882790748243132424) (lf 57729259970569) (lf 57729259970569)) (lf 16577781959)) (node (node (lf 6346382602072256233604) (lf 89620801552414) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1433647) (lf 10469507100) (lf 1433647) (lf 1433647)) (node (lf 53331750395977) (lf 8560027915313891016712) (lf 53331750395977) (lf 53331750395977)) (lf 132507192058031)) (node (node (lf 86321931657363) (lf 548928) (lf 86321931657363) (lf 86321931657363)) (node (lf 3691307031) (lf 7379517376979811090472) (lf 3691307031) (lf 3691307031)) (node (lf 5973385241) (lf 118757188632596) (lf 5973385241) (lf 5973385241)) (lf 140753864851644))) (node (node (node (lf 1089541) (lf 3195205) (lf 1089541) (lf 1089541)) (node (lf 103914386137229) (lf 100065222246416) (lf 103914386137229) (lf 103914386137229)) (node (lf 1663171) (lf 12214337590) (lf 1663171) (lf 1663171)) (node (lf 1876163) (lf 8560262117887677497380) (lf 1876163) (lf 1876163))) (node (node (lf 110512261111941) (lf 3383707) (lf 110512261111941) (lf 110512261111941)) (node (lf 7046766631) (lf 10201235480) (lf 7046766631) (lf 7046766631)) (node (lf 1044953874296258756) (lf 13288562758) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 1080992019110461608)) (node (node (lf 9731956875) (lf 1008898686447255592) (lf 9731956875) (lf 9731956875)) (node (lf 131403384938639) (lf 756691603112132638) (lf 131403384938639) (lf 131403384938639)) (node (lf 16309182611) (lf 1153030365385375752) (lf 16309182611) (lf 16309182611)) (lf 16175194349)) (node (node (lf 47832447000599) (lf 1335380) (lf 47832447000599) (lf 47832447000599)) (node (lf 450613) (lf 123156577386536) (lf 450613) (lf 450613)) (node (lf 1007709) (lf 17181098006) (lf 1007709) (lf 1007709)) (lf 3482023))) (node (node (node (lf 11074117765) (lf 3490125) (lf 11074117765) (lf 11074117765)) (node (lf 999903581552459926) (lf 117657408552976) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1026932878448541828) (lf 13690830912) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7047258149) (lf 140750642348100) (lf 7047258149) (lf 7047258149))) (node (node (lf 11476770955) (lf 819744752580083736) (lf 11476770955) (lf 11476770955)) (node (lf 1400875) (lf 756690503600504860) (lf 1400875) (lf 1400875)) (node (lf 42336231399437) (lf 747687708499165220) (lf 42336231399437) (lf 42336231399437)) (lf 62129722712141)) (node (node (lf 44531361898509) (lf 11543273516) (lf 44531361898509) (lf 44531361898509)) (node (lf 131953073651856) (lf 810734798640676894) (lf 131953073651856) (lf 131953073651856)) (node (lf 65426781003847) (lf 107761535320076) (lf 65426781003847) (lf 65426781003847)) (lf 2007157)) (node (node (lf 100615985488019) (lf 7379382255796850196496) (lf 100615985488019) (lf 100615985488019)) (node (lf 499763) (lf 7527172396562072010796) (lf 499763) (lf 499763)) (node (lf 1663131) (lf 127554489745446) (lf 1663131) (lf 1663131)) (lf 3490067))) (node (node (node (lf 4765048839) (lf 3318163) (lf 4765048839) (lf 4765048839)) (node (lf 88255274414891845003001860) (lf 6420241640352802766872) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1646665) (lf 131954818023496) (lf 1646665) (lf 1646665)) (node (lf 1892455) (lf 1108013059601662032) (lf 1892455) (lf 1892455))) (node (node (lf 86321394720907) (lf 918841536836894748) (lf 86321394720907) (lf 86321394720907)) (node (lf 59926403915789) (lf 7527055294175667142684) (lf 59926403915789) (lf 59926403915789)) (node (lf 990904631520952460) (lf 8559955857719852957704) (lf 990904631520952460) (lf 990904631520952460)) (lf 16175177933)) (node (node (lf 10134659219) (lf 98966985932852) (lf 10134659219) (lf 10134659219)) (node (lf 64324987297813) (lf 112160789856286) (lf 64324987297813) (lf 64324987297813)) (node (lf 9076770979996205891734) (lf 91268994875406) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 7986913385)) (node (node (lf 1677910025) (lf 711647910256951312) (lf 1677910025) (lf 1677910025)) (node (lf 1400987) (lf 1008901980485582894) (lf 1400987) (lf 1400987)) (node (lf 6510338135) (lf 130855172161606) (lf 6510338135) (lf 6510338135)) (lf 3473695)))) (node (node (node (node (lf 1204357) (lf 3359035) (lf 1204357) (lf 1204357)) (node (lf 253979) (lf 7379481334988652527632) (lf 253979) (lf 253979)) (node (lf 4228243487) (lf 900818887158333492) (lf 4228243487) (lf 4228243487)) (node (lf 1153045214564942040) (lf 130857722298476) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 79791760605869320014209028) (lf 3244399) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 100617059360903) (lf 1008889885857677336) (lf 100617059360903) (lf 100617059360903)) (node (lf 57730333745161) (lf 9395462156) (lf 57730333745161) (lf 57730333745161)) (lf 1908841)) (node (node (lf 7527046286980775231620) (lf 10940039198) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11142328850567594852366) (lf 918820091528314908) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 53331750395921) (lf 7969741112153366380552) (lf 53331750395921) (lf 53331750395921)) (lf 1080995317913796782)) (node (node (lf 99516339658901) (lf 13423370312) (lf 99516339658901) (lf 99516339658901)) (node (lf 100617327796375) (lf 92364614402088) (lf 100617327796375) (lf 100617327796375)) (node (lf 5973286937) (lf 135249863294996) (lf 5973286937) (lf 5973286937)) (lf 17248952545))) (node (node (node (lf 4630585349) (lf 3162439) (lf 4630585349) (lf 4630585349)) (node (lf 990895282651873428) (lf 9664200720) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 46734412128261) (lf 12214501430) (lf 46734412128261) (lf 46734412128261)) (node (lf 1892547) (lf 8560262118987189125158) (lf 1892547) (lf 1892547))) (node (node (lf 110512261243017) (lf 819734300642795536) (lf 110512261243017) (lf 110512261243017)) (node (lf 57727112224777) (lf 6346391615862070296604) (lf 57727112224777) (lf 57727112224777)) (node (lf 1044953874296258696) (lf 15570264168) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 1080992018976014504)) (node (node (lf 10671497359) (lf 783720904101576748) (lf 10671497359) (lf 10671497359)) (node (lf 11745468561) (lf 7379472335485979164702) (lf 11745468561) (lf 11745468561)) (node (lf 64327135043605) (lf 1107960283043332104) (lf 64327135043605) (lf 64327135043605)) (lf 141303419347177)) (node (node (lf 84023517546408279848181778) (lf 14362001475) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 450601) (lf 95669054717996) (lf 450601) (lf 450601)) (node (lf 778267) (lf 108862657576996) (lf 778267) (lf 778267)) (lf 3211529))) (node (node (node (lf 13221798021) (lf 3375445) (lf 13221798021) (lf 13221798021)) (node (lf 303139) (lf 7379400274593406222360) (lf 303139) (lf 303139)) (node (lf 12027736542807803314182) (lf 14362001472) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7852564517) (lf 9076843027138708570180) (lf 7852564517) (lf 7852564517))) (node (node (lf 7453250302387237781643) (lf 10200834072) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11745468587) (lf 8855193845887406506012) (lf 11745468587) (lf 11745468587)) (node (lf 59928551661581) (lf 107762542051396) (lf 59928551661581) (lf 59928551661581)) (lf 13429734148749317144652)) (node (node (lf 1225023080250851340) (lf 95668450885678) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 12282405043) (lf 100066161770526) (lf 12282405043) (lf 12282405043)) (node (lf 103367511432038939215151126) (lf 127552744914956) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 16443662517)) (node (node (lf 118208171532423) (lf 83572547584016) (lf 118208171532423) (lf 118208171532423)) (node (lf 1007679) (lf 112161729380396) (lf 1007679) (lf 1007679)) (node (lf 6510321741) (lf 17181229094) (lf 6510321741) (lf 6510321741)) (lf 3211543))) (node (node (node (lf 13355786375) (lf 3473761) (lf 13355786375) (lf 13355786375)) (node (lf 125906229502117) (lf 783709902341521432) (lf 125906229502117) (lf 125906229502117)) (node (lf 40136939708425) (lf 123158993305676) (lf 40136939708425) (lf 40136939708425)) (lf 7449927751)) (node (node (lf 112710479093899) (lf 10940022812) (lf 112710479093899) (lf 112710479093899)) (node (lf 11068532865973856059404) (lf 95667980976156) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1062970472097415308) (lf 90169080578056) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 15906676909)) (node (node (lf 7748434236364146507923) (lf 12080144436) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702859460773) (lf 123155906297886) (lf 134702859460773) (lf 134702859460773)) (node (lf 53332287348821) (lf 118756785979406) (lf 53332287348821) (lf 53332287348821)) (lf 7852597337)) (node (node (lf 48929945329673) (lf 8264852992934283558928) (lf 48929945329673) (lf 48929945329673)) (node (lf 4362575901) (lf 918829987132964910) (lf 4362575901) (lf 4362575901)) (node (lf 1843423) (lf 15570108496) (lf 1843423) (lf 1843423)) (lf 3227941)))) (node (node (node (node (lf 1204359) (lf 3350935) (lf 1204359) (lf 1204359)) (node (lf 1269907) (lf 95667175669776) (lf 1269907) (lf 1269907)) (node (lf 105015575691422) (lf 112162266251316) (lf 105015575691422) (lf 105015575691422)) (node (lf 843877) (lf 135255903092846) (lf 843877) (lf 843877))) (node (node (lf 92919001325703) (lf 3277173) (lf 92919001325703) (lf 92919001325703)) (node (lf 8486285992611741450374) (lf 7896107267041817853976) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 110514274869385) (lf 882790748511567884) (lf 110514274869385) (lf 110514274869385)) (lf 7584161833)) (node (node (lf 17043571204103) (lf 783718697226534947) (lf 17043571204103) (lf 17043571204103)) (node (lf 12819226791) (lf 963856087936303132) (lf 12819226791) (lf 12819226791)) (node (lf 62127843385361) (lf 882780299124572168) (lf 62127843385361) (lf 62127843385361)) (lf 62129856913489)) (node (node (lf 702645114753925252) (lf 1080976073842098252) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1107989974220161190) (lf 11274813480) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 123709622395033) (lf 8560172037099036901396) (lf 123709622395033) (lf 123709622395033)) (lf 3195139))) (node (node (node (lf 2483200005) (lf 3293511) (lf 2483200005) (lf 2483200005)) (node (lf 10551816850382935736334) (lf 109960827043856) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 97926681115941660810297348) (lf 918844280247222336) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925283) (lf 7969885260326791331908) (lf 1925283) (lf 1925283))) (node (node (lf 7379454317793297612932) (lf 1080971122617221136) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11342766217) (lf 7526983236581629083676) (lf 11342766217) (lf 11342766217)) (node (lf 12175328511995280900106) (lf 15972917358) (lf 12175328511995280900106) (lf 12175328511995280900106)) (lf 16040960235)) (node (node (lf 11745222795) (lf 900814488306475052) (lf 11745222795) (lf 11745222795)) (node (lf 16174669969) (lf 94568603549726) (lf 16174669969) (lf 16174669969)) (node (lf 102762974708232082422267924) (lf 1153049057083326472) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 1153054011731837160)) (node (node (lf 100615582834835) (lf 16107044899) (lf 100615582834835) (lf 100615582834835)) (node (lf 532533) (lf 8855247897879028072492) (lf 532533) (lf 532533)) (node (lf 1810643) (lf 129753378816036) (lf 1810643) (lf 1810643)) (lf 3195149))) (node (node (node (lf 1543577607) (lf 3490133) (lf 1543577607) (lf 1543577607)) (node (lf 1400995) (lf 711652309645639704) (lf 1400995) (lf 1400995)) (node (lf 15503794375) (lf 918844280784126024) (lf 15503794375) (lf 15503794375)) (node (lf 15638241477) (lf 1107994367903793222) (lf 15638241477) (lf 15638241477))) (node (node (lf 24740957921293) (lf 734173611149213724) (lf 24740957921293) (lf 24740957921293)) (node (lf 15772016811) (lf 7527046286976412385308) (lf 15772016811) (lf 15772016811)) (node (lf 100344827939109294114947084) (lf 140753058881640) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16175177963)) (node (node (lf 9731956877) (lf 95668451049518) (lf 9731956877) (lf 9731956877)) (node (lf 16308953267) (lf 963857187447767070) (lf 16308953267) (lf 16308953267)) (node (lf 122610110881943) (lf 135249326424076) (lf 122610110881943) (lf 122610110881943)) (lf 7986896983)) (node (node (lf 7896026205551489900690) (lf 6641530507245635469328) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1548467) (lf 123156845821996) (lf 1548467) (lf 1548467)) (node (lf 6241755165) (lf 127556503011396) (lf 6241755165) (lf 6241755165)) (lf 3391773))) (node (node (node (lf 11208417415) (lf 3309923) (lf 11208417415) (lf 11208417415)) (node (lf 8412490009117514285188) (lf 7895990173451506008088) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 57730333745223) (lf 16107044948) (lf 57730333745223) (lf 57730333745223)) (lf 6912794663)) (node (node (lf 112709673787525) (lf 774708756708950046) (lf 112709673787525) (lf 112709673787525)) (node (lf 15906218155) (lf 810733700471226396) (lf 15906218155) (lf 15906218155)) (node (lf 16040648847) (lf 9127460872) (lf 16040648847) (lf 16040648847)) (lf 62129856929839)) (node (node (lf 29139004497941) (lf 12214362166) (lf 29139004497941) (lf 29139004497941)) (node (lf 1098981675319574692) (lf 7527046293573482151976) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 6510288983) (lf 135249460641806) (lf 6510288983) (lf 6510288983)) (lf 1693418338862825560)) (node (node (lf 84122774184073) (lf 6715371526736136437776) (lf 84122774184073) (lf 84122774184073)) (node (lf 12685058221) (lf 11677630510) (lf 12685058221) (lf 12685058221)) (node (lf 1826975) (lf 16509747280) (lf 1826975) (lf 1826975)) (lf 3162407))))) (node (node (node (node (node (lf 90117) (lf 3326247) (lf 90117) (lf 90117)) (node (lf 972861642219094152) (lf 6641602564839673528336) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1548445) (lf 8264961099116549947444) (lf 1548445) (lf 1548445)) (node (lf 1585320401457348696) (lf 134154915053656) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 22541666230281) (lf 3342697) (lf 22541666230281) (lf 22541666230281)) (node (lf 88858040197222780681601030) (lf 98966247473176) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535120437257) (lf 10402988040) (lf 44535120437257) (lf 44535120437257)) (lf 16577847527)) (node (node (lf 112710479093893) (lf 900809546275553310) (lf 112710479093893) (lf 112710479093893)) (node (lf 15906218125) (lf 819740899725983772) (lf 15906218125) (lf 15906218125)) (node (lf 130856783528078) (lf 17180983304) (lf 130856783528078) (lf 130856783528078)) (lf 16175194347)) (node (node (lf 46732801187861) (lf 131952334995520) (lf 46732801187861) (lf 46732801187861)) (node (lf 1499191) (lf 810740297540993064) (lf 1499191) (lf 1499191)) (node (lf 6510288981) (lf 107762072190996) (lf 6510288981) (lf 6510288981)) (lf 17248788669))) (node (node (node (lf 1597579) (lf 3522881) (lf 1597579) (lf 1597579)) (node (lf 10478164998020038606868) (lf 819734301314039824) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 680003) (lf 131953475846196) (lf 680003) (lf 680003)) (node (lf 1892581) (lf 7969741127546529169444) (lf 1892581) (lf 1892581))) (node (node (lf 110510650499205) (lf 3187075) (lf 110510650499205) (lf 110510650499205)) (node (lf 22542605918217) (lf 112160387203096) (lf 22542605918217) (lf 22542605918217)) (node (lf 119310502109321) (lf 11141341222) (lf 119310502109321) (lf 119310502109321)) (lf 128108474212521)) (node (node (lf 9961448974183116652550) (lf 900812295390167080) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 16040452239) (lf 131951865233436) (lf 16040452239) (lf 16040452239)) (node (lf 5704933395) (lf 7969885227341442498568) (lf 5704933395) (lf 5704933395)) (lf 1657386792527921232)) (node (node (lf 1237015) (lf 117658683621460) (lf 1237015) (lf 1237015)) (node (lf 4362526773) (lf 112161460944936) (lf 4362526773) (lf 4362526773)) (node (lf 778333) (lf 10066984982) (lf 778333) (lf 778333)) (lf 3326211))) (node (node (node (lf 11074084997) (lf 3391821) (lf 11074084997) (lf 11074084997)) (node (lf 105014031999119) (lf 1008885487811330064) (lf 105014031999119) (lf 105014031999119)) (node (lf 918844288368394372) (lf 112155823800384) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7315726437) (lf 1044942872669454404) (lf 7315726437) (lf 7315726437))) (node (node (lf 2885787659) (lf 734172511369134104) (lf 2885787659) (lf 2885787659)) (node (lf 128104447385737) (lf 6420223628153316507676) (lf 128104447385737) (lf 128104447385737)) (node (lf 1663115) (lf 2097179) (lf 1663115) (lf 1663115)) (lf 15772246187)) (node (node (lf 6420178585566483398790) (lf 1080958479508570156) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 95669055717520) (lf 7895990176750040891422) (lf 95669055717520) (lf 95669055717520)) (node (lf 65426915254343) (lf 82472767504396) (lf 65426915254343) (lf 65426915254343)) (lf 16577880275)) (node (node (lf 100615582834823) (lf 6420151563962208682000) (lf 100615582834823) (lf 100615582834823)) (node (lf 532505) (lf 918828887084367916) (lf 532505) (lf 532505)) (node (lf 1826971) (lf 108862791794726) (lf 1826971) (lf 1826971)) (lf 3408145))) (node (node (node (lf 4764852231) (lf 3539287) (lf 4764852231) (lf 4764852231)) (node (lf 88253503491431971867082756) (lf 7895963151853741735960) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14430036103) (lf 8855401035659521736776) (lf 14430036103) (lf 14430036103)) (node (lf 16443547845) (lf 1062968266563715152) (lf 16443547845) (lf 16443547845))) (node (node (lf 42334217805837) (lf 819744752848519196) (lf 42334217805837) (lf 42334217805837)) (node (lf 59926403964965) (lf 94568469331996) (lf 59926403964965) (lf 59926403964965)) (node (lf 121509793800333) (lf 7231790284410349322248) (lf 121509793800333) (lf 121509793800333)) (lf 16175177957)) (node (node (lf 1543675923) (lf 11677491246) (lf 1543675923) (lf 1543675923)) (node (lf 64324987412517) (lf 918821191039942686) (lf 64324987412517) (lf 64324987412517)) (node (lf 135804116066455) (lf 1153040261258608652) (lf 135804116066455) (lf 135804116066455)) (lf 135805928259766)) (node (node (lf 13745439023113) (lf 85771570872336) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564827) (lf 100067235512366) (lf 1564827) (lf 1564827)) (node (lf 14832738461) (lf 13288210502) (lf 14832738461) (lf 14832738461)) (lf 3359007)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506477) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 118757524668552) (lf 774698306382430224) (lf 118757524668552) (lf 118757524668552)) (node (lf 4362592287) (lf 98961684168756) (lf 4362592287) (lf 4362592287)) (node (lf 141302345490649) (lf 130857453863016) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 79791760605864921497911300) (lf 3244397) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 100617059377319) (lf 900803493190172696) (lf 100617059377319) (lf 100617059377319)) (node (lf 57730333810761) (lf 891797947497889800) (lf 57730333810761) (lf 57730333810761)) (lf 16577781927)) (node (node (lf 7526974222789667537028) (lf 963859941058854942) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 25841409253391) (lf 7527172387765978988572) (lf 25841409253391) (lf 25841409253391)) (node (lf 62127843418185) (lf 1153011673687425032) (lf 62127843418185) (lf 62127843418185)) (lf 16175194287)) (node (node (lf 99516071190675) (lf 1597504) (lf 99516071190675) (lf 99516071190675)) (node (lf 7986405415) (lf 100066832859176) (lf 7986405415) (lf 7986405415)) (node (lf 6510288969) (lf 127553281785876) (lf 6510288969) (lf 6510288969)) (lf 140753864720572))) (node (node (node (lf 872488965) (lf 3227973) (lf 872488965) (lf 872488965)) (node (lf 121506572181645) (lf 900799095143661584) (lf 121506572181645) (lf 121506572181645)) (node (lf 1728707) (lf 109963377180726) (lf 1728707) (lf 1728707)) (node (lf 1876131) (lf 1153040262869221412) (lf 1876131) (lf 1876131))) (node (node (lf 92919001391241) (lf 98966985793588) (lf 92919001391241) (lf 92919001391241)) (node (lf 57727112241161) (lf 117657945423896) (lf 57727112241161) (lf 57727112241161)) (node (lf 972888033719779464) (lf 1269840) (lf 972888033719779464) (lf 972888033719779464)) (lf 8855486620552901755048)) (node (node (lf 87420906365063) (lf 1080956280485314600) (lf 87420906365063) (lf 87420906365063)) (node (lf 131404458745999) (lf 92369580261406) (lf 131404458745999) (lf 131404458745999)) (node (lf 1089988771729391762) (lf 972852292208951304) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 141303419363561)) (node (node (lf 47830836371475) (lf 688195) (lf 47830836371475) (lf 47830836371475)) (node (lf 4362526761) (lf 131952670539816) (lf 4362526761) (lf 4362526761)) (node (lf 778323) (lf 7305658333195195957270) (lf 778323) (lf 778323)) (lf 3514795))) (node (node (node (lf 13221601413) (lf 3178833) (lf 13221601413) (lf 13221601413)) (node (lf 999903581552459918) (lf 123154966773776) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1630279) (lf 117653516222528) (lf 1630279) (lf 1630279)) (node (lf 7315693637) (lf 8560262135479863541828) (lf 7315693637) (lf 7315693637))) (node (node (lf 13624254603) (lf 89620398735384) (lf 13624254603) (lf 13624254603)) (node (lf 3154485291) (lf 7379454319987958022172) (lf 3154485291) (lf 3154485291)) (node (lf 59928820162629) (lf 1044925283906158628) (lf 59928820162629) (lf 59928820162629)) (lf 62129722662989)) (node (node (lf 44531361898505) (lf 13087637548) (lf 44531361898505) (lf 44531361898505)) (node (lf 131952939434128) (lf 8264952079822667284510) (lf 131952939434128) (lf 131952939434128)) (node (lf 65426780905495) (lf 108861046964236) (lf 65426780905495) (lf 65426780905495)) (lf 7852679253)) (node (node (lf 118208171532435) (lf 684626313834856464) (lf 118208171532435) (lf 118208171532435)) (node (lf 499755) (lf 900814489111822380) (lf 499755) (lf 499755)) (node (lf 999920077649821850) (lf 129753513033766) (lf 999920077649821850) (lf 999920077649821850)) (lf 3178773))) (node (node (node (lf 9597689991) (lf 3375457) (lf 9597689991) (lf 9597689991)) (node (lf 99517413531813) (lf 6641602569237720039448) (lf 99517413531813) (lf 99517413531813)) (node (lf 44535120453701) (lf 963882476215369804) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449944167) (lf 1153056759033544792) (lf 7449944167) (lf 7449944167))) (node (node (lf 95117487743115) (lf 89620667334684) (lf 95117487743115) (lf 95117487743115)) (node (lf 11068316684945203691532) (lf 783712102706954268) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1062962225558880396) (lf 82472499068936) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 16175177901)) (node (node (lf 12013707411) (lf 1008905283517022260) (lf 12013707411) (lf 12013707411)) (node (lf 99517816152213) (lf 963857187447930910) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076798002144061472918) (lf 107761669537806) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 974965)) (node (node (lf 48929945346057) (lf 7379409277394614468624) (lf 48929945346057) (lf 48929945346057)) (node (lf 855787295240175770) (lf 1080959575597252654) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 6510338079) (lf 135253218738246) (lf 6510338079) (lf 6510338079)) (lf 3522847)))) (node (node (node (node (lf 1335429) (lf 3391803) (lf 1335429) (lf 1335429)) (node (lf 221203) (lf 7527055287578597376016) (lf 221203) (lf 221203)) (node (lf 12819292335) (lf 109963242962996) (lf 12819292335) (lf 12819292335)) (node (lf 140752589668572) (lf 135255768875116) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 84122371432583) (lf 3285391) (lf 84122371432583) (lf 84122371432583)) (node (lf 127005875364007) (lf 10201071640) (lf 127005875364007) (lf 127005875364007)) (node (lf 99135754527527676485877828) (lf 10403020812) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 7584161895)) (node (node (lf 7527046286980976582788) (lf 10603749406) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 11745452199) (lf 7896125283639350624284) (lf 11745452199) (lf 11745452199)) (node (lf 62127843418129) (lf 8560036922513145774088) (lf 62127843418129) (lf 62127843418129)) (lf 1974385)) (node (node (lf 99516071190661) (lf 1008918477656555596) (lf 99516071190661) (lf 99516071190661)) (node (lf 105015642742935) (lf 963862685005905960) (lf 105015642742935) (lf 105015642742935)) (node (lf 123709622509769) (lf 17181081620) (lf 123709622509769) (lf 123709622509769)) (lf 17248944352))) (node (node (node (lf 1409392645) (lf 3211591) (lf 1409392645) (lf 1409392645)) (node (lf 990895282651873420) (lf 7527172381168909221904) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 97926681115943860034904130) (lf 117659958689846) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1892515) (lf 1153040263003439142) (lf 1892515) (lf 1892515))) (node (node (lf 6198790635083801870468) (lf 89619861864464) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 7046766601) (lf 6420178592157042720796) (lf 7046766601) (lf 7046766601)) (node (lf 1044953874296242312) (lf 15838961772) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 1925227)) (node (node (lf 11745239183) (lf 810742501865848876) (lf 11745239183) (lf 11745239183)) (node (lf 16174669997) (lf 7527046288075924013086) (lf 16174669997) (lf 16174669997)) (node (lf 102762974726248130400632900) (lf 140746615816200) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16175177961)) (node (node (lf 84023517546404981246148614) (lf 14362894422) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 450585) (lf 810742495222071340) (lf 450585) (lf 450585)) (node (lf 680011) (lf 11006509092) (lf 680011) (lf 680011)) (lf 3227913))) (node (node (node (lf 7231862348606289805445) (lf 3391829) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 319523) (lf 7526974227183351070744) (lf 319523) (lf 319523)) (node (lf 98531217821732469624815622) (lf 1080987063388209216) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6778560549) (lf 972886377069412422) (lf 6778560549) (lf 6778560549))) (node (node (lf 1155085) (lf 10939990040) (lf 1155085) (lf 1155085)) (node (lf 11611234443) (lf 92369446043676) (lf 11611234443) (lf 11611234443)) (node (lf 100344827939109294114947140) (lf 140750642962500) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 110016382146554406048989228)) (node (node (lf 1225023080250851336) (lf 900815593925050414) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 12148170899) (lf 900806791725056030) (lf 12148170899) (lf 12148170899)) (node (lf 119311441748167) (lf 129751768203276) (lf 119311441748167) (lf 119311441748167)) (lf 16443547829)) (node (node (lf 118209782210711) (lf 6198808649475800924176) (lf 118209782210711) (lf 118209782210711)) (node (lf 417835) (lf 963864884029325356) (lf 417835) (lf 417835)) (node (lf 6510321693) (lf 108864805060676) (lf 6510321693) (lf 6510321693)) (lf 3277079))) (node (node (node (lf 10134610055) (lf 3490145) (lf 10134610055) (lf 10134610055)) (node (lf 125906229436549) (lf 7379481339386699038744) (lf 125906229436549) (lf 125906229436549)) (node (lf 48933703852103) (lf 131955086458956) (lf 48933703852103) (lf 48933703852103)) (lf 7449927719)) (node (node (lf 112711552835723) (lf 10469531676) (lf 112711552835723) (lf 112711552835723)) (node (lf 11068532865973856010252) (lf 810733699129049116) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 16040681671) (lf 91268592222216) (lf 16040681671) (lf 16040681671)) (lf 15906480301)) (node (node (lf 1220629) (lf 100066497396790) (lf 1220629) (lf 1220629)) (node (lf 134702859460757) (lf 131951999451166) (lf 134702859460757) (lf 134702859460757)) (node (lf 48934106603593) (lf 127552879132686) (lf 48934106603593) (lf 48934106603593)) (lf 958569)) (node (node (lf 5972893717) (lf 86871082516496) (lf 5972893717) (lf 5972893717)) (node (lf 4094074925) (lf 112161863598126) (lf 4094074925) (lf 4094074925)) (node (lf 15101321375) (lf 15838576720) (lf 15101321375) (lf 15101321375)) (lf 3260709)))) (node (node (node (node (lf 1335431) (lf 3375425) (lf 1335431) (lf 1335431)) (node (lf 1269899) (lf 810727102059282448) (lf 1269899) (lf 1269899)) (node (lf 175926223028284) (lf 1080962874132299828) (lf 175926223028284) (lf 175926223028284)) (node (lf 876645) (lf 17181818990) (lf 876645) (lf 876645))) (node (node (lf 110511187370119) (lf 3252619) (lf 110511187370119) (lf 110511187370119)) (node (lf 8486322021408760414342) (lf 8265042148516679974936) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 128107668906183) (lf 85221547048972) (lf 128107668906183) (lf 128107668906183)) (lf 108807456308923179341512744)) (node (node (lf 25839664226311) (lf 783718705078321192) (lf 25839664226311) (lf 25839664226311)) (node (lf 11745419407) (lf 1080949679992766492) (lf 11745419407) (lf 11745419407)) (node (lf 62128917192721) (lf 7969876220142187741192) (lf 62128917192721) (lf 62128917192721)) (lf 62129722695761)) (node (node (lf 810733705035423890) (lf 13691543628) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 1107989974220161174) (lf 7527172394363048755240) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 123159866687688) (lf 891794095449096212) (lf 123159866687688) (lf 123159866687688)) (lf 3219847))) (node (node (node (lf 4630683653) (lf 3342663) (lf 4630683653) (lf 4630683653)) (node (lf 10551960965571011592206) (lf 918813494458548240) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 125907840344261) (lf 109956800512064) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990851) (lf 8560181070686570725444) (lf 1990851) (lf 1990851))) (node (node (lf 7379454317793767399558) (lf 9663963152) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 15637749927) (lf 711654508668895260) (lf 15637749927) (lf 15637749927)) (node (lf 1679563) (lf 16375832692) (lf 1679563) (lf 1679563)) (lf 15906726091)) (node (node (lf 96217938911367) (lf 918828892922937388) (lf 96217938911367) (lf 96217938911367)) (node (lf 11611218065) (lf 6715398556030482104350) (lf 11611218065) (lf 11611218065)) (node (lf 102762974726246480931749908) (lf 78074720927756) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 7852679219)) (node (node (lf 118207768879251) (lf 16107044931) (lf 118207768879251) (lf 118207768879251)) (node (lf 434217) (lf 98967589650476) (lf 434217) (lf 434217)) (node (lf 1810635) (lf 130852890460196) (lf 1810635) (lf 1810635)) (lf 3244301))) (node (node (node (lf 2617319431) (lf 3539285) (lf 2617319431) (lf 2617319431)) (node (lf 1466531) (lf 7895918115857467949080) (lf 1466531) (lf 1466531)) (node (lf 13490512007) (lf 8855355999663247949896) (lf 13490512007) (lf 13490512007)) (node (lf 15638241445) (lf 140750776565830) (lf 15638241445) (lf 15638241445))) (node (node (lf 42333143965709) (lf 756694358065217564) (lf 42333143965709) (lf 42333143965709)) (node (lf 15771984011) (lf 774704903452196892) (lf 15771984011) (lf 15771984011)) (node (lf 100344827939109294114897932) (lf 76974940848136) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 132507057873101)) (node (node (lf 9731956873) (lf 963865988708352046) (lf 9731956873) (lf 9731956873)) (node (lf 16308920467) (lf 1008893184392560670) (lf 16308920467) (lf 16308920467)) (node (lf 135804250415303) (lf 17181016076) (lf 135804250415303) (lf 135804250415303)) (lf 7986667575)) (node (node (lf 7896026202252887867526) (lf 702640711002193936) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1548459) (lf 131952938975276) (lf 1548459) (lf 1548459)) (node (lf 15101305037) (lf 129755526299716) (lf 15101305037) (lf 15101305037)) (lf 3440925))) (node (node (node (lf 13355901063) (lf 3342691) (lf 13355901063) (lf 13355901063)) (node (lf 8412526037914533249156) (lf 95667712540696) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 48933166964745) (lf 123159664394326) (lf 48933166964745) (lf 48933166964745)) (lf 16040927463)) (node (node (lf 95118293082253) (lf 783715955963707422) (lf 95118293082253) (lf 95118293082253)) (node (lf 12684992677) (lf 7896017197248293535772) (lf 12684992677) (lf 12684992677)) (node (lf 16040845455) (lf 118756383326216) (lf 16040845455) (lf 16040845455)) (lf 62129856897071)) (node (node (lf 46731190542357) (lf 112161125400640) (lf 46731190542357) (lf 46731190542357)) (node (lf 1098981675319574676) (lf 94569274638376) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 53332287348761) (lf 17181032462) (lf 53332287348761) (lf 53332287348761)) (lf 1007723)) (node (node (lf 119307280507029) (lf 756683906530738192) (lf 119307280507029) (lf 119307280507029)) (node (lf 12685058205) (lf 117659421818926) (lf 12685058205) (lf 12685058205)) (node (lf 1843297) (lf 2097232) (lf 1843297) (lf 1843297)) (lf 3211559))))) (node (node (node (node (node (lf 155655) (lf 3391789) (lf 155655) (lf 155655)) (node (lf 118757524684948) (lf 774698305040252944) (lf 118757524684948) (lf 118757524684948)) (node (lf 1564735) (lf 100067638165556) (lf 1564735) (lf 1564735)) (node (lf 1585320401457348688) (lf 135254426697816) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 40133852274697) (lf 3359083) (lf 40133852274697) (lf 40133852274697)) (node (lf 88859811084653856798556166) (lf 819738699360550936) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57730333745221) (lf 738675560167014408) (lf 57730333745221) (lf 57730333745221)) (lf 16040911047)) (node (node (lf 112711552835717) (lf 900806791725080606) (lf 112711552835717) (lf 112711552835717)) (node (lf 130303739076749) (lf 100066027552796) (lf 130303739076749) (lf 130303739076749)) (node (lf 130856783495310) (lf 6125057697579801018376) (lf 130856783495310) (lf 130856783495310)) (lf 132507192090799)) (node (node (lf 83417800140907063963435012) (lf 524323) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3691405351) (lf 98967321215016) (lf 3691405351) (lf 3691405351)) (node (lf 53332287332377) (lf 108861583835156) (lf 53332287332377) (lf 53332287332377)) (lf 16443613373))) (node (node (node (lf 1335443) (lf 3547567) (lf 1335443) (lf 1335443)) (node (lf 10478164998020038606860) (lf 819734302656217104) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1614019) (lf 900819985864589366) (lf 1614019) (lf 1614019)) (node (lf 1925349) (lf 8560036937906308562980) (lf 1925349) (lf 1925349))) (node (node (lf 92919001325701) (lf 3219847) (lf 92919001325701) (lf 92919001325701)) (node (lf 57727112241189) (lf 963853888913047576) (lf 57727112241189) (lf 57727112241189)) (node (lf 128106595131529) (lf 13154607172) (lf 128106595131529) (lf 128106595131529)) (lf 132506789159081)) (node (node (lf 87420906365067) (lf 900812289283219496) (lf 87420906365067) (lf 87420906365067)) (node (lf 131403384971431) (lf 6420223629252828135454) (lf 131403384971431) (lf 131403384971431)) (node (lf 16309215443) (lf 8560181037701221892104) (lf 16309215443) (lf 16309215443)) (lf 132507192107241)) (node (node (lf 30238650343447) (lf 117653516222531) (lf 30238650343447) (lf 30238650343447)) (node (lf 3691421737) (lf 8855401018067335692328) (lf 3691421737) (lf 3691421737)) (node (lf 761939) (lf 134150485868566) (lf 761939) (lf 761939)) (lf 3350935))) (node (node (node (lf 13221568645) (lf 3440973) (lf 13221568645) (lf 13221568645)) (node (lf 855771350710796430) (lf 1080943082922999824) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8412634141899923931268) (lf 963882476215304256) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852597349) (lf 1098986069003206724) (lf 7852597349) (lf 7852597349))) (node (node (lf 5033287691) (lf 774708756306296856) (lf 5033287691) (lf 5033287691)) (node (lf 15637749897) (lf 6641584557038233780252) (lf 15637749897) (lf 15637749897)) (node (lf 1679437) (lf 2097307) (lf 1679437) (lf 1679437)) (lf 1071986469458493610)) (node (node (lf 1187857) (lf 11543085091) (lf 1187857) (lf 1187857)) (node (lf 131953073684648) (lf 8855220868584682405918) (lf 131953073684648) (lf 131953073684648)) (node (lf 48934106488855) (lf 90169349013516) (lf 48934106488855) (lf 48934106488855)) (lf 16309182643)) (node (node (lf 118207768879239) (lf 6641512492847125954576) (lf 118207768879239) (lf 118207768879239)) (node (lf 335897) (lf 94563637657644) (lf 335897) (lf 335897)) (node (lf 1728715) (lf 11140726822) (lf 1728715) (lf 1728715)) (lf 3457297))) (node (node (node (lf 2617434119) (lf 3359067) (lf 2617434119) (lf 2617434119)) (node (lf 88255274414894044227608610) (lf 8264898033328603856920) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 15503777927) (lf 117661166649416) (lf 15503777927) (lf 15503777927)) (node (lf 16443547813) (lf 1108004263508508752) (lf 16443547813) (lf 16443547813))) (node (node (lf 81000833945388945089052676) (lf 89620667170844) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 33538124849165) (lf 6715398554930970476572) (lf 33538124849165) (lf 33538124849165)) (node (lf 130305886822541) (lf 7305577260705321746440) (lf 130305886822541) (lf 130305886822541)) (lf 132507057823949)) (node (node (lf 3422724115) (lf 819754099167117364) (lf 3422724115) (lf 3422724115)) (node (lf 3557072917) (lf 7896125284738862252062) (lf 3557072917) (lf 3557072917)) (node (lf 8191327264458147414166) (lf 81373390077966) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 135805928128694)) (node (node (lf 1677910037) (lf 6420178585559972954128) (lf 1677910037) (lf 1677910037)) (node (lf 1466539) (lf 918829986595995694) (lf 1466539) (lf 1466539)) (node (lf 1810589) (lf 118760544075846) (lf 1810589) (lf 1810589)) (lf 3408159)))) (node (node (node (node (lf 1106053) (lf 3359023) (lf 1106053) (lf 1106053)) (node (lf 1269787) (lf 94567664025616) (lf 1269787) (lf 1269787)) (node (lf 4228309039) (lf 12080119860) (lf 4228309039) (lf 4228309039)) (node (lf 141302345474265) (lf 135255500439656) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 79791760605869319544422404) (lf 3309933) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 100616656707719) (lf 83568521379864) (lf 100616656707719) (lf 100616656707719)) (node (lf 48933703852041) (lf 1044920334828765192) (lf 48933703852041) (lf 48933703852041)) (lf 15503777959)) (node (node (lf 7527046280383705464964) (lf 1080953531370700830) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 61026049777679) (lf 900805693018800156) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535388905489) (lf 7305658325498614562824) (lf 44535388905489) (lf 44535388905489)) (lf 16040943791)) (node (node (lf 99516339626131) (lf 109962102210632) (lf 99516339626131) (lf 99516339626131)) (node (lf 30239992635415) (lf 900812289283194920) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332287234073) (lf 129752305074196) (lf 53332287234073) (lf 53332287234073)) (lf 140753327849660))) (node (node (node (lf 1409359877) (lf 3293509) (lf 1409359877) (lf 1409359877)) (node (lf 846763051944411276) (lf 918813493921579024) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1613893) (lf 112162400469046) (lf 1613893) (lf 1613893)) (node (lf 1925351) (lf 882796791798988838) (lf 1925351) (lf 1925351))) (node (node (lf 110511187435657) (lf 734170311808974864) (lf 110511187435657) (lf 110511187435657)) (node (lf 2751766537) (lf 123155503644696) (lf 2751766537) (lf 2751766537)) (node (lf 1044945627757707400) (lf 14496784472) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 1049465172316979368)) (node (node (lf 9731956871) (lf 11275624488) (lf 9731956871) (lf 9731956871)) (node (lf 8781505959233624260750) (lf 6420241643651337650206) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327403610181) (lf 1044909887320621064) (lf 64327403610181) (lf 64327403610181)) (lf 16175194345)) (node (node (lf 47832447049751) (lf 1597524) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362526745) (lf 783720897457799212) (lf 4362526745) (lf 4362526745)) (node (lf 778315) (lf 1153040261929697302) (lf 778315) (lf 778315)) (lf 3547567))) (node (node (node (lf 11074183301) (lf 3211601) (lf 11074183301) (lf 11074183301)) (node (lf 8191210140077751713934) (lf 131951059927056) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12027736550504451858498) (lf 131948912214080) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7315693605) (lf 1153040265016705092) (lf 7315693605) (lf 7315693605))) (node (node (lf 11476787339) (lf 89620398899224) (lf 11476787339) (lf 11476787339)) (node (lf 7181017131) (lf 7527028272577902870556) (lf 7181017131) (lf 7181017131)) (node (lf 44535388872717) (lf 1044926383417786406) (lf 44535388872717) (lf 44535388872717)) (lf 62129722662957)) (node (node (lf 44531361882121) (lf 810743601377476654) (lf 44531361882121) (lf 44531361882121)) (node (lf 1466419) (lf 98966650126366) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215151174) (lf 9395896332) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 7852433461)) (node (node (lf 118209782145171) (lf 7895891089861657165840) (lf 118209782145171) (lf 118209782145171)) (node (lf 1007677) (lf 109962706092076) (lf 1007677) (lf 1007677)) (node (lf 1810525) (lf 130853024677926) (lf 1810525) (lf 1810525)) (lf 3277077))) (node (node (node (lf 10134560903) (lf 3408225) (lf 10134560903) (lf 10134560903)) (node (lf 99517145063557) (lf 7895981166252251250712) (lf 99517145063557) (lf 99517145063557)) (node (lf 48933166964805) (lf 13690896460) (lf 48933166964805) (lf 48933166964805)) (lf 7047274567)) (node (node (lf 112709673787531) (lf 1008895937198424092) (lf 112709673787531) (lf 112709673787531)) (node (lf 11068532865973856059428) (lf 7895990175650529263644) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1062970472097464460) (lf 6124994647185017716744) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 132507057627309)) (node (node (lf 14161191059) (lf 1080962877555081268) (lf 14161191059) (lf 14161191059)) (node (lf 134702322573477) (lf 10603888670) (lf 134702322573477) (lf 134702322573477)) (node (lf 9076798001593970114710) (lf 108861181181966) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 974953)) (node (node (lf 5972893719) (lf 7526983229984559317008) (lf 5972893719) (lf 5972893719)) (node (lf 4362575925) (lf 11677466670) (lf 4362575925) (lf 4362575925)) (node (lf 6376054815) (lf 17181491270) (lf 6376054815) (lf 6376054815)) (lf 3178789)))) (node (node (node (node (lf 1597573) (lf 3473723) (lf 1597573) (lf 1597573)) (node (lf 1286299) (lf 783705505637187600) (lf 1286299) (lf 1286299)) (node (lf 12819292319) (lf 918833285667848244) (lf 12819292319) (lf 12819292319)) (node (lf 140752589668568) (lf 17181802604) (lf 140752589668568) (lf 140752589668568))) (node (node (lf 92918464454791) (lf 3457393) (lf 92918464454791) (lf 92918464454791)) (node (lf 6715398561535624495238) (lf 7527172385566955733016) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 119310502125765) (lf 9396248588) (lf 119310502125765) (lf 119310502125765)) (lf 7584161893)) (node (node (lf 1171471) (lf 13087522846) (lf 1171471) (lf 1171471)) (node (lf 11745452175) (lf 8855355975473992138780) (lf 11745452175) (lf 11745452175)) (node (lf 62128917192777) (lf 1153012773199069192) (lf 62128917192777) (lf 62128917192777)) (lf 62129856946281)) (node (node (lf 99516339626117) (lf 1080976071694614604) (lf 99516339626117) (lf 99516339626117)) (node (lf 135801968320663) (lf 1008898681950699560) (lf 135801968320663) (lf 135801968320663)) (node (lf 123709622509721) (lf 7305793440084505690132) (lf 123709622509721) (lf 123709622509721)) (lf 3162371))) (node (node (node (lf 2483134469) (lf 3227975) (lf 2483134469) (lf 2483134469)) (node (lf 8117414155484147122316) (lf 900799095949033488) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 97926090784102505085681668) (lf 123157516910646) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1990891) (lf 1153049059096592422) (lf 1990891) (lf 1990891))) (node (node (lf 7379382255801213173892) (lf 918823943845543952) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11342766245) (lf 6641539521041959993372) (lf 11342766245) (lf 11342766245)) (node (lf 1663051) (lf 15972810779) (lf 1663051) (lf 1663051)) (lf 7449976939)) (node (node (lf 96217938911371) (lf 819749701120606252) (lf 96217938911371) (lf 96217938911371)) (node (lf 11745435793) (lf 774706002963824670) (lf 11745435793) (lf 11745435793)) (node (lf 102762089264516544363790356) (lf 8560262102494514708488) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 17248952557)) (node (node (lf 84023517546408279848181766) (lf 15033172035) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 4362510377) (lf 7527082324569524437036) (lf 4362510377) (lf 4362510377)) (node (lf 104576584825608356753915930) (lf 118758262374436) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3293449))) (node (node (node (lf 1105927) (lf 3424597) (lf 1105927) (lf 1105927)) (node (lf 1351843) (lf 85772107743256) (lf 1351843) (lf 1351843)) (node (lf 12027736550504384708614) (lf 15033172032) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15906709733) (lf 1044943972181082182) (lf 15906709733) (lf 15906709733))) (node (node (lf 15944059559947) (lf 10201096216) (lf 15944059559947) (lf 15944059559947)) (node (lf 15772000427) (lf 6420241642551826022428) (lf 15772000427) (lf 15772000427)) (node (lf 100344237589254090412032012) (lf 118753162035227) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 13429734148749316948012)) (node (node (lf 1225023080250834952) (lf 900815587818102830) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 16308936883) (lf 918821190502973470) (lf 16308936883) (lf 16308936883)) (node (lf 119311441748119) (lf 130851279847436) (lf 119311441748119) (lf 119311441748119)) (lf 134706416615604)) (node (node (lf 6715326495144419672198) (lf 6346382602065745772560) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 94905178124558540946620442) (lf 11543412780) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6241820749) (lf 13153992772) (lf 6241820749) (lf 6241820749)) (lf 3424537))) (node (node (node (lf 11208351879) (lf 3514795) (lf 11208351879) (lf 11208351879)) (node (lf 6641602578041397330052) (lf 7527055291976643887128) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 57729796874311) (lf 14362001492) (lf 57729796874311) (lf 57729796874311)) (lf 7986798663)) (node (node (lf 86321394720901) (lf 13087506460) (lf 86321394720901) (lf 86321394720901)) (node (lf 11611234469) (lf 7379508363183486566428) (lf 11611234469) (lf 11611234469)) (node (lf 13624729743) (lf 107761266884616) (lf 13624729743) (lf 13624729743)) (lf 8855504637150434525356)) (node (node (lf 29139004465171) (lf 1008906383028650038) (lf 29139004465171) (lf 29139004465171)) (node (lf 134702322458773) (lf 6715389554328785485864) (lf 134702322458773) (lf 134702322458773)) (node (lf 5973401685) (lf 129751902421006) (lf 5973401685) (lf 5973401685)) (lf 958553)) (node (node (lf 5972893705) (lf 6346436645261274316816) (lf 5972893705) (lf 5972893705)) (node (lf 4094074909) (lf 963865983540953134) (lf 4094074909) (lf 4094074909)) (node (lf 1827031) (lf 15972810832) (lf 1827031) (lf 1827031)) (lf 3309861)))) (node (node (node (node (lf 1597575) (lf 3408193) (lf 1597575) (lf 1597575)) (node (lf 1286173) (lf 7527082309176361648144) (lf 1286173) (lf 1286173)) (node (lf 565315) (lf 12080283700) (lf 565315) (lf 565315)) (node (lf 827427) (lf 135256305746036) (lf 827427) (lf 827427))) (node (node (lf 110512261111943) (lf 3408249) (lf 110512261111943) (lf 110512261111943)) (node (lf 8486322024707295297670) (lf 109961363914776) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 119310502125705) (lf 10403037198) (lf 119310502125705) (lf 119310502125705)) (lf 132506789404873)) (node (node (lf 25840603766799) (lf 810740302842593320) (lf 25840603766799) (lf 25840603766799)) (node (lf 16040452263) (lf 10469670940) (lf 16040452263) (lf 16040452263)) (node (lf 12396716465226405969936) (lf 8560172030501967134728) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 1657386792662171752)) (node (node (lf 810731505810817156) (lf 13690830915) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1107986125593821334) (lf 7896107275837910876200) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 123159866687640) (lf 1044916484390387732) (lf 123159866687640) (lf 123159866687640)) (lf 3227907))) (node (node (node (lf 4630814725) (lf 3408201) (lf 4630814725) (lf 4630814725)) (node (lf 10551960982613777399830) (lf 8855355968876922372112) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 112713432342661) (lf 963880277192015936) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990819) (lf 9002902928456405270596) (lf 1990819) (lf 1990819))) (node (node (lf 7379454317793767399556) (lf 10939924496) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 128104447402121) (lf 8855148809891132719132) (lf 128104447402121) (lf 128104447402121)) (node (lf 15772262603) (lf 16509747227) (lf 15772262603) (lf 15772262603)) (lf 15906726059)) (node (node (lf 10671480967) (lf 94568939421740) (lf 10671480967) (lf 10671480967)) (node (lf 16174653609) (lf 783713200876404766) (lf 16174653609) (lf 16174653609)) (node (lf 102762974726248130400518164) (lf 81373255860236) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 16577896691)) (node (node (lf 87421443301511) (lf 16107724912) (lf 87421443301511) (lf 87421443301511)) (node (lf 434201) (lf 819749694476828716) (lf 434201) (lf 434201)) (node (lf 1810587) (lf 135250937036836) (lf 1810587) (lf 1810587)) (lf 3293453))) (node (node (node (lf 4764803079) (lf 3359063) (lf 4764803079) (lf 4764803079)) (node (lf 1351717) (lf 86871619387416) (lf 1351717) (lf 1351717)) (node (lf 118210990497927) (lf 112163608428616) (lf 118210990497927) (lf 118210990497927)) (node (lf 16443613413) (lf 8560262136579375169606) (lf 16443613413) (lf 16443613413))) (node (node (lf 42334217707533) (lf 774708756574732316) (lf 42334217707533) (lf 42334217707533)) (node (lf 8633859947400709554314) (lf 7895981168451274506268) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130305886871749) (lf 630578719991365640) (lf 130305886871749) (lf 130305886871749)) (lf 132507057873069)) (node (node (lf 9731940489) (lf 1008901984982138926) (lf 9731940489) (lf 9731940489)) (node (lf 8929043885775664726162) (lf 10603724830) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 119311441649815) (lf 747674509326467084) (lf 119311441649815) (lf 119311441649815)) (lf 135805995245751)) (node (node (lf 7896026205551489900678) (lf 7379400270195359711248) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1548443) (lf 98967723868206) (lf 1548443) (lf 1548443)) (node (lf 1843421) (lf 130855037943876) (lf 1843421) (lf 1843421)) (lf 3473693))) (node (node (node (lf 13356032135) (lf 3178857) (lf 13356032135) (lf 13356032135)) (node (lf 8412526040113556504708) (lf 810731500105793560) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729259986953) (lf 131955757547606) (lf 57729259986953) (lf 57729259986953)) (lf 16577798375)) (node (node (lf 112710479126669) (lf 810737553727979550) (lf 112710479126669) (lf 112710479126669)) (node (lf 11611185293) (lf 8855247889082935050268) (lf 11611185293) (lf 11611185293)) (node (lf 130856783528134) (lf 127552476479496) (lf 130856783528134) (lf 130856783528134)) (lf 1648379043718709350)) (node (node (lf 46732801155093) (lf 10939433024) (lf 46732801155093) (lf 46732801155093)) (node (lf 1098977826827436180) (lf 8855220874082240544808) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 5973401673) (lf 1153040261392826382) (lf 5973401673) (lf 5973401673)) (lf 17248985325)) (node (node (lf 119307280507017) (lf 7379454313390888255504) (lf 119307280507017) (lf 119307280507017)) (node (lf 1548469) (lf 123156980039726) (lf 1548469) (lf 1548469)) (node (lf 53332555800657) (lf 127557845188696) (lf 53332555800657) (lf 53332555800657)) (lf 3227943))))) (node (node (node (node (node (lf 286727) (lf 3440941) (lf 286727) (lf 286727)) (node (lf 972861642219094152) (lf 7379472327789397770256) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4362592311) (lf 900818886352961588) (lf 4362592311) (lf 4362592311)) (node (lf 1585320401457315920) (lf 17181638744) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 79790579942186610048679940) (lf 3178861) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 88859811120682653817520134) (lf 8264961083723387158552) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 48933166948361) (lf 747682759421771784) (lf 48933166948361) (lf 48933166948361)) (lf 16040911015)) (node (node (lf 112711552966797) (lf 918823944785068062) (lf 112711552966797) (lf 112711552966797)) (node (lf 8707709974640019669132) (lf 85767544635420) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1071978770662473870) (lf 7969732104954111623176) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 16175194343)) (node (node (lf 83418980840614172431630340) (lf 1335360) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 4228309031) (lf 819747495453573160) (lf 4228309031) (lf 4228309031)) (node (lf 5973385289) (lf 9932767252) (lf 5973385289) (lf 5973385289)) (lf 140753864851676))) (node (node (node (lf 7158066364012550996100) (lf 3178821) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 85837127663780156267462668) (lf 8264961079325340647440) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1630403) (lf 918834384642506806) (lf 1630403) (lf 1630403)) (node (lf 1990885) (lf 1153012775078117412) (lf 1990885) (lf 1990885))) (node (node (lf 110511187370117) (lf 3416479) (lf 110511187370117) (lf 110511187370117)) (node (lf 2751782921) (lf 1008889885857841176) (lf 2751782921) (lf 2751782921)) (node (lf 128107668906121) (lf 13154345028) (lf 128107668906121) (lf 128107668906121)) (lf 1080992019110461640)) (node (node (lf 96216999387275) (lf 918826693899681832) (lf 96216999387275) (lf 96216999387275)) (node (lf 131403384971407) (lf 6715371534432717832222) (lf 131403384971407) (lf 131403384971407)) (node (lf 14430134419) (lf 9002902895471056437256) (lf 14430134419) (lf 14430134419)) (lf 141303419363565)) (node (node (lf 47830836387863) (lf 688163) (lf 47830836387863) (lf 47830836387863)) (node (lf 3691421721) (lf 117659019165736) (lf 3691421721) (lf 3691421721)) (node (lf 761931) (lf 135249997512726) (lf 761931) (lf 761931)) (lf 3449251))) (node (node (node (lf 10000375941) (lf 3457357) (lf 10000375941) (lf 10000375941)) (node (lf 999886538786652302) (lf 9664364560) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1026930679425286276) (lf 1008918473160097856) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7047258181) (lf 1107993268392165444) (lf 7047258181) (lf 7047258181))) (node (node (lf 9597722763) (lf 810737553325326360) (lf 9597722763) (lf 9597722763)) (node (lf 1044928033423917192) (lf 6715371533333206204444) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 59928551710789) (lf 2097275) (lf 59928551710789) (lf 59928551710789)) (lf 1941613)) (node (node (lf 9346855575561) (lf 11544059948) (lf 9346855575561) (lf 9346855575561)) (node (lf 131953073684624) (lf 95668115193886) (lf 131953073684624) (lf 131953073684624)) (node (lf 65426915254295) (lf 91268860657676) (lf 65426915254295) (lf 65426915254295)) (lf 1108019665060905138)) (node (node (lf 118209782161559) (lf 6715299469142098378768) (lf 118209782161559) (lf 118209782161559)) (node (lf 516157) (lf 11543248940) (lf 516157) (lf 516157)) (node (lf 1728667) (lf 118758396592166) (lf 1728667) (lf 1728667)) (lf 3522833))) (node (node (node (lf 4764917767) (lf 3391835) (lf 4764917767) (lf 4764917767)) (node (lf 88255274378863047984037892) (lf 92369177608216) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8486466154191170060422) (lf 123158724870216) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15369543845) (lf 140751984590928) (lf 15369543845) (lf 15369543845))) (node (node (lf 81000834017446539126980612) (lf 918823944650850332) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 59927477723173) (lf 783712101364776988) (lf 59927477723173) (lf 59927477723173)) (node (lf 1062970472097464516) (lf 666607517010395144) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 132507057823917)) (node (node (lf 82814444134824463330082835) (lf 98966985769012) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7852171301) (lf 8855355976573503766558) (lf 7852171301) (lf 7852171301)) (node (lf 9076798002144061571222) (lf 90169483231246) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 135805122822326)) (node (node (lf 48929945346069) (lf 6641539514444890226704) (lf 48929945346069) (lf 48929945346069)) (node (lf 1466523) (lf 95663149285422) (lf 1466523) (lf 1466523)) (node (lf 1826911) (lf 127556637229126) (lf 1826911) (lf 1826911)) (lf 3440927)))) (node (node (node (node (lf 1138821) (lf 3457327) (lf 1138821) (lf 1138821)) (node (lf 237595) (lf 6715398548333900709904) (lf 237595) (lf 237595)) (node (lf 4228309023) (lf 7527172400960118521908) (lf 4228309023) (lf 4228309023)) (node (lf 123709958095064) (lf 17181769832) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 79791760605869320014209030) (lf 3162479) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 127005875314855) (lf 963853888912883736) (lf 127005875314855) (lf 127005875314855)) (node (lf 57729796874249) (lf 140747891343368) (lf 57729796874249) (lf 57729796874249)) (lf 9076870068535266164902)) (node (node (lf 7527046286980976582794) (lf 10603487262) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11142112669538808283150) (lf 109961632350236) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 62128917192781) (lf 747672310303211528) (lf 62128917192781) (lf 62128917192781)) (lf 16040911023)) (node (node (lf 86321931657349) (lf 13422362691) (lf 86321931657349) (lf 86321931657349)) (node (lf 65424633159703) (lf 918826688061112360) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510288921) (lf 130851816718356) (lf 6510288921) (lf 6510288921)) (lf 134156258083004))) (node (node (node (lf 2483101701) (lf 3342661) (lf 2483101701) (lf 2483101701)) (node (lf 990878240020267148) (lf 79170474868752) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 46734412161093) (lf 1008906378532257846) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990887) (lf 891803991053746214) (lf 1990887) (lf 1990887))) (node (node (lf 110512261177481) (lf 774698303698001936) (lf 110512261177481) (lf 110512261177481)) (node (lf 7046766629) (lf 131951596797976) (lf 7046766629) (lf 7046766629)) (node (lf 8560262138234951729288) (lf 15570526312) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 1080992019110232232)) (node (node (lf 96217938927759) (lf 13087604776) (lf 96217938927759) (lf 96217938927759)) (node (lf 11745468585) (lf 774706001621647390) (lf 11745468585) (lf 11745468585)) (node (lf 48933972254741) (lf 1098953083654373384) (lf 48933972254741) (lf 48933972254741)) (lf 17248952559)) (node (node (lf 84022336846697872777953286) (lf 1080981569252753494) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 532535) (lf 8855220876281263800364) (lf 532535) (lf 532535)) (node (lf 1007711) (lf 91270471270436) (lf 1007711) (lf 1007711)) (lf 3178761))) (node (node (node (lf 13221666949) (lf 3244369) (lf 13221666949) (lf 13221666949)) (node (lf 1335331) (lf 702645109048705048) (lf 1335331) (lf 1335331)) (node (lf 12027664485213765386246) (lf 688192) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7852564549) (lf 9003056050843736145988) (lf 7852564549) (lf 7852564549))) (node (node (lf 13624270987) (lf 963877532842246168) (lf 13624270987) (lf 13624270987)) (node (lf 7181033515) (lf 756690504942682140) (lf 7181033515) (lf 7181033515)) (node (lf 59928820162573) (lf 891820488761327684) (lf 59928820162573) (lf 59928820162573)) (lf 62129722466349)) (node (node (lf 1224988445433233416) (lf 819750800632234030) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 3691421747) (lf 819741997895434270) (lf 3691421747) (lf 3691421747)) (node (lf 103366625961301253300994070) (lf 118756651761676) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 13724904574675183108148)) (node (node (lf 100615985488007) (lf 8855121781696298680336) (lf 100615985488007) (lf 100615985488007)) (node (lf 516139) (lf 7896125292435443646508) (lf 516139) (lf 516139)) (node (lf 6510321749) (lf 135251071254566) (lf 6510321749) (lf 6510321749)) (lf 3162391))) (node (node (node (lf 11208302727) (lf 3440993) (lf 11208302727) (lf 11208302727)) (node (lf 99517413499013) (lf 94568200896536) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729259987013) (lf 117661435084876) (lf 57729259987013) (lf 57729259987013)) (lf 7047274535)) (node (node (lf 95118293049483) (lf 1080953531236483100) (lf 95118293049483) (lf 95118293049483)) (node (lf 11068532857727317475340) (lf 8855220867485170778140) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 8707854107422429315212) (lf 7305586267904576503816) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 15906676941)) (node (node (lf 14161207443) (lf 12080930868) (lf 14161207443) (lf 14161207443)) (node (lf 134702322573461) (lf 117658348077086) (lf 134702322573461) (lf 134702322573461)) (node (lf 1777753) (lf 9530114062) (lf 1777753) (lf 1777753)) (lf 974937)) (node (node (lf 1677893641) (lf 711647911599128592) (lf 1677893641) (lf 1677893641)) (node (lf 4362575917) (lf 7527172397661583638574) (lf 4362575917) (lf 4362575917)) (node (lf 15101321431) (lf 14496235600) (lf 15101321431) (lf 15101321431)) (lf 3195173)))) (node (node (node (node (lf 1138823) (lf 3506491) (lf 1138823) (lf 1138823)) (node (lf 1302683) (lf 8855220860888101011472) (lf 1302683) (lf 1302683)) (node (lf 12819226783) (lf 7896125296833490157620) (lf 12819226783) (lf 12819226783)) (node (lf 140752589652184) (lf 134156391448686) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 110510650499207) (lf 3482023) (lf 110510650499207) (lf 110510650499207)) (node (lf 8486322024707362447522) (lf 900803493995544600) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 128106595147973) (lf 738675560435449868) (lf 128106595147973) (lf 128106595147973)) (lf 7584161865)) (node (node (lf 25839664226315) (lf 774711505823563816) (lf 25839664226315) (lf 25839664226315)) (node (lf 16040452267) (lf 112160655638556) (lf 16040452267) (lf 16040452267)) (node (lf 53331750363153) (lf 7305793433487435923464) (lf 53331750363153) (lf 53331750363153)) (lf 62129856946257)) (node (node (lf 6641530511650192507012) (lf 1080976068271767619) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 855784546461073558) (lf 1080956277062369320) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 119311441666201) (lf 882786896194338836) (lf 119311441666201) (lf 119311441666201)) (lf 3187075))) (node (node (node (lf 4630618117) (lf 3260743) (lf 4630618117) (lf 4630618117)) (node (lf 1302559) (lf 8855337954478412857360) (lf 1302559) (lf 1302559)) (node (lf 97926681079912863791333380) (lf 131953610063926) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925315) (lf 891820483728162884) (lf 1925315) (lf 1925315))) (node (node (lf 7379454313395251101828) (lf 918841536031588368) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128104447402149) (lf 711654507326717980) (lf 128104447402149) (lf 128104447402149)) (node (lf 7181279307) (lf 15973179502) (lf 7181279307) (lf 7181279307)) (lf 109412288176133265261412394)) (node (node (lf 10671480971) (lf 94568939257900) (lf 10671480971) (lf 10671480971)) (node (lf 16174669993) (lf 7895981169550786134046) (lf 16174669993) (lf 16174669993)) (node (lf 102762974726248130400632852) (lf 1153040260990173192) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 17248952553)) (node (node (lf 87421443301523) (lf 15033983072) (lf 87421443301523) (lf 87421443301523)) (node (lf 4362510361) (lf 810742496564248620) (lf 4362510361) (lf 4362510361)) (node (lf 1827037) (lf 127554355527716) (lf 1827037) (lf 1827037)) (lf 3326217))) (node (node (node (lf 1006706695) (lf 3473749) (lf 1006706695) (lf 1006706695)) (node (lf 1368227) (lf 6420178589958019465240) (lf 1368227) (lf 1368227)) (node (lf 14430052551) (lf 16107044928) (lf 14430052551) (lf 14430052551)) (node (lf 16443580645) (lf 1098987168514834502) (lf 16443580645) (lf 16443580645))) (node (node (lf 24740957888523) (lf 13087473688) (lf 24740957888523) (lf 24740957888523)) (node (lf 11745452171) (lf 6641602571436743295004) (lf 11745452171) (lf 11745452171)) (node (lf 100344827885064449117683724) (lf 118755510911056) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 13429734148748914294828)) (node (node (lf 79724190736521) (lf 918829992434565166) (lf 79724190736521) (lf 79724190736521)) (node (lf 12282388627) (lf 86867056263198) (lf 12282388627) (lf 12282388627)) (node (lf 122610110881991) (lf 134149814779916) (lf 122610110881991) (lf 122610110881991)) (lf 2023543)) (node (node (lf 7895918115861830975622) (lf 6420169578360718196752) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564861) (lf 117659287601196) (lf 1564861) (lf 1564861)) (node (lf 6241820701) (lf 118760409858116) (lf 6241820701) (lf 6241820701)) (lf 3375389))) (node (node (node (lf 13355835527) (lf 3539297) (lf 13355835527) (lf 13355835527)) (node (lf 8412526040113757855906) (lf 783709903683698712) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 44535120453641) (lf 15033172052) (lf 44535120453641) (lf 44535120453641)) (lf 7986798631)) (node (node (lf 95117487743109) (lf 756694358199435294) (lf 95117487743109) (lf 95117487743109)) (node (lf 11611234445) (lf 7527082315773431414812) (lf 11611234445) (lf 11611234445)) (node (lf 14966907023) (lf 108860778528776) (lf 14966907023) (lf 14966907023)) (lf 1957999)) (node (node (lf 46731190509587) (lf 1080963977066709046) (lf 46731190509587) (lf 46731190509587)) (node (lf 846776247694688404) (lf 774711499179786280) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 48934106603545) (lf 130851414065166) (lf 48934106603545) (lf 48934106603545)) (lf 860249)) (node (node (lf 10330573011789929414664) (lf 6420223621556246741008) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 4094009373) (lf 1080959575597416494) (lf 4094009373) (lf 4094009373)) (node (lf 14967038111) (lf 16375513168) (lf 14967038111) (lf 14967038111)) (lf 3326245)))) (node (node (node (node (lf 1204363) (lf 3473729) (lf 1204363) (lf 1204363)) (node (lf 10478020865789331144716) (lf 810727103401459728) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 581699) (lf 117659824472116) (lf 581699) (lf 581699)) (node (lf 843843) (lf 17181868148) (lf 843843) (lf 843843))) (node (node (lf 84122371432581) (lf 3424633) (lf 84122371432581) (lf 84122371432581)) (node (lf 1384489) (lf 918817892505059352) (lf 1384489) (lf 1384489)) (node (lf 128106595147913) (lf 9933119508) (lf 128106595147913) (lf 128106595147913)) (lf 128108608430249)) (node (node (lf 25840603750411) (lf 819747502097350696) (lf 25840603750411) (lf 25840603750411)) (node (lf 12819226767) (lf 117658213859356) (lf 12819226767) (lf 12819226767)) (node (lf 1728595) (lf 9002893888271801679880) (lf 1728595) (lf 1728595)) (lf 1657386792662171728)) (node (node (lf 810733704834072708) (lf 13691805772) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1107989974220062870) (lf 8855337967672552390696) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 119311374549144) (lf 1098959680724140052) (lf 119311374549144) (lf 119311374549144)) (lf 3260675))) (node (node (node (lf 9463472261) (lf 3490121) (lf 9463472261) (lf 9463472261)) (node (lf 10551960982613777399822) (lf 112159850332176) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 125907571875973) (lf 1080973869248479296) (lf 125907571875973) (lf 125907571875973)) (node (lf 8929278100447367282850) (lf 1153030369411907652) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1138699) (lf 9664225296) (lf 1138699) (lf 1138699)) (node (lf 11342749833) (lf 86871887822876) (lf 11342749833) (lf 11342749833)) (node (lf 13758980235) (lf 16510050422) (lf 13758980235) (lf 13758980235)) (lf 16040943819)) (node (node (lf 11745222791) (lf 1008900885470511148) (lf 11745222791) (lf 11745222791)) (node (lf 16174653585) (lf 7527055295275178770462) (lf 16174653585) (lf 16174653585)) (node (lf 1761367) (lf 7231790286609372577804) (lf 1761367) (lf 1761367)) (lf 16443662547)) (node (node (lf 100615985504407) (lf 5756068777307456864272) (lf 100615985504407) (lf 100615985504407)) (node (lf 4362412057) (lf 7896026213243641315372) (lf 4362412057) (lf 4362412057)) (node (lf 1827027) (lf 17181212708) (lf 1827027) (lf 1827027)) (lf 3162383))) (node (node (node (lf 1543626759) (lf 3408215) (lf 1543626759) (lf 1543626759)) (node (lf 29140078370853) (lf 6641584554839210524696) (lf 29140078370853) (lf 29140078370853)) (node (lf 127007083520135) (lf 1008916274136907848) (lf 127007083520135) (lf 127007083520135)) (node (lf 15906676933) (lf 1153040265150922822) (lf 15906676933) (lf 15906676933))) (node (node (lf 24740957888517) (lf 783715955829489692) (lf 24740957888517) (lf 24740957888517)) (node (lf 1417261) (lf 8264916049926136627228) (lf 1417261) (lf 1417261)) (node (lf 112713566560397) (lf 78074452492296) (lf 112713566560397) (lf 112713566560397)) (lf 15906726093)) (node (node (lf 79724123619464) (lf 1080959579020197934) (lf 79724123619464) (lf 79724123619464)) (node (lf 1482805) (lf 7527172388865490616350) (lf 1482805) (lf 1482805)) (node (lf 135804250415255) (lf 972854491232206860) (lf 135804250415255) (lf 135804250415255)) (lf 135805189939383)) (node (node (lf 7896026205551422750854) (lf 7526974222785304559632) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1564851) (lf 819750793988456494) (lf 1564851) (lf 1564851)) (node (lf 15101304989) (lf 135253084520516) (lf 15101304989) (lf 15101304989)) (lf 3490077))) (node (node (node (lf 7305658333200028598407) (lf 3211625) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1368103) (lf 7379508360984463310872) (lf 1368103) (lf 1368103)) (node (lf 48933703852101) (lf 131956428636256) (lf 48933703852101) (lf 48933703852101)) (lf 15638257863)) (node (node (lf 112711552868493) (lf 819744752982736926) (lf 112711552868493) (lf 112711552868493)) (node (lf 15906218149) (lf 98966515908636) (lf 15906218149) (lf 15906218149)) (node (lf 122059348295822) (lf 130851011411976) (lf 122059348295822) (lf 122059348295822)) (lf 13503521126143666995246)) (node (node (lf 29139004465157) (lf 117653516058659) (lf 29139004465157) (lf 29139004465157)) (node (lf 9002857884217955877012) (lf 95668786282536) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5973401625) (lf 90169885884436) (lf 5973401625) (lf 5973401625)) (lf 17248985309)) (node (node (lf 119307280490633) (lf 7527028265980833103888) (lf 119307280490633) (lf 119307280490633)) (node (lf 12684992669) (lf 131953073193006) (lf 12684992669) (lf 12684992669)) (node (lf 12986944728738600517712) (lf 129756868477016) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3260711))))))
set_option maxRecDepth 524288 in
private def p28875 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3c2c2294fa788a23e9609187c110693e0e32b867d0d5120a641488a500d23e0a7d1c03b0a5e058c21c81b3104e1f3e45187ce9f43187430c8f9f87120a1a271c4250096138a7c9c4bb0a05023e129808e8493092479c4f7f82c606ca7afc67f084e126c7af4edd86363b72785cf7f1071138e272844489bf138c26f85ca912719647c947d38fa6224c7854edf884e19f424d8ede914319c4228488f9142223a7cec5dd1ded3e6e3a083ea9f330aec39986a89f2f125c355429b84ae0a6a7cac67f092e19643564f8390663ca233bcf8301110e2e00f81108123094c02d808f8cee0e2a000c08f000202427c9c4970d4d3e162128f849f2319e47884f8f8fb21f927c6c2d907d53c5678a88289f1708a40cf4f8980623dd27c2c04f1f093e1e1298679050d3e1625084469f071edc40c883b1e513e0618e8edc86030c0417b83ea9eff21a44004f7d8c6a1c427bdc30309ca04322acc5591ef315542e54f779e0e21f27bac41d0c9e14b421c4f738f020faa785c41f106e113a2b5c42709323c2a2b4c5690b7e15aa7b8c73d0cc618fa7b7c52f08713db62d084570b393dae3318f0c9d1310947444f69811a1ed643487b49ecf07f403680b8873f1a240388466873b0e741ef839e9ecb00fc0ab87669ec7195c3564ef384a23bca7b0c7fd0f83226c3e04f5f8aba119a7aec00d03ad3d6e12982a7050a3c6c0464f598c7a18bc18d807505311ffe129816303ca0e2414381b30ffe0e0644987d286fb0e041ec837c9d6f01f475b4d898be2184a0eec1ef03ea36220ecc1dd003207627abcf5705660ab46db4f5799fa0abc6784f5584aa012413a4f53881617ac7754f51897613fa7a7c01f01e23a327a6c5dd1e971e443094809912e2022067c50509fa033c0a14f4985960c427a3c6b90e213d16063810884970f741eb85f304953d0e09b8026853b105420b829c9e83104c1cb4f3f8c7a009a79ec16903ad3cee31186250e21220e40c88828f2f1e5c43e426784a200d417482669e73031c0a14767818e04323b2c7650c5e1d9a74ec2171d3a172a79bc5db1ded185e2db85bb09f909262fc82488c2b185c2db86149e6b1d6c5444f33884a198c2244ec1882e3b02119c21504653cc62f9860e9e5f031c0854f2d84b20b4c0134f1180ba3c421c5c38b050d20c63d787978f2e20c42284f2b803618fa794c67908a3107c2284441884a1102793c3210e213c9620f806908a53c8e2f887929133224c44c4f2186a20faa78fc04f03313c7612b86870c7d3c6e3fc87ae9e3305bc2aa852a9e2f17c427f47ef8fde3c5645287b09e271fe443e4f11883e11440458f0f9062228645187ae90ab228442a4f0d884a128c785c045088d3c2633d86a8913f0ecc1e18c248f4f1e9c44f4437883a10da69fc035007a34fa226c41f08993c1e45188309e0b16f42e484e89e0709441334f0180da02d277fc45b09593bf620e8647090210da77dc7bb0fe13be616883ea9def17c43074ef58e7e172a779c3650c9200e4134411382d20662087c10f001e044a778c51102a13a2e20a8e8a9dd73bac3014eef8422103c0d2823c9ddb1814775c41b0b4f21cc43a882089b7085c12444d789ae169c26d4ee98aa23b9e43087e6834317843c6419b8f161e3439e865d0c7d02f60cd8011034102ee05e800d01753b9602784428f371ec43ccc00b0f361e623eac8a10fa93b8632c844080ab016402d805d00ae01547708d6d1b42370c18d8edd1bce3b9c3458ee49dcf3b746f38257053a0e54772c76d1bd53b8e32482669dc3053402c8da3029a016c02b80551ade371418d8edd1d7e37c41ca876d1bf13b7e2ad84669dbb095c34082bb05313b6e1ac83ea9db30d441cc4e69809e0672732ce651cc21dbc7344e658eee1db47324ed7884a095402880269dab228c4474ed38cce01442224ed1914a1fba3fbc16b07d51e963d287f69d9f009c068c21b01a10c4e18c831307d53b362ed8ecb897613a23d6c7eb0c0a1eb443b4ec5803e077a3f1cec50fc53b26345829a9d8f095c14e4e778bbe39da762c8a910d53b0e27c8de29d8317e410b814104953afe12b868d05391eee44d87ba8f9b224c3e6488b9136222a75ec5db09d13aee2ee83fd0f193ae645288289d6f1a3414d4eb59116226c4154eb390d62176454885c9d5f1f644364805914e2012430c7a710c1002610a8eae800f002400380010ca610dc134882d905a21a43fa4e798bc639e2757c5e51d5d3ac641488a510fd3abe20182329d5b19f435346b18c461d8a357c6af0c461ac244ac6830ec51ea63d488949d570f941964ea9820608ca753c25904b60faa752c4bf0b953a8e20086f30f1d3a863d487c502a13a7e40e87d9914e1f6274ec16f04913a6e214842b0b953a662ba85210a6d3a5e29085509d2b0d44749c2d107f20faa748c3fb1d1f06441184e8d846608bc1fd819c9d17085c0df82489d13198c2234e878fda1fe645187f890471eb4411480f912e203a406c8a910193a160b480269d07085c1254e8184da0b1a73fc2110816106c11f8e7d903639ee45487e29cf308540838e7787fe08ca73ac4090f570fc4107841b01b2208411287ab0fbd39ce10780d9044a05443e1c7d9114e1f0a118c215046139c610785d307e2088a737c2110bd6102c11e46098162082a303c6090b46181a1f4c6c507d2172a736c4c109f9) (q (ReplayFast.packedGroup 6 0x1e94134452f8a5e10e2824d0490d353dc67b88452a06319ec81850798d02196c14d829904f63a5413c50778cce09e283ad0290a0141ce0228442a0e317d47c9506f9da20ea4134506d80de0ae4059506b9da209a2834c7cd0fe5419e02284a5016d41960c8906387f641862f18230a0bf00f4324869b10fe3ae476884371e06131416f8f649fdf00f47f78268a0bb19bc155828489e317ec3c944eb89d616ec27850538076414a763c68d02660a62194c3290d0e3b1a7fec1691ffa3cf2771c3291dc5405e80b900a9f9f10541cd41af82c607940d74fbb80ce3f3a425c037099a212a426c603102621b2425c51d109a212c75c8f071f75416e1a88376a0b31a2c14c505785b218fa82ac5c30b9213fa520c5790b06290277ec4cb1df9414e2978434a0a31954354504f8e5e0d22826c7d91ce13e7e0328f9e9fff00fc7ff4fe58e863f92825c58f0af227327bbc4510e323dda824c87d208f3c1c69f50458bb6139a805c0372015410e3278438a0830f5c1d0479d8f3a048a81fc659088940f633e86aca07701bc15c80b6a073105412250378a0612ec81ac0cb021540ce1a98170a0631cac353502f857a01bc05b502d8cfa3f0a3e0c35702e11e763e0879ca05717043075029857201bc7944ecf848e16fc76750278be6091a807c04500e2403a812c7370d5d408e03888a8a04319ec2804ecf848a091c1ef83e10b8205c4767501f90f2140280ec4bf01a1406e2fc8246a033133421b4fbb9f7610da80bceb120252a662bc858f153140562618502a027191c34d50118d0a119a807c4670c463eaa806cf0b1de5402e2668efca0133dc469f50018cbe11127f8cdb50eee36da7edc1691d193ed62df85c509fd3ea61eb83989f4703a40134fa18be63a0a7ccc5df07f608ca7c3c5df045d3d860918f6105093dc641d8fed05093dbe39586ae9eb73bdc2f88ff69e530c74771c68705313aa62f88f509d1b075c0ed84150bf23a0a739c68d08cd22a633f8466914f047c3cc48a59dee17c47f841e783ce3e8a451ce9b1fb5226e02d8f5a912f0854746488987ee39ca22ac06908a922160348fa890f701d480048798cf6222243ac0651f4121ce32a8f9890d310947b8486780d23ed2432c72f1e4d21661288ee28447083c1114239842208e211fc211047d213e2f18ea884cb0944132426384a2098a134c25104d108961078224844f083c113421f841e087a110c20f044110ce20e8432886b107421a42418422090211ec211047908ee108823a8513094c144428384a60a0a229c41f08a50a161298284904b12147b747eb904a1faa3f0c8250fc11f1e41287c682cf21d40b3484990ea21ca423c87510b120fe43a8848903321d441f47a390321e8a3dbc8190f6d12e643484b88f4321a43d0483990d220e23dec8690f79210e44b88468f8b225c3e24813914e204a3cfc8a70f3d210645388428d6f22a435b45b5915216d240bc89b109d1ee645287b88f2b228c3ca46b7910a1ada310c87b0c41205643c86208b6b21942da481390ce16d225cc84109710f5640b83d48f9320541ea479f90260f520b3c7c902cd002e3cf800a8f3b1e7400547958f2a002a3d0c7a100151e8e3d1800a9143018c4504f198bbe3cc2779c0691f0d0e7e213839e853b095c14e42678c9a099a215c42b1e3134fe0348f28807300e469f4ee5855e3bca770c4251dc93b762128ee09cef085473b4171843205c216ec25905b90a6612b8298852f095c14b422d842a08b2117c215045d08d610a823484fb095413e427b84aa09ea13bc25504ed09e612a8278852b095c14a4443884a110a224c4250891119e213846686bb096c1ae452b885614aa13ac25504e9091e10b8246849b085c1264245842e0912222c42508890e5603c83948ac71a242b14ed380ea3b7275fc07d1d7d3a8e2128ed2900717847514455883e19e47c38803103220ec794857d08a9401e1f283e10731401601386310531400e0db8026a0030ae40ad80b69fff05740594ffd824a009a7fdc36f07d53fe6037825705720c6c14c4ff78b76140a7fac17304093dbe01d8f6e9fe716dc7f8c5bb09fd138e32f84e29d2b104c74a47df8fbe0f5443a88169fdf0d7c0ce4fed9032200a7cfc2a91f3d3fae0a183431e720d240668fe98e6a0c1a7f3c4bb09d93f9634187609e273c4c34d4ec98d7239b23cbc66d0f2d0e5612b83951d913dde7bb869a9fc717e47f0c4bb09f93d3e2f18f4e9fbf14cc7eec86d10a7229c4294f6f883a191c7b74fcf883e3f3a7edcef50b9605bc2954fd982da172a21cc41d08710a1e12982869f3f094c3378f9e9faf0ff41f548318cda20c27eac66d08a13f4e01681f101193f4609c80269f9f151422948838f6e220c34d4fcd91061eda7e5c16303ce06ca7afc07b1ebd3f2627b85ca8ac7109c03d856308cd1ffe03287fe91130b1439686aa8a0b229444445018a02170428247bf91461efa448c89b11213f1e0ff804101713e1632c8f84888f109402584469f8b02fc0914811915220441ea48938cfe224a7e1c73d0ec13f067d288a09f7f3ee40444fa98a8a3ea27dec6550d721c9437a4fbb8c3211427dcc7b7103220ec227c41f089d3ea620f8fa89f6f0ff41bb4fa9854e19e47d48fb587123e1a7d9c1ff1f63010405a4eb784ae3ada7d7c1f901713eb632b872b1e113eae21284469f53) (ReplayFast.packedGroup 6 0x28728e6ce871e05472e2388450a39317242e1821b042e050c19184fca38f172410a85bd0436043c084804b09cd000615981e90001470618d80751e524702566c2a30115274e56689d2a38b19cc38c8481054a405a4fac071008a27d424c862b08892de618686731ec12b365bc80d91599470e32182ab0d3547062e485c3213e13f28dfc14d1925427e03e909ea37b123c32482b1110546ee404881ea16f11dc85b46ab8caa1aaa442c47b110946e60f5854508a5326621384fc93eb086410d8425008a009a4e9c9d313fe038c4fa4c978432086c64b8ed7193110d675c879902ee10d264cc02b006232628b1c6550dea18b43534efb9df6039a64bc02f0056325a645c04d22c53226645846f19113e9e0318fa6a36f0dd40cf4f1d8d723c72257c425084e12ba79fc219043618ec79f51b588d23eaa8d9c2a703ea02328d8c21907c60f9c10b839903bd46be21b8f15011546b62f591749eff078c7bf51ab8d020a628d4c55b0735469e213850699a302bc35284ac9937326c26784cb1931326e64d84d119a146963368f108dcb038c11246db8db61b9431f51a38d7e172a8d0c5d321d5467e004804722a946760e581d1004d458e1ba9162a3371b8c36c863ea3331d443a9863ea32f020c0aa5195882a17dc0e984daa32717a462851918c5e188c3aa4f33801217942018231008e112479986e30f1d463e20a81bf048946362fb81c1048d462e2fb81c109b5462620a81cf0489461e2e99172a30b12ec8bc84e6a307174c8b991819d5e180a8bfc5d322e63abc302517d8c0e05443e3c7c710ed45ee11a90c109d545e633190c11f5645de0818234a2eb08fc179c7e30c050bbe17983cb05dd45ce1fb80d9044945c62f58b5ca2df04b42318500a2db0a341ce516b8aae13fa8b4c4030f15459e29085770a6d44b62f2912ca2ab17948aa516587de44ba8b1c66504f945862f28e90a2830fec8a0515f8dd2139a8aecef50a55456e0e28208a2b3177c748515781fa00228aac403046144862ee9120a2a703f411742978d160a5a8a8c52702e1453e2318f50a29b01d414a514b85961b3c07182f0a29317746c451478ac639cc1cc5145898603428a1c25d01a60baa8a0c191045944fe3308278914f197445386f49efb18bc7be513d8bbe3bda89dc7430a5544e62ef8d88a26f13642d685fea26b203418851338cca19843c751318b0614da897c2cb05e144b6201878ca25712ec27351298e1604cc2815127885a05cc29a512588ca1402891c5ef0c2544863c88d88a23f215429b511589864452373c2911e811b7637386dd0c7d4476135835306ed3bc61ff80fb045a06240c78ef10b76024c0138f2d02b60342882c4012209446e2ed860ea22f03dc88b511984d60dda88bc0eb004d445609480d0a2270d441bd51118b8213b2887c533085a13a2886c65f1f55442e0d1839ca2130a341cb51078bbe39dc118804701de062401351058bba4412881c687052d216e1ff91028fc31f8442d51058f2243ca881c5df1de144062c18b0ca1ff1a6439150fd80121794181878ca1f709ac1bc50f981f6002287bc4610c7d43d62ca8ef6a1e71bac3c650f18be63a2a873c41721cd43be2bc8606a1db3bd43aa50eb82f2088a421c84309a943a61f985d501c6089e0c18226a1cf04bc7d0484390861f72778c0fb046536ae02682749a1b177c1194cef81ba047411f8ef10f8a1fa2676cdab19de01a40338cec99df36ac686806519dd36ae02c805b00ba36aa229c05b08f619e40468f0f08a543960fc8f3ca1c7010c13c50e1a046127c0e380b8a047127c8114f978cb23e5a7bac1ef212e1fbc000482d807a42e44168f74a1bf16e445150dd808e067c10a822b0b953a160398e849faf19e4142480f8eaa0d447eb46c18d820faa194c07506510d3e324802f0f621ebc76887f910b209a482e83f305960d3a3e4c5f709b50156046805500010d3e337805b20ba0a1c1a7840d0622203c3e448298a2620a286dc4a11f55410e29890429dc701d477150d9808e3e2c0cf8ea71f45229e31a87548f9f00b4243852e8c3f012413c41af8f5e1f3c3fc87b104a6424c1c481630c3e0a0c45381ae905320a421b4fef8ca63fba1aec74106b93e2e0238f8aa1af0134332837504f5435602584428ccf199c0288448a1a70b741f546c18d820b72868c0310119433e2e590cd82da14aa865c6350c4a1d52864c55d092a39ca441c02b0cd6053438c88830115431e33380511f55155e2ab85530b9541a68348268a18b07d40004f778cd63dda861c05120f143060278e88a17f125c7d55079856e41e27e4c4f51f9142e61b390b8a17b195c35350bb8ca610da85cc65104d140663299018a16f19c4015814d1e2142d625e86c4a1670d441cd5069a0d2061a858c16909b542be3398284a15b411c3d750ab8cb2128435650a9873a0e245c450a78ce6016c0a5830d01163c6e78d8284a14b19fc851c49b0d59428603c9078a13f1a3414c509d80ae22847878088a13701bc05c4f0183fa3c0284cc4371d621a6a84bc03b06ca09a284ac4a700860b0c7b3509380ca0e2414350918cca09ea835d06b10fd423e1a88413073542363118278a117196c24f90898cfe1ab2843c0ff09d506ee0dd8170a10b0b0c021806f20f1420e32d8278a10319642b5507f8b7e183a83ec03d0ca614bc1b2907b905e))) (q (q (ReplayFast.packedGroup 6 0x2ca965c4bb0a0d4b2622b92c78bea13f2962c03f016949262fa92488d171a2c03a8298a587003c0a152c18a56172a95fd2bf055a0a9c6d752bf99e60a8467852bda57a0aa41538cfca57b37241598cf2a5771f848b341538a32054a95ccf4306a60faa95ac1bf256a47ea713cd15055a389a95bc2af1b5d4ad61cd868b053201d412252b387f209bc0ca8376a5631c4470d52af80de0a6a956c017021544260e79108a55710b429a52a3882e3a4a74bc5771d2d440e88192a2a553003414a52a7820e497a952cfb50ac94a8e75f914d0a014a861a9816906ed2b7e1f883ef15bd1b5e1ef83530dab3d0c741461b8dae186c36a529f8bea39ca8e5c3f923960dda94ec6c705e1449638780270276449294dc78f23324a3616c9252a49349242b241a1a2c206828b2d1bb22c948b622b84aa83434a3494283512536104c1fe929d245a2c845ec8c7f18ee0fc406c920f198a1f741f5880905920bc436386cf034231c294ed28d0f254a6e946929b028a0d1a94dd28d0f260ff48fa8b2117fa31c494cc3f108124a5e93391f0a52b012c08452938efe3a6c8cc529184da0dda947c3e1060d4a36942835116420fc4946833317b231dc90787d9103a106c20583c116e22ea414591faa51b2c849468bfd17b231dc2eb8e74a51b2c841f886eb17fa31dc20485d7083620743ec91f1044a31c4069928b8bc23f9a944c19306ed4a1e37481a0a50b0ebc61a528387e247c237ec6fd110d4a0622b8500a4ff17e438581411f2549f612d9250a4f70eac4ba52798382486a888c5b722210e361088e7b101a0e344085277907e135a801c1bd200549d603580b6a49f041c9274ea19d421fa27a1c13d1e853f46208823e827704fc7e84135827604d2939c26f03260df28bbc19522ed49c608e8411245549be40487dca4db01e414c526b8436172427e850308b6050a934c18d032a009a543c3c3075e2a1a933ce9f083549960df921aa4c739f420d52619cfa08fa532c3c10786299292fc5e31fcd04d609a8026a4bb062c01351a78852469a92dc3550e8d49661bc837b24af013413c52558f52207a4a0c93f128218fa929c4c10d8949461a98026871b0c3c1c68238a49f178c11a524d8e920dfa925c18d004d49262e284fca38f16f42e491c709d9491e6f88db3054a3712922cd691ace0a946b950579d4e415c1f552438092420a920c2330462011c3b3523f856236ca91ec35507d548ee2128427095148e60d68238a46f0d541bf5235a3960dfa445c88b0fe132662148c988dfb3b5437e5233803e076a743ce8704d148c63a1863ea45f01bc14a42dd819a0b72916ccc51d2948ae2f6823ea453102c11f5227882a0faa912c1ad244717b411e51cb87ca0c1a8e1c30705a20d228d9c7030e0e18fa7e7c3511f9d45ee1fd82308e1317d428147058e0a1c2431f51798bc645ea0d7c065035d33be2088cee9053146441450df8b8a437a3cbc46b0f2d220e2478882909711ac4254f0b8cf23c2a5bcc06116f144c633791c2a1fb016c8d950a18b9e44c27e0c0631f813dde23a8f76856f0adc85050178902405a7a7c00f1e9d43ee3319178999f01748e54c89999e3222875c40121f940661fa90ea80ab00ac02a4f7b87f243ea763c07d1d8d2a6601a90188a5f00ec297477b80963dea109c58b1531059e10981668d6f1dec35b44b9884212e2910c3f70dc9487e2f88f92a43b176c7f351c180ea470285dc03d21751aae15d86aa9faf01a47eb4f978cfe3e5a7c4c4871f11410e01d9042a1cb01b487250c980f64322427c215109d486e2fc920c9f1719847c5435d86de0d728edc66323b541de0289076a2d317948b44e7380fa39ca90cc21508061e3c37786df0b96149431f52178ba2143c30246e58bb21b9290ac5d307ea163c3018eaf2341484e119919f021948461458f40a2f311042f19178a41f175c8b951f18bb247c2906c41702820932883c3ff220d482e07d9140a41317a4903c5d30c0548160e990389dd33ba411e52038bda069c11e52018262057a8ffc4bb0bc21bcc27651fd8bf204c474151fb837e10541cb51eda3da140a8fcc04f221947de2f18232a3eb1bcc0d051f38f5a08fa8f8c0db044947be2c18c3aa3db3ce403b84fca3d71744302513f80860afc89f4f8b80920c1413e44e189ba13842e5438b808e08a41c58f8a86bb05ac1ae505d80b641727f7ced11fdd476e0278448887300f432984389f7701b40b481f903b53c2e7dd8f0b2125333e23e8489199d46c603d8563236147068ed8341238146c62ae91b09e273c4c142507b8ca600f483d500980d2402283dd04306d241ea8f4c03d0ca63c0a8f3c2b719993cae00e8f2a9ed3425c0f78f690fe9402633c9008a3cb1c943884f758ca63dd284bc653212d478e8f189c502f627628f1c18302fa26fa8f0ccb323bf197c02584e5089147563238436999b01248ea4ccb809a44fa643c3450266057a642cc87190a3232664c133008e057a643cc87199a0a8c6654c8785560ac46644c85990e0a9464251dd8cbe1102355c7330d021aaa8edc21b042e0c6c0a151d983f202ca8eac661060a09e28e9d1d523a6328c439c68110e5474e14f82a123a5475e15782a91991475614f8caf055e474e6508043227d474639986550de944fe17f913e9fa73c547e950698ca20da483451cf8fde3b9250eca0301c6) (ReplayFast.packedGroup 6 0x2e6e47b917512410bce07c802683770d4c0dd423b8bd60bcc11d4ac199f212246ea49d393a6491c0a6932c801f003c006814293a7274c06d80dd15812b2e6848acb1736036c4fe53cd8a2230e29d8cdfd276219ac70049238ade248a9e5c8530a654f2610582090316077a9e3c7d90449309e5c783b1184d26362c58583131944062c59100a4bb011c92e53c58fb248829e1ce531cc211f46954923a76a082c0c9818b004e162c49153c19bfa33ec9d982ab1b8d326e64d8cb2a77f32cc65b8cab195e328c6418c930c86016c15588829653010492e80b8964f2ca41e083af164d4ef60c98052a777102474f4e319c624ee49dd8d4c954b163c55253bb828e33e29dcc1490296336a9dbc071008602da9d6c7e3047938c66b78d3b029a337a714cdff1ae237bc6a78dd71bfa133c0a48481146538962f582f30479388e06e80d915712a962bc8aa49603010c93a4ab7977a288c8c18b0093d32d544f48ab701b645f2684d3ad13f9341668482b305523412684cd0905420ab46824d099c4a0a9c6844d118326062c7a149ff8a2e14244ff4d079c52341c15282b11a21341e68382ab1c4538a67148d35054638c29dac58f0b16298295cc21707f23a9c17a826f257148d61fc804b009e48d29d9cd4f1bfa37bc7008dc71bfe33ec321805b11054ec66fe8dd71a9e405c6f74c4b8af2160c6254bc9961639d45e453af88ce18bc29553ab86a64eaa9d6d17d17354eae0c58170a75307042cb8564a74f37f43b68e04a4a33a9c92883ea9483290422b8a358b06162c51a4a598b1e160c52c4bdfa35a45d4208840f17bd45f6288917ca3ef03f48fb53a58bd6102c8f953a38b0627ba9cec58f27392d3e20891ac96532ca41d88b4e96632cc42c38b348fff19cc3ff4bef8a2e14445f751ef8b1647ba9d0c51117354e7e2c18b62a73b160c54651758bd6102c8ba539b8b8a141a4fcc3bf075a27e2552c58315494e662bc858b17394e5e2f4854ca72b0ecc5115233802e48ca9c9c13123194e46098918ea613142c9844e9fa4423a7c990538f8c7618a43aa538d882a47f29c5c40b16e11b9607186cf0dc94e260e1829107393da60188f689e574db4795863ea58701ac96180b483ab4e0c0ea46c1803e0d5c360538782024e160c7822ca707007c00c8142a4633a6c91885ca9e573cac0118142a70313e4254422787ea175c113522f852a48bc03c8200a6ff04548c7537b8bc6063c9bd521183724842927c3ff249d4df60698008a6f7040c11753798ca23c0a979cf4325e6009a9bbc17d22cd1e7e16583f30f3d4dd68aa919f033947d620091f4a6e710041f553718cc61d529b7c6971be14db6010801b02851c8637d86930e413fde2db8ff6a6d7007c08541b5903a06c63ec935318ed00160da800503614da6352859726cf115c258529787e24a5a9b2c03f02154d8e3748786a6c3101c61a535f88f619e444d535d89760c74281535b8bda31ea9acc6c70e394c462f086e909764c429abc1a126ab30841dc8c548dcb44bc93786e48e7b1cf48c8876286c30d84175521186ae484213dc65b04f54d4e1fa85d70306088a912c40f24494d463ec8222a69f034c275534d8042004c085534b8092011c1bb53498eb631ea9a3c3ef05d94d161f782f0a68700340cc466187fa19843c7534186f601341bc533f802e0034086528980460054084426d84da4a2281dc03f2075317e34e845909592a6e1fd8a9a954f4ccc02183769537064498f91408b2316847038a9b0b22162462f4a9b954e161c54d533d8e163e4a68ac2a91a294cee91e863ea6730b5c078901ca66f115c952c5f525494cd616b9144a6670ddc3328278a6631c34387863ea65f073c0e48026a65b33f467982a519e14ca66a38d5119b60aac994532b8b76130c90953299a8e354466d8d451a9a354c017864904d2123c768887f22614c9e2f086e91fcd45968b29320a2ef178c1fd9176950f2a1c62a53258a4e172a948c3fb032a4a4236ac5f91d361b52991c3c318a94c861f7841aa4970fec10a85e320ca213c7a7924b22f543de2818501098243da98fc6650c3e0dda332c3770cca0dea98ec41507311b5e2fc86d6a63701ec0ed46db8976140c38186daa2131054884522786a2489a98cc17322a94c0e1bc83eb04ba0b2417652d58bda15dc96a525989764c0a330c3790cc2496298bc5e10dd21e3a98ad26f05e1075603981d4a6270b2c17553119fce139c987c04b1e8906860d08c5507862ab2986c4cb21754c2e28c8154a6131a5c39153078bf23a2a2a8c75b0a4215d40d685508f371e6c0464d13837e0d44969868b0735341668282af1a254c16969905907351b6e28187070c7e1b6c981c66309cd4c063758792a5ff13642d98536a5fb1d6c2908ee98bda3ba297dd25323314be606d8d4ca5ef1e4c3c64b958bae2e5297acf39001a3cba956c0b3007e4ab2979c1bd20354bc608a8150a5df0fe48aa836f25db179400483030f1d4bae2eb83f1172b05ec1114a9183861b9a532ca65172a0f1454841a183423152182c3f906ea0c1411a52e982f6459a973c3f90ea61bc43c452e5802e0a52971c0db04414b862e092df81de034296ecf4320354b6e22c85008dbb1b7496cd2530c7d4b5e25d92c8a5ab148477452d386a20e5a968c5a1085e3932967c4db00e63a0a966c3f9032a040411640b3807e)) (q (ReplayFast.packedGroup 6 0x4a4c3c74ac18b4246342cd4a11803e004408649ff89a235324f5c16d0331277e2f2878e801f1cbc00749dd80ea42ca3bfc25504b23fa2223c5d30ba2277a18ac4891c810ac610b9226832b341c4ee40cda18e0bf42754053a4d208c2007c19507f2014c375800f0976178498b84e709da1d4c223400f832a17ec3758053022a1c4c39b833d06660ac40078443019a15bc2d0916113a64bd418a89ea819b003c2218115019a45844e992f513fe47bc5088df31baa35349d284d1273d03363bf89d313fe284406649ff862a37ba3bfc3f925da45541ba89fe85630654199833d0e6e17ec1fc8053022a17e409b82b10ade16842cd8e8b22c2462c8a683e115823fa4069810b00961dfc6f88cf9248e37542448aca958317e464c813d026e095413792350376009a158c5f9193204f409b8bf1158230e4158898d246a080c0e0915c98730954137900304112b0656089ff856228449da8df1247e33e2158ccfb1bfa37bc6da82b113fd2b0608a90c7257210548a692bd276a2b025f8c21707f24bbc976915500120c043a8926906ea105412b86331a0a1d8c7324bef81a62f261f882249423316451a4a098ba2173c6214a078ba2173c5f849eb9e66281a4eecdef19f637f42478fea862b49cc51f850913d645d4515419580a63a3c0ca8315053e014c3898ea322c2274c08787350e6e0cdc5038bc913b9281e6fa8cf91a9a37546f88df300561344244866b20263ac48ea41bb8a4e06ea4eec9dd142228242848a06942328fc2848a2b277628424eec9df0a1227725e4c5170a222fbc5e48c38a4e7145c2888c5c862b014c7478314a167453482c90b2862b0654029811507fa3a8c39a873706860c7c18a831b22c2043c9df8ac10ade082c95e83eb13fe0dac1b78df11baa33e46fb8db3092220b2935c1c725a548d62fc8c991a212b0695e89ff15962b046f84c598a2e144454ac58318b1065602987130e6a1cdc91a83fd24d60a7c2fd85a11d4649cc08793b1146a06546f88dd51be633e46a681f50922134454a527387fa27a291ac73500a648d41fe926b8bc24c448c29316a46b1cdc39a85fb00a616841fe8343063627a495e810f22fb4ed49d94f339be20acc67c4e659cca27fe4ff93a113f93a8e75184411dc2198c1be4e8f87fa178498893170dd246124f4c5e524811dfe3bf8a390a1228fa3bfd17d0a2e31720cac5110a2e31642c28a94819b47bc9d28a5880a7014c19e80530d4a033425881950b2e0ff42b784ad0c2e0cdc3bf89e9087a09b44e98351246927a67a293288eff03340ca83fd0c2e3a3a0cac5fb00a60ff439a80cd0c2e1e3c3a986a5096215bc2568337022a167496484bb0892065400789d3232a1dfc6248a3109ee45f23bfc3af1e6513de5848c4901b628c2066c45709ea014c19b87350bf61dfc2b78f6d092a139c8b080cd13a648d2066d16109ea1254273856f07fa116403b84f7084e04541a88e8b26da050c93580cd24a60fac8cc84050f1e17348d689e916d22afc74f8b38a46b3ccc1d78a3123262c24835d183178d3cce6148a2917822f8c73a8b048eff014c22b83370e6a1a9414f846909663ccc105877f06d60d4475f82c69e671c4c5528dfd1bde38046ff866b0d6a190c34d887f0a0a1b4426284cf1e66043c6a74feb9bfa33ec6ff8dc71b6a190c898802f20d51dfe1fe826d1fd61dfc3a99329089241947a24feb87fa4c5c3338378908f14cc423882093a7174c2e885cf16211a3e028923485ef15e42c18b6a84e72dfc5a78b2a80a749cc1fc89d300a6185c08a86eb0f1e1d4c3a88737095a12c49948273089215bc19982f709764a9c92984fd259217e47f58f2b00e601d4347876506a20e5c7ab84052536174c2e78acea4e7014c30b89d324e63d1439b84ad26530ff49e9878f1fce1d4c224527393a6014c30b85fb07f61cdc25882331d221d9c96b859c934715e42c189a2a2bb15e42c18c7493a7014c4e983f904de1cdc256804b009e3fa41f2837693a7014c0ca8737095a10f4025804f00a21c4c1af837d0efa0d0c18d92bd2652274c50050cf80260054138c3fd23321e3a0cac617032a45ea029c5fb084e13d427b807708b2115c39a873722ba04541fe805324e6427c1a190cf0ade3db424a84e71e5e09c47f58307042e4f541f084da84e30ff439b873504aa09c417a86dd0ea23cfc3c7923d0b721734202925b0eca3a2c95e929ba35a2caa867c42700ee1cd439b915d08ae0ff40299273219e12ca939c139063e0ccc18a831b1e8a4efc92850cf87fa1cd403b84f709ea109c1a182731fd6085c09b927d06ee0de43bf8ef5219d09ce17e928b0ccd014e1fe845909ea109c2fd8013267612cc2738f6d00a60c7c1998315251a4a6c08785bd277a48f4139863e80a7064c009834304de014c17b9253233249ca99dc01307fa012c21f805127ae0d0c18f831506364a349df933aa7af0ff40259235060e0b548cc515d87f61cd422b845909ee13d421385e522ba1e3c012919925361b1416a8342a7ab04dc80182431d4d4b062e985cf13c1139e2f084e686a70d4c96053d38dc61ba422452c186aa4b029e8c3fb24fa0dec1bc825524d14f3e2f184e6a2bb08549e785e522ba1e3a9e7c2150bca172a459c25504ae0b1a456c8b3078622b2558c0db15614cb673982131bca33ec6f78e01216e353a684d34b0221) (ReplayFast.packedGroup 6 0x396a694cd371a6611cc6944d0b9c4e0a9c1508d0a98b7316c72d8e3f08fe397a62dcc5b1c9a11ac7334c5b889611cc62d51a781fa13aa48fc92924f6260248ec91f12420e8c48e51a180d602d2792c2c11e492b360178acc9e4b0bf49214e498cf23c92161c2c31999316e724846d1cb528f69338e70946f316c51b85091479316e28b851118b528ce28a851b1465461600c9342a2fb163c303516b8b9e17a48b38fdd0c01451e0d2840f1c493e3e7c7823ca19f1c7c3d488708b4f169c30350b58dbe42d281dc5e90af2180a362c07523551a2e3628500852f1a2c14b500788024bb22a8c5ed0aa140162ec92e29e9f08547a74ffd881e48e27f5c15d20753f461fa91a09eb304e499a4ec78e1a4a32588c02f1b650d3e155834e8c3f179490c4435883a10d21c9c5e3230909ce2fa916a842701cc7fe41e7883a079a0cac07b228d03e658985711621003e007833f0e5e1cd41fe800f06720d0439b80f90e26084c0ca85010c2e12c42568115026205647f3856f20ee3d5c139823313a506561af85fb213e3db422b84b3154a41dc0ca421386720d04389835f0bf6168410985011fee057c84f8e65257a1d4c9da861f0329084e2fd85a106720d04096815904264af48be42138bf616848e08f59213e453414c86170c4618b473282dd101e0e4c9248213265a37f41598cfa984f10242038be297bf346c2408d3497370de486083769597007c0cc4a418a06130c08849fb87ee089207cc72f01f1268e20283ea924712ec27344af8bd62caa223c0ff23fd0e560c9826f06ed09e600b800d022103e6007871306be0ff439a873706820ce419f82790976139c2f093171fce03e421290770ea61d440ac8fab0a023e4c384846925b6427c24a85f90ec229044fd9007263e341492989231fd509e6223835127220e542fa916f038e06ec64c9161041208044e982790ade064c08a812917be009c12a8d0517350e56223939106a245844e98279022a04b409483950416064c0c58bdf257a2b2c4d19399095e009a5efc25720090e5608a85fb22c2274c9c883510ade166c1ca8ec715974af4139439587fa185c2568e650cce0e5213cc5fb07fa0d7c2808ff702be109c84f8e652696342498f875304f200840648c2724a646644918fd10329111e223916f27260a5420c8bdf159604a40ac85f5193206ec1fe93bf1d4e009c0c9820aa167160c55d4acb8bea0ff42808ff70e1211845654bdf8bf64e4c20c916113a615bc859811517be2c9a859c5f507fa3fdc3848fd1159717242608ea71595111e8b083fd088e17e409891fd2402140c1ef8fe989863422613cd05269609e2223d16113a6457416d860310da21dc3ec8823164e111c5bf8b7b08224c845cc4bbd96121dfe5e392211891111e1e08b09184e0ec49108bbc872b476c1bb41bb831606ea16dc5eb0bd22dba007c5fb001e0b6c39785011eda1cbc00785010e6a0b6c2fd83950976139c38484950b350e56397800f1fee3a442fd800f05b61cbc39a8fd11fee39943a8875307fa140421383950efe111a7e8c50125b611842cd44478ade043c7188446969f04745a74f338bd627ca75fc40b2405111e22389f31d7e17ac8c04ebf941a278c9108a3e931b04747e842db85b6003c389835f0e5e1cd439b833d066614047fb8427213e3ccc10582090326062c03d8f2d257a3afc9298923884e39941ba8fe9131a248c23082709fd3109c22c8457134609c2799c2db06660cf4397800f0a02427c39b87350e260d7c95e8ebf276a115c5524ebfa7820bf40ca477f8efe0b52560c5f50ac90b6e39782da93f712c422b845b2791248e73989fa85b7003c16d8737041606444918ff70a021cd47328753218244ac56049238a02109c7fb820b0322064c96d84b30e6a399449193289d6316fc9cd4e2980f6119a61cc017001a04225f8d3ad0c09290612d8bf093f70b1c9cc48ad8096111216dc72f05b51b761ba8e6485b71b7416d48838b1e162c54e46dd801e2a942fa8f930a02290423084571c62043c1fd8ff704661404995933f0d8b1c2423342db8e6e003c6fe8cfb1ae237bc247814b056622b416d8a2b0786272216dcd7119f6015c6f78dfd0a02109c7fb92db08b612cc16d877d0db90b6e70083fd1cca37fc8cc864309821b1444182db1a9e014c94a49c193f60f0c4e04bf187ca0d5496c4ac1821e11047148e311481248e084802101924bea36ec6e925b62fc425943958e5e0e52347c68f08850b5631f82d50db90e5600785fb1d622b041ca477fa69a1dfa1cac00f0a02003c2fc8eb1072a469c39b833d0666140c61c84c320364af403d856312464e9a758c00f0bf23e4c1ca85fb25b6140c28085bb0982130c1fc85f9042e1bac7328acb219e1d4c3bf844902161cdc8b08f6d09653a3e3118466872b1cd41ca4bf187fa4f4c3338013009e48dc8cd48b387ee088a1cac00f0bf21cbc28184c10b76469c39b82170bf60ff473287530ea20e54459929321ee4b6c2cd48b3842e22cc753841706850e5600785f90e5e140c2dd8e650ea21d4c26085011f26469c39b839520363b042b1834317e222cc87b8213274d2fc61a18c3911660b1c7408bf09ccb0ff43c7439589664b6c8678448852f0e5481c82969a0f130c27f4c5987be0f5c1bc4c399d7e48147394bf187fa16ec261878f20060dd41034acb87fa)))) (q (q (q (ReplayFast.packedGroup 6 0x1a4414879724a53c5603782b91f8d0a5682c839b05293a760b481f900823fba74dc1f526bd0af603782bd1f8d397e54c8f1521a1346e15c909a959b016c5664d17861a018472f4cd18cfa1d82663c04100da07e405a4cc38c461d8264cc16d1d3a0f5c1184c89842e177c78c8f7909b52b1620583f10ba6297e9338224936f05ec11049b389da47e476549ad8a363bb24c5c3e507b60dda179c0c11f8103b600a80ed05e524be00a80f51f4524565628a5e8c6f477c9b8878e8c6300447ae442997aa161453744278322446200ac637131624bc48a8631136e005421389ad0b9e10a44d9857122ea04542804429802a10a496446378c6218da422c855108927fe28d85a6937b1e4c8fa499f8a36181a4ccd04d10d91ab61a086ac9323003c3c9494b855a3da2497c015084e10a42fc84fc91eb373c70c830d1af123a63ec886d22f9235e1fb8b94918335546dd82e91c2122e67958500916f055c280463b8b1e180a31bc429002a109c27e85f527422642318c0151931050e6448cd8802b050c4db80150f22050c8a489b6877f04bc90241439316005439780150286267c6fd85110a1223044c88cd1125e1cb49d380ad077e235a0a1c143002913ee26684cb1aa510962059320818b102420d40239baa27fc6f94015937a18c431b8711084e10a400a85f1247d005627d8145018a00542b786f7085210944db851b00464f3c314c6c70a93433c30344fb818a18c431b8711002a15bc2138429084a23040998ff309fe13a42fa85f101a603f407f89b71366252c47a920907ee174c9e3886c818b18c406284690c521a9c94680c58c6e18c445c85f1136e13ec2fa85e70b6e1c4418480150ade109c31d88b7028a26644748d171af64a4c6638cc31bda21b43b08e210cea3e9c06288130a9226ca68bcf231171266631b8629080643e437a878f2696167245bc8b90be226dc45b88cf8f2637ea45cc6310c6e1c442138429247d1b961fb86e48a8b160c303401d9d4208fa00ac6370c621c4476080151a36151400e89b7137a267c28786370c621c4468d8309119d15162138429084a178c25584e901fa3a6c8aa85f521ca230400e89b7084e26f44d9851b1bc637bc2a28da2802b345c00a89910c6218a42138425095612a494a80238852109401186f309cd008e2148425251217842744015803a26dc68d92a7116e008c00a810b11ea267c97c88c0916f22dc45c85111331233e6f784271bc600744db8d170c6218a421284ab09524ea435488cf053e0af429f8dc50cf201a47b853a98c6218a42138425095202c435453a7884e109425652ed88160fc420d48b78a1e22da946d28d084e10946ea92ed1bc528de2e983f11c99131e263884c946728dc2878a32a743166c68b539fa78a21b29cdc59d1c0d4e662e98888a71f1ba489647e38fc61802474c5d30ba223a29a5ce91271d233e2c78579119d4b8e8fb90f925c54d0e8b487350f1d4cee2eb93358e9a3a62996c5e5080644b4943932c8f1310043758788a1e7100487941438bc2050a996c6eb24254cae9a993298fc214da277c6c709dd4c7e2178dd4a5eb178c07e8234a5c71bd489651538bc6454a96cc3fd06f548ee2388cfca2bf17dc9d44e9b842a179474d4e539d5e181a45bc51b116d380e70183671b6938e62888eec9c6f068c7374143885210948af401d803a38dc97a8614803b38e42f88427003a10a401184ff1932394c19181429ca718dc64c86311d821c4271dc5c30c2138e671b86310c52109c21286a70d5202bc2554e379a2e48ec4c84d1b9322345e68b8e3708e64b649718d1a9c6f109496c84271ba5346e21384251a3638ec2458e369a3711e42398e429a2f345c2128e391ca60b1468d52fb8b6e08c2729c4271bc938e62138de508d218c431486ad084a346e68d8e4108de398268dc47508d6392a68bcd17084e109471c8d1b1a4611ac6954e39884e10947298477090638e2729c427084a39042388e5297e317ac2078bf0a54f18a43188427084a4a9a97ac72b193317c464c52ef8be2172a96cc42725b24b8c2a352ed88de37c2971cdfb08d218c431487370d4d4b6623f846b1bc94a362138425251a374c23a8dd8a51b11ac2408de69a2f4a34213842525b2345c2398d18a5b311fc2368d20a51b121c94652b986a20fe488c52a789564a54254484381b6210a668c427084a334294dc7db10aa14d2949d2930c05376e2678ddaa52b02bc35452938bd226ca946c427084a123423d8e369e573f8c7954b838c4618b437a4ac582fa05e45674a5f97062b140bd8a5ea4f7015c0a5848f01153ebe02c8faea4a7192434d4faf805e07a4156808c9b43192c7d74547a4a637f46f784751bc9150e2a18da10a8e37aa2a1c5450a86369a929d2531be211e46f15253891611cc6f34879894a196443c52438942431a8ecc06d23b1212e0318149109548fe19184fea473018c7ea4faf806e3eba91bc3830a7e3eea91ac05d005a07bc0464091854e0242369c6b50e2a1b4a8d4ceb7235239ca913c05903d23c4a90cc0311df947067dc808ca01b4034724476782b21d9a8dbc051236d4346015814d01153ebe26884369e2712248684f0b8e2e1ad417486d29cbf19bc7894e5b8bb63622726c40b0bd63bb271fc2a11e15389e03680411f5d1fbe3f790b89a5334a47138e5f08ee399a713c47b091a) (ReplayFast.packedGroup 6 0x57c2808e0303b602b42334e038026006c0e084570171370e2ee8f309b630cec0ad8d9b8c6618ac12b82550d5234144964d958976009431e8ecd0be23cdc27084fd0aa614aa6b8c25b04aa0fe41bb4d6d87720ebc4b24d4f81b2036c49d48b592ae241c08e88b499cb16f471d4cdb82623a324b4c25704aa34124add1f70de925662f59330926706b497e48eb8b9e23aa485c40b080e23fa470c3ed07de24ca466c585247d230e47088c311992386470890b12d123262f2822e812302444b28973076e23224a9c29f129b18cc31586a8918f120484c48c3918e060c461490b82f223aa484c2570036009412d81d7263a076a481c40b122123860bd817d11c123f647e89031b36120c6ca490388e211dc6cb48fd99ca338c2358ce69197237406e88e69173147c29a45738026008408491f526990e961d283b512e5024604883a70746232a048c8c7075a259a003c1450026006c010937d278e001c3a480910ae6466408482c50ee635422b9c96f0122001c9e3937d028a004c012825500420d7c2b980b1117204249e883d7033a23f245cc3671a8915ce0a2801b04ae096c0488013016a47ec003894d1e02071c2b98413278115ce12a87491c0605149b688b912a60474481890b0ae624224a9c95312b615cc4ac494d81220514009801b016a0954003825704b647ec0a28f4126da22e43a68959023a242245cc3671acd02469e3814504ae096c04883971e8210549b68d70812309549e38257058e001c14f937d00360e0c45c8d451a8e336c3288367005e09a43f687f50ff21ed477980911a96356476f85631a9e11a487e48b9828a4f1c12a8257058e004c0108109021a22e4352821508064efc75348b984aa095c16381450c6618ac00d825b0d4e0cdc39688b9073210549b684bb0d1522e60a286390c6618ac31e85631171001e9e3937d070625349e984150826001a47ec01300420424830810c800f05149b683d711fa001c3158013003618f401087551ada35c405a81910212353c3bb82c51aa135c60a282570026095401082c7068e1ccc39b8e31225a04226b6c14504ae09546b682c70d4a0d1a6b6c2c500420514009802501620664004810d26da0f5c14f86390c66095c1a38713250e21943c881a11ada35c46d88dc70eee37226b8cdc31ae136c62348db11bfa370e9d88aa49b63192468b87771c0135b612a8ff0800f0f5c14f81450c7218cc31582570026006c31e825500421d541af93d5021204341159065098a4f247868fb308d2129c24e83470e264a1c43287910b3a14fc0038daf201a36c2003c007201a4f5c6b640079b9237046e18dc51b9a19240038f76a7af40346e98de91bce194c68b53c980420514009810d04ae095416393c9068e1cdc3c653d580260094004819903fe38c247ec14526da004c12d825500420ddc8aa81091a8a34ec69e836511f94f4e4a6937d028a18ac00982590c7a00849e881091926203a9e8c21504b2096c20183ea929b0514009802126fa355c084810d1976100c7539317277d23f647e811d12994f260a286e9068d4f1e496937d028a4f1412b825b06863d0400980210212095c12a92bf23b245529e2c25704aa35141508d46a7830e64319863d0ec14df69be8946996732841748cb2a77f104c1a3537da6fa0364478432d88260cb29dec0dd01b62b8a9dac07300f63fca9d9c017001a042a9d8c5f508ae3d4297ec57525f94eb61a886e6a697005c006934a8b6713542d98534a16b102c931898c85b30b6485a53a9834e15ec71253a78262406a9d0c417025e09128f5c51123d545f628b917ca6e314442e88e4ca6bf10bc6f0534b8be6400c0958246a663160c91f532f8b42381a995c57b0c054ca62f4923ea62b144430352f98af64822979c5eb13194b7606c9315230d49f68b3927d24054b5622b8ac0a54f15c429086011fbb3f7429b413985a203bc09c9144a52b39ec7375293a652088a946c5d703064caa944c1a725a949f642a87e6a4d3120c72f51cd805e0a8c02d91cd050d47268e490548137029c04d8026a35f00c4241805b235d499e06380470029431624390c4a4bb3a0c1eb8232a4a717742f98403046234348cf8fa109b6031c00a419b8d061e3435c819aa4a31ae4342863ea49737e46bc814b1a011f0e0a787c3044948fe2e78602a3f310f408184e8a367034c363921ca33b176c30947158c8e19ac38a84d12131466e02591df08923a16331878e802b00547424053802a014a8ccc01527a10b5600a82d484e300541385125802a49f2688c0151a21445e00a9250a20f005492e4b29802a2ca287bc01524d1436600a932ea19f00549795003802a400a84dc01525b941e600a93308db7005436d506f802a492a82cc01521ed415e00a91b28daf005436b413b802a04ea7a1c0151e85413600a9124826b005409a4fd3802a415a78ec0151e393f0600a91068c3f005430f4705802a1c127d3c01523393e8e00a919a9ef300548cc4f71802a43627b4c015222d3bc600a8ef0842700541094ecf802a3b3a796c0151e59066e00a819a8c7f005431f4027802a009a7aec48326193cae337805b055a00bc79582871eba0ecc0464f5d8c9241bc3d84f2b80b61924156802f0ff6200476887b504d20ef4046476786061d9a1a7c05b069e2b32788c14b1e2120a602690788f9f3f4c3e747978cf2)) (q (ReplayFast.packedGroup 6 0x260c49b88c50d9e0ba44bd91f711ca27ec2eb897c918b09546dd8e1b1c2222f63be8e1704b609541b3837912cd0b9e12a8dbb007218e431588bd126e0fdc17388e512b6384245ec0390c7218ac12d82550fbe0fbc470915523ee0de48ed86f5127637d46ee84cb1c2122d631c863304ae37444328dcc8fbf0fbc1f888dc8ae7119c280432d8ca646ba0d2c0390c7218ac971410b8a164c7a01cc8bd000f261c3ef810b080617940a280210072069411b800724260ccc196936d0a220cf445a8d51124d001e08593d10012069411b80390806179473c9287000e1064397831f1a85069601c810b08064f440d2832d0a22266c73c9287000e106439786e90bca08543158013004a18f425d85f922563f8c2e58fab08ae14aa196c0390216100c2f2814504ae0954010832d242643ac39b833d248e24b2196c10b27a2101473c89472642208442486070b0626a20d2c10b27a2105c48840398216069401c90ea834b15cc08593d1080a001c19688f9126a250c28d893d0b9e25bc5f89161034a2312196c0070ae6042c9e88405028a4c8440d8e7b007237ec196831f0642146c4ca88d9121900e601c879291b348944bb457382164f4401c8145082e1e4c196d0eb068d042e4768ec112021f7c2b988ff11de236428d810b065a24fc475436984b209544d7432d81a61f7c2f5857311de146c476825904aa0da447384010ba2485c18393a510e21b1c19781150f521c7c46d86f707560cb4471410b91fe051401c857300260084483893f02161e4c6ad493f92020fbc46e80390ae626f2483c8ff0ae623bc48088d90fbe146c475c8eb1c9923fe48087df11fe2b1448848ff92021f7c12c825501a6036c06c892911fe241a494c3f1081617ac51b841b02924982480c7df0ae6096412a88e51202260c2f5851b22fe24dc200892901a6036c6cd830692531f7c2f585731306146c472917f126e174c302886d0fb2089411083f502e635c44b3491f8bd64bcc28d87ac91ff23e420089ae91db23b447f8091130d23fe6a5898691db05142b988ed23ea0d1a476c0390ae61e4a3efc039034225ac1dc89808ae700e40a2801304b2096c0108573066604243ef88ff06d2324c19b88ed07fa0fac20b8d4d0a22241c4738ac512f523fe2b98333028a004c0108109264d23b60a280130042042400393c512391f7e0a280130042042412a88ed034225ac49f80d91a8a0cdc12f89288ae700e40a2801304b2096c01087df042e23fc0848573269a36c420086eb0bc2200c1f5872f082a247c315863d22563f8c2b5800f0ea923fe01c8d57264e001c1b488ff121626040d08975074625aa485c5111a9923fe4b289928fbf05146b68db11aae1f7c99383688fbf05146b68db11aae001c9b6803904ae351c69d8c91192a4c9c45a87df023a25744a888df129e17ac941890b07123e3a3efc90111f6236447f928312160fc418583850fbd36c60098021067a04226b6c14526da004c0108d6d021215cc9a684010bc21cbc6a14d6d828a0d0c6abc25904aa100437583069aa3095412b92450e6e35ea6a7c25704aa35146a38d3b1aa2355418682a5123532de6518c9d061a32da6a5c99b252e23c251ec3f1147925be2f58eed07da25ba4d6c3ed1359350e374912b250e00e4315863d0a0215ac31b89a3801e06824b9c4030bca4d0a4b2c93b12f6239c4ab88d38ba639d2465c3f523e10e961d28967075625923b1c25b04aa3eda01cc1450042177401c84030ec644143c8928724251d8e4c387630786234a3cbc5931ded1d8e01c93d1028a1d8c3cb8417200e0d1a3cbc0390ec61e5c9e88419200e001a3cbc03927a2104c4c3803922b235b23b1c62b0c7a45643aa43699a9e232a048c40912c100e61b4803922923a8412c82550ec6024420083070de6266a048c00701211d8e4cd83fd0026009412d8255243a1df40cc837e86d300e48a48ea122420da41fe88f101b61d8c4c185131a990da60098025032e024412c8255000e1004183877d11e2036c3b18d451aae34f41b489668ec7096412d80db252e324c4d140399d4244842ee876321ea23c401c87971e6e266a3cbc62b002616647d58ecd133500e6319862b0026006c0128ef701b616640cf8fab0d4e119c12b82551a8e35146a48d511a96353401c8653054a12043cb4763a2923a842ee86330c7a0ff47d98d430ec63c0476090f5003600940ef88f112e6266a6a1c3fd04b609546d8921c92e7095c00982590036008406d8d47192635646a19117071e101494b89729e033a848a491211e013ece1fe825904b609540038db1060d3c061fe814504b2096c12a83790efa0c1c1a3432d84ae09641964ea1828a004c010810902161bcc31580130036009431e85f109763cdc2738fab0b26125429591c909bd26be3798306932b146c4ca85f5135d366e379897a932b3e4c288851b1329360608e8ea092430f5c12c825506763604183815d1b3523de490892b11ee236c4948e03124d3b7e7088df50e36382a6d8c77d06f1360e12b82551b9a36ec1528e0a9b030c0c6d8833b0c7218cc4328ede9aff095c12a8d811b1e360c6bf4edf8c6614040af8ff700363b7c056846721ea1e4a76fc15f1fee1404009801b0172127477b87929b07362c69e8d87238a360a746c3f10bb2088a71dc5711c49380e2878a3683b7406c319801b004a) (ReplayFast.packedGroup 6 0x383477287f50f6a18648648da703c63eba48ece1311ff1df471048eda1a237e245ec64d1c2520c601681e31c19193638d8df88c3300b446c8e0c89c720c491a41f19a7e373a0f1c48f1bf1021e4998d58805b078c32c81f1094200b46809081203d00b66c881e303e237e46bc802d010e408485540878cb24292016c14b005a015c14f82c1057636f46e788ff06ca021c3d881af1da2369c1348f5f0c3237ac252c4771e2107c60f181f11a02080e8408659094a407a0f8ce0503c635e46c8808100ae00b40f88203117a0a7c160820b1b7a0d946fc924b091a022433b87b11bd63b4424b826913921934271815e917b35e40408df92496123433b8deb1f2e1cdc710467780ae02243d78f071a7e42746e78f811c31080e6c88e0503e200b40f18d7900ae02041018da700f601e46f58dcf08f6492c33b42039b2238140f8802d03c635e402b80810346080c45e829f0576373c0d7924b010d22f60408e050ffe36f445e8dcf00fe0a8c24b88ed14c122f66bc8057010201f46f58543249611ec7df47ff810238146bc8f251ab2051c49e85690a86057c4e641e39b222474039806b00ee01d46d38d011bd6373c0f1802d0ffe36f449a8e05117a11ec49f8f0f1c9124d616084a1204a388248ec91d1b7a24d49218e04926b32fc48e8dbd127a37ac8618dcf1b2224d4680802d03e211ec856893f9e4a356402d8089029a37e249ec497218d24d625290c6923b24747698dce9267477c709491d869e37e23ffc77b1a020a8c0178659001a01cc03b8da71bd646e486d8e04869f0d3c706877b1a020a8c48e846908ee12346f58e05115213e47c2855d0a7e38646c887ff1b4d24761a78e0d0ef6340447f82a3005e016c04687b10f5e3b4485c8e1d123a36448608497121924761a78e0d0ef63404017805b054623fc04687af0f623b441b282690c9a384c3998893121b411c6f548ff83ea07bc7028f851b211dee035815b058a419a1a7c34f1ab2031c0ac877b1c261c6c48e8d0111fe122c48648ff80d6056402582a50cde192434d887f10fa3b443fc90471bd6126405a8ee5212623fa48ec48f1e550d3e08a8cbd19822444680805b091e05348de834e92231ddc486ce05120f3dac480c7731c3923fe6c881f91b4d23be27c8d7889c7138c70948ed891a37e2475c4831bf1238e6ef88e188d637e246ec67900d23a743fd8833050e48dc72446d38cd61c6414f8481202621fc75c8647118e42ec0188dbd057e34021b8c2b31a010db68148e1905720abc6de8043227e384c46c84a31bbe37e426587731c3a435c848837106da3644553803b05be3bf475a86d291b31ddc70248c59cbe252c6ac88c1a4ce364245ec07300ee150a445c40313bd099e267864d04ce222c78548ab9fa23abc97c4899a1b2486a3f9c3f11dd51fc637491a68e9f178c8fc4747881e24ca39dc5d7136d1c760c1933a8daf085c95146d58566489a369c6430da50e961d2891c8d9b17ac67742e78b7e0b9a1b4c40106d11b0602091d88d1f4f4492942bd894e0af2206c47524710e36206838c8b8f085c36a4435807610d222ac2190d810f9e2fa905887a710248b243c9a3ba1a3a029c3fb00a50b5682b82d486a70f9c1a940cd85fe03321bfc31b26b90c46319904c86170ab47ba42e78b8e437a172c25b0dad0b8e1ac8746820f100c40186f3020e493c86b91c285c317d499e424f86ae06e47a0416584ae374412a8dbf061a35ec19f834102b605646818d5b1bf60a8c02d91bd122e383c17487331c29001e31c86331e4e001c14f894d1b05001e01c8e1b12420b8467f815d1aaa37d4188815b1aee030412a8dbb006a22d403086cd05ce32e465a8007080a0f5c127825b06160c7c3be8e1707920b94171841b1022207445e873b06c61f643f887f30fea1eec44c80e50e9e175c111817302ca0dfc45587a0879300d41e9431f84aa23044a18917058a3b7a188c6390c560c7a170ce1b04aa36ec3668039124222d400383d70c7218cc315801300420a8c18884550072386c49080d300120b8449b82e307ee2392170c0d3001200e445a82551b76386c490831105460c2c1738cb9196a1014170431184aa36ec01788b50546386c36680391242001c31c862b1aee05646fa8d550622030c18fc4c5099e1bd47084311807235dc0ac8009063e0b9c4068e1b124232e465a840506222544170c3c90fbe2042061c2e101860f4e77d8f02879309546dd802f116a0a8c70d86cd05ce203401c8921080a0f5c1e983c90836207c3d488c51aee0c4418f815912be24c46aa82e9117a1c743f687f920b9231612a8dbb0546386c3668039000e18e4319862b0026008446284559aaa37d422a86f5022238442f291550f1e476c6ee84cb235d11566fa802f05461b3426285e108aa46bc3c78e111bba23647058edf091e49ec7e6913091b342f444984691f2237a2462c115010200e4069815e8d9b193432886cd1c210c2e170830b122e0cd449848bd84ce09a470883630d9b1df470b42e39c3609546dd83d7117a0b8a22ac4c502ba139467f8ddd054646ba171c0391c36248449b898305ce32e465a82551b7622d4003840507ae18cc70888c10d9a1b3c171815d12f620446fa8edf19fe178415191af0f1e377485e84a1112638046f4838508a90b9e01c8e1b124209546dd840507ae1f5c40d82e70836))) (q (q (ReplayFast.packedGroup 6 0x3d7c486405980fa36f40168dcf054e016c0008ddf006202040438d791bf2492c04580591b4e21d40d784371b22132c1608ccb1c2501660168dcf00b60a9c0008ddf010e01646f580bf00fa36f47af8e051f1238740738d910f9e414c32584c51c260bfc7de40e78582435a043c0591bd601f46de802d1b9e0a9c0008ddf09f237e470c86732126369c1608f251ebe356470284cd1b42414c7098ccb1b21016603e8dbd04aa00b46e782a700b600046ef803110ce3f5c7798da706120e0c043883b0f6e0164046808b1b2207840a2804d02d2039c7a181d481cf02049254087805a07c203ec02d1b9e0a9c02d80011bbe01d44a58d9100fa1ec475c8ed123d20b7c0438df881cb34fc6f540bf9b9e386447a90ae810f00046ef90bb098a00b46e7805b0062397c7ae8d591c26011c7de87671c32429c6bc407d805a373c02d80011bbe01d44a58d91054e00c404090fd1f5e02340458e051b4e07840b48f5f1bd637e492588c5002624247f7853f1066392203ac00111d6377a016c2bb005901662389234805b00b46c880011bbe01646808df9090601f41858dbd00ea00ec7698f251af2356402b80c1099a02243d88eb90f7210dc072861d086901f6769924a80eb0164680802d03de364202cc0011bbe00b46c8803b197e42140378dbd23560c2402c8d591da635e40608df9099a05248148e1900ea039c1748e130d5611a424f82f31bd501d626686530f7a1eec446882b1e162a6470984690d5501667698d79007e37e402c80751bd6127c7f540759b4e017c0008ddf197e42146de86530d024abc1c1806f005a3644225846b00fa38142538075017101f62a181e680eb00b46c88681040a01d42538f631c39016601f80011bbe32fc8428dbd0ca61a04957806f005a36448708deb08d63ffc0fe8e0500b214ba03ac0011bbe11ac8218059904e3c1c4508055a0523862016c68104ae32fc016853f00aa340415e806f255e01048118e052356104c2a1816903f21b048728391004e084c74182d70b820fac0688229022501566fc80011bbe32fc0408031090601546d3805900fa36f441490d700ea38740f4924b0c9e02243d88eb9086e132c2668e1323ce356203ec0551b4e37e40008ddf090600c403e8faf024e387202acdf90d02095c65f816900f249b44148309017e36f402a8deb1ebe38140fa80870002377c241803100ae052c934808d1ab21ebc02387bf1f8a009a02accbf00f220a46de868124da02fc0b480011bbe37e424180310102095c225805d24d223146ac8d792496011c02a808b09561ec40fd8fee80fb3ebc15687ee80ab37e40a580011bbe120c0b3402d8d0200046ef802d1a0201547698d791bf2492c241807d017e059e4fe83390d560c745cf8e130e2e386203ec0011bbe120c02b8031213e49b46f58da703d23efa02ac02d1a0232fc23480551bd6126c03e909f1c0a20a405f8dbd1da600046ef882d1c3a34046fc924b218a049e3d88eb91eba247202ac4690002377c0168d0100621a0402e80550d8a49b46d381e924963efa02aced3005a340405f846900a902fe65f82ad1b7a0134841827b06320dac74940559a0201740008ddf0062492c7dc808a805b095c037804123560c240168e2702d21b04234849f004e05140938deb017e35e40318fa5089d00b603791ab0d024abc2098cbf210a36f46d3908f073600b4234849f1bf237ac0338054810f3b4c6bc40558002377c22788331d724c344398e12805b010412b806f0d024abc1ab802707ca46ac2098cbf205e3dc488a4001805a38340008d010ef6080a016c00112223402000c0011c1a021c6de802d127a37aa016c02d000238340438dbd197e013c0f58da7056e373c153805b04a63e1470281f504aa05cc65e8cc1083e11ec1248d7924ce00546ac80bf005601543cd8e9b08a61ec43d785410f721fe47798387070a059c33384c51bf2053407280e707ee0b2c1ea4249810e36f40008e0d197e00b402781eb1b4e0adc6e78679054e3c946ac8df9005612920f5c02d000238347c28e05010e36f40fa8081197e068c10481eb1bd622146e7882900ea1ffa0f5c02d000238347c28e05092e43040f1c7751c39021e01680011c1a19640278087217e37aa043c2ad005a00047068f851c0a11ec02e844b005e021c6d3854303d64702043c0871b9e00b40008e0d1f0a381423d802f010201e40fa8ed31af2492c33b40879bf200bc01680011c1a3e1470291b90cf2369c2528d7900e60d3a000c2491b9e138c6f581e308d202046fc808700ea01e46bc924b1b4e1034787800084930aac0f18469005a3cac6de829d0492356417e8c8b12010a7601687af0ff23e7c3b98da71c3a05a48ed8c8b1cf246da124c05b08d223b2043c2b309c637ac336825703c611a40168cbf010e3864343831d1e520ad46de802f1bf212946bc8619028a05346ac926704920a7479c4619805e4692043c4e31bd601746fc8f77216e190c04344e383c6125446c41e3805a4304480402d805a383427181e3055e241a0f1c02d1c1a240427181e31bd618640168e0d1b223dac68090c708fa48d48e78dbc89c7078c6f58619005a38346c8846909463404159805d09c5078e30c849503c6241e8638dbc83c718640168e0d03c6241c68048319bf21c6470c41e3805a38340f18dcf10623caa0f1cd91005a) (ReplayFast.packedGroup 6 0x6c7ad849d017243d423341498072096412d80e792424dca072c8650a0102fe02a825704aa254c682408d80723b048fe89210689016614f805504ae09544a68dbf1c1e0a946e8405580720ce44b08055017e00e412b82551ba236fc0b282a51c361cb4707405580aa02fc0468039067e0d0419c825704aa1cbc39a87371fee03940ae8fe71a9e360c923924501ce04340a48167035e016418684cf1b5e0ba449d41af92623a7c4ab41678812102c47d414980720ce447388df099e0162086c93711ca038c4bd40e780260094119822f07ae0fec44b825704b607e41cb83a481cb1cdc4b480be80ab00e49c691fd017e02341a0825500aa05740ed86f70e5e1cb445a8dbf054a383a05fc039068224b2046c039068224b401c815b00ab095c12a805480fb19bc8e640758b323bda02cc25704aa36e46e58d75054a0c34704872d1c21015668287371a1500de2f0878e8063058c02f8794805b017c060879c800300046ef802d1c1a00c42408df8806300046ef802d1c1a01546808df900621ec475c92191c2601647104031805a000402a8037095a37e46ef8d01006201f4706864724f61b546bc8da7011a016c6e782570d1a0c6c9368075056a38646de866b0da61c64266869b1ab221fc9338ed11dca3642046c02d006e000402a84ad096634046ef8e0d0daa369c2ae803100fa37e493d8d79011a43440f081ef1ab224244604087a5f6136a03ac05711dd015603e80011bbe00b4706864700ea384c6fc871b0996015434d88c7202e21fc43e8029007600f46ac8eb90ff236446de815d05fa10cc64582bf1c3a1b042968da71c0a3e7c0ff906d1b9d01560168e0d0cde19ac02a8dce80eb44fc6de80871c3240a46e78075005a383401b88ff1c3a1dc4702849d01c9021e0008ddf227e36f401e807d006e00b470686470cd6021c84c869b098a21fc43e8eb91da23c1c76a91e905be37e480b8d59007e057482f933f021a35e401088a11a2e37ac6e7849d0d1a0ae49578e050532104c3b8852f061238746c886ff0cba3a74359863f0e820e6a043c02d010e383203ec02d1c1a01f41548dce80fb00dc0168e0d06da0dc202cc77d120100de0168e0d0002377c01b8d0100b23ae43b98e1d1c421df470992191bf1016601b8d01005a3834159887f0f6200046ef802d1c1a191c02c869b0cda19ac6f5807d1c3101663d8802d1c1a1a4c02c8deb00fa20c2043c7191bf101f60008ddf006e3404018802d1c1a13e46bc927b1bf1016641980011bbe00dc6678d00806f039c0168e0d00b2373c0008ddf20523fac70c8d59006e1c54709807d1c0a1dc4043407d8002377c0168e0d00b2373c8148e1901ce3fac6ac80370e2a384c03e8deb017e36f415c806f1f8e364483d808681cf00b470680e7055e36f2073c07d1bd601646e780bf808600b470680011bbe40a47f5887b1c3235646bc8df90e32212a03ec0591b9e39cc94f806f04ae00046ef802d1c1a0ae47f58eb7213e3d6405f8e0501ce3644412882f0f4a0524021807c829301bc12b8d1b004e071c093c35722a1039e0208e27004e05b42b340bf9fd60ae484f8f5906323adc1c1868d1ff235e4739853f00de095c0168e0d1e2a15746c88da702c6017c8d481e506ae06cc01387d100863b4403ecee51b7901660168e0d055201f47098059227e36f203ec0591b7a00b4706866f0002377c323807d0d3621fc75c8da11ab202fc6f582bf02ba4eda05fc0011bbe00b4706866f0c8e412403ec02d0c9a383202cc02d1c1a19bc0008ddf054a016443f9013117a01f4043c8ff1c3901f601687731c19016602c8deb00e200046ef803d005a38341528cbf1d723b448ea8859098a0b7c043807d1c262e0c2338df92016356401f815d021a043c065915504561ddc2ab8e0480fb00b470680011bbe00f475c807c810f00b470680011bbe00f475c80870e2600b470682a50cde00046ef86470e5238646fc91c51a2e356482f8d78810f384c03ecefd1bf101d60008ddf007a00b470682a50cde191c41988391d723b4444091d5087221641349013098a0b7c367835f0e9a1c4c70988a71c3901a631a86f480b300046ef803d005a3834152864700b220cc41d8ed11fda09a41d48ef280b300b470680691fa900b603e8d91017e36f403a80591a0200b46e780011bbe0a840938e05010e127c6f58e3f11ba369a043c0bf1b7a00b46e782a100fa364403a808700b2340471380e6824f02fc6de802d1b9e0a8402c8d0100fa36440208075010e129c7b380e7a152369a03ec02d1b9e02fc6de8075010e016468080011bbe0a8484b907d0fda381478384a700fa039205fc0591a0202fc70290951b4e129c03a8087005a373c1ce838917120f0461240bf81ce02fc6c840e79bf201646808087211637ac03a802d1b9e00046ef8d3f10663ae482984cb099a384c1618d58817f021c86b81e280eb021c0008ddf00ea381423f8df8810f01641628d0080eb11a403a8dbd0cb6021c8448dea810f0004471407588d200046ef807500fb00046ef803d005a373c15080591a0201c433f8f5f1f8e3d8c6d38d911c3a07940b1853120d101d64708dea80b300b46e7805b0002377c01882a700ea016440087b5107243f40468e0503d2369c7af80e480b300b46e782a700b600046ef803100b2209c41787b721fa023470281e91b4e)) (q (ReplayFast.packedGroup 6 0x107421092830bb2210a18ec5dd06390c7e056815e863b3bdc2cc88d50b2615bc4d885ed063a218c3f58ebf13110c76211841f034e153a18cc5390b4a14f2186c6070f8e465a153cd39054e38d2185cd8113190b9e1a892d885ab3abc46542c38dbe015a15ec3af07660ea453e42b780ee22a20edc5dd0f1d001e0ed8006855f0624124408f8542023a155c04726d60662152c5f303e2136a14ec58316d90a662fc84bb0bc6059c142c2151932172a13dc4bb042a17e42f185cb080649fc0a0921b0f261e348b486ef0dbe3bd40f38057259611841734271880627a2134c2d701a1099e1ef8eaa84b717c47f0425984b2096c5288183152d096e0bc817d1619096657a8a7f02f63042059c1570165000e001889884af000c933425580064d2a04dc0030135094e00192508337000c0cd4249800624ba076c00301d90056001801480a7000c029423380060b52115c00304e108a600192308427000c688420d8006441a102c0031651080e00190f683e3000c86c41ef8006433a0f5c003200507a6001909a83cf000c83c41e380061b6a0eac00320dd06be00183e6834b000c82b41978006171a09dc0030275059e0018f42826b000c09a41498006187a086c0030e0903fe0018fa681cf000c7d140c380063de2048c0031ed102360018ef08117000c7e0406180063b3a02cc00310d1015e001863e804f000c01340559f361e2a01cc5e126c500ae3ad800080431cdc399912c80370fec8fb40138dea222a003c4fb1a91000e02c892d00060154010803900b218e4319825704aa0cd46e88dbf1bf6001c6bd801b0026015c70a401b800e00e402a8021066a12ec31c8633003602bc388868a802737ec262814502be340c272832d1bc1001e0018039004201546fd85e11cb601640a2815b02b23f9c6ad8ecb04ae3744681805b005609546df82c7000e1e2c70f83fd21720d9c3fa896b12da1ed428a808a800f331431580130f0a3a9c00390b7217e37b202bd2b10e2e0c344af402581fa178c2fc813124b9008612b80031ba2331402c80550072009402b8ea7080a001c8a480210262105c6bd898711e20c340d7833b12350086012803900420cec47b4021998a3a9c003802504aa36fc31c86330c56004c31e80210dea044470a878d1ab617342ee810d05d2099c4a087df1c9a23e202bc00300aa009412a8dbf0c7218ac009802108021bd40888e151ab60ba449d84cf1bf5009620181a48007024425d8039098a023402c8055028a18e43198257003609540618159004a2194280868b08d2001c073800319e233cc66f867300c20c3414287fb0ffa3ae440b90bb0a3a03fc67a400388d2131412b8255000636bc6b4802f00ae022c3d887b31d72205c85d851d1b8203fe38b871909ca125c704400388d203fc6b390a700062de207fc469098a00bc566832d214e1ecc6b5881709ca125c28e8d750e3635ca073c25704aa36cc67c8d6f1b8a2b340308673061a3c6a012c0910072030c0ac84bb011a016402a81450c56004c0738ea70f02139c7d580250c7a4ec42958f2309bd039e262862b04ae004c12a9055194632846558c8301ce0cb47d58ca481cf11a412b8255194632846558c83159a1ec43d98eb9102e42ec28e8ca523c2125c38d8cae8187261c3198639018621941f180910bc23f9c02a8d950f25030e01c80ff066a02442f08fe70efa1e0476580e7098a023402c93d11d4e1f7c10b8c8302ce006c64b820d0072051431582570026095420d8c931976328c6508c8110361944061881106c609a43fa87b5236a2b3207fc0390122039c0468055190d039e07f8368817f03f492f409180aa016405f808d0122222c49686330c724f4443284030072095c12a87931a1a44f40ac8501058e126c85e409180aa016407381491d82065c048898311ca25444bd86e5126d02463ef80910835065e4a3899b103a1f6491088f08293015402c80e7130e1f7c4c388f11206106c40e87d9128e48844cd40e7817e00e431c863304ae096412d825512420cc419d93730802246c18381590e2232da05fc0390c7218ac37a833b1259023602a80390c7218cc31580bf01ce1bd487c833106761c4404640e7807205740ad805900aa051431c863304ae039c2e18f051f26328c64e8c9310f201840608caf0cde1c441848f6081cf02fc01c815d02b6052407381658bc23b2a0a4c6390c66140443287811d4d039e315856a817f00e40ae815b0c5602fc7f384eb0ad63fca05fc03902ba056c12c8255017e0f7482a89f5060e326c6498cb3127502fe01c805504b2096c073803902ba056c31c86330c56004c0128009017e3a9c43285010ad60234055814903321d8a046c03902b6016402a808d02ca23da0a4c03902ba00240098025058a02ac0cb40bf80720574004805900aa18e4319862b00260ff405f8149066a02bc16280ab088a1c440098025032f065c4618d7e829324ac49386cf122d02fe01c805902ba056c02a81450c7218cc12b8d531b9635d40608b79063e1c4419a8927122e038c46d4059807202fc0ad8059053e095c12a81490b7a170c1ee85c923ae474c281878f1f5a32ba0a4c055053e016401c80bf02ba18cc315863d04b605241a2800903aa3f4c3c187811fce4f141e0810c83b7008c27d8dda83ab00e40ad829f0c7218cc432879302cb14047fb86330026) (ReplayFast.packedGroup 6 0x292462886510c7a1c6c36245bd8dd2222c9c78403042a17847f384bb0bf244ac77a8663034a18dc2de8fe28e3717245fd8bd72642206c40e8e7b10a64bcc5b786e911161d2410a85e1097617e420f912b0b9610b428f8aa518ea173c29946518d8a18f46288a491cf22c7c2a083dd16dd18f63968c510d8a292438d87410da619443b18b1f17ae2b143d5863d16dd1d8e6378b1f0b923a7c5eb47438ba20fbc71c4741a2c21ce61dc8c1e8e37292439c871b14911ce663785d10a22108c5b793a5023a0ccc5fd4733878629b2396c71718a11ca60698b1f158a2dba38dc3330d9631ba38bc3c315551b5e1a886d7231e06fc20a89dd23f50d8640283ed08120b2c1b0879e8d8b1c5c36247198202009a349c6930e02223c789463da4ca18f238bcc7d14921e4c28d8dfa8e2b173c2e88c6a884745540c7842300111c162c18bd28dcb06cc1c0800a8dc305bc98d46db8e9a05f485046d581ba1b3c17846d38ba6174458946cb8b924a5c58f46c5a6ae2922360c6f10dc2015a359c35726e91a5613583510d2a0ac2355c10523fd1a564c5910925660b4c0c680268d1b1a543658722826b105c16883ff0cde021c21c813503d64b847414087836e0624043468b87ea0892343ceaf250519e69798e7b10d617ac8f546778b32446a339c5df0cde0ffc0458231002e1032337c3ff270d194e1598d1485f70bd417d83ea8ca3194406e80db15b919465e780d9162519362f587ad25e5192e05d8d048c7f10ec895463d880e30ca18ec40b16dd00c618e8030805b0c74016400b863a002a31cc31d0f4518ce18e87948c570c7440a4621863a188230fc31d0f41187618e879882a702140a94023a43a44347664007800e008a30cc4bb2256172c21688b88c2302149854299a1aa3b847c341d58be645dc0ea859f0532173622d8f508b9310245fd45c7896a01ec28345bd8ad6003a2c3c1352671159e26192de8a874d24000454192522b1229cc58517e9137e5fd90b518a113562ef8d0d0462011c152c415054a031c7d0442381de1032210ce9f0d9e038c91083cf24de4d1220ec4091dd90f7637585f9042e200c2f093270976139c77a8663020a06941198fab08b23f8a1d2c7890dd64b9c3a881a504661a7439c4107865e041a1c3d39f242d0cb61249384863b1084196831d0ba61074211898907e213544d583a5070e23549c99279117e258c73a84092532252420d899d07ba200a210c913065a0c742e9853909be0f342104539865a0c742e983d10843135421044df89aa0c742f58989065a0c742e98eea89ab137c18e43a5863a13541d289b0870f0c741968585070d14c606986c71fcd14be2fc81311f2514b606993268a3b149492d44fb8bc6085425d85f527621d3c2e58129025a149c01344cd8bee085425d93b10b961d3c2938166849b17dc07f824c894b100c26690fb094a2322081c0f10206009a275c2490011138e32b86551115137e2c189aa89ab15e42c189a489a703f499344cd809e4304886888a894b477c445432d931223cc25285e507860cb2265c5e50262091c92e919f01d203fa252c3b912e110862118421042217ac426449f822a4ec224bc5270396063481944938372070c124443f825604940134439882e04d4122441fa2aa00248cf841e874b26ac2f4841d0846173c99883a510da1dac9e5441f81e210321f2c12b23110f5620185e52336232402791db0892197c44543a58846107c9cb8eb326510c7618e89b48633214c18c437189aa211429a431d863a2622196ce9111a90c761968f37065a0dc44dd85db063a0e942e0860b0dd210e488843a5865a0dc44dd85db1e950cb6196899c86e30cb44ce83e50d2e1c4c21f831d083a108c20f842107aa3cdc4d5856f11e6167c10785d713620dc487889130bda0e942da881310a2217c299876b0a990e9620e841f07490dc61b889b087ab10fc4798f370ade26ac2ca83d4887f0cb44ce831d087e0f9434b87130bbe085420e8e790be23cdc25d85cb22ae00248aa919f02da03c401384930a56189c3178ef50e863eac3538e4f0ed63942249c71304e604fc1a3443f887e26ec229c791271d10fe19689970f2244e221cc4e70f0e012c744443781fe409a21ac5dd0f221842196c32d224226ea219c76500010f9e2218441001a3a3a1eec749108d0cb61f283dd065a1074211841f084226ac34b85d50b0e124c41e884110a6134c29986c70e92222a1f2c31d131d0f7618e83dc865b0c744c7850b11e60cb47ce856f063a107420f898f0d2e124c1f292ec865b0cb44798913063a1074347800922aa467c20a841701a6263c4b189790a160f9c4a480ef081a0eb446a440d831207ba1f3c6cf07de44bc93b880a865b0c7419683dd8a16263a196c32d07b90f9640c882087bb0c744828713083a107c6ea8de311264dba196c32d117e0c748738713083a107c6ea8de3112637c434b869912aa2494372833b12710f561c388d4874b329c654889319610e262ee8796870b177c1ff8e7704ae08c218ec31d12260e146e1432d8a260cb21c2c56f0b320e141c488d487231d349464389931226ac1c3c41d0846175c0bd929b25d50e162c9831d122623cc4d8868f082a0dc64bc836d8eca00aa1b5c4571582492495285250a4e1cac9c081a5087e059a1b4c45722bd0d8e3f08b94869f17cc2ef8612865b))))) (q (q (q (q (ReplayFast.packedGroup 6 0xda60b589d306d20dac79987b30c0621b43ec87d30f7628fc4f18a2103063a321b5c16b06d2274c00283330fbe1fba1b4c00506d21ff422b87ff0382165c8af836b0b7243ca3fec16b146a1fd45178a2d1436276c51585091ca64d4a3fac3b914410da600287fd21e616e43ff83690fe91ff600287f50ffa165c3ffd19505791ff61b581d303820af23fac16b0fea47bc38c860710da1f643fdcc49181a232c58447f5800a0ccc0b587df87721f7a067c597019d1fbe5ae8c4917da1fae288864c8fbf2bfc60c929917b9125e6f18df108de11f46ea804519f10ca622b85f506d603fc09b8d0680c70114800403b889e34fc22680631ba219c46bd83291c35001601d8005092e165c2788e070b061f4a24bc4f123ea125a279c4f30aad1f4e51783b9143d1eee4ed935314351dd65198dfa800b0e04002473d8e7a1dd4237923a8eeb379c2448cf68e7b374c6ec847d19e9001601d80050b1b165c24b4005800a0e0627891f480cf08649924005807607840b5853f13a6125c234845709e216341c181c725aa149c7038ded1b52019c002844f106e0e047e58d93033e011c0538d5b1a06053427b81472749001600280670fa51636278858c8ad34b5429284570ad22254924458d9c0e1dbc3ba8e210e7a387a24bca3309e237ea12ccc6d163a313c94c8bf880bb304c587818318c100ee0b585fb017a00ec24b87931b2500ee12c845708d205ac05e85fb0a7e16343c982bd1b2637b41c18675106620dc75c83810076340c02e8f7f1b5247d43dd403b88d2128c2538de11c1e37ec01d851123a91eee2fd82590b1a1e4c0b589d3057a46542b781a30abe00043b68e0f094e37ec68185110a36052c11d8b668ceb14fc226844f0cea019c3dd458d8bf61e4c3bb8e0684b317ec2d0816b0bf626f405e8a331bde361c12c85810b1a2aa2329c65301e6009a24bd1e313c2272c0bc8a1e860f431c8868306846b0ffc0138497031e08d23e7c3c3272913362f184cc8f8f17ac8f947bd9f6a15b23cad0cb11150af63ca82bc819f115c06747bb8002157c6d447b98b2e1a940589366857b0af454283bd180105ae0b58a31077228848b0816b14621ede1e189d08f6b160c51d43ab8756271a3d9c583148d1e6e2c1858f1395194e3cd8026854f194c15347b18a4a15b23d6c607133e144463947a582ce149c7e48ac08f4716342c28c608f430eb41db8c048f3f181c3e381548f3b1604303479b9e5a407238cc51727991ace2dd80d08acb071c84741078666041a24bc0ef0e3105ae10a8e79092e05ac2b286b30ace1ddc8ba811d078629ec74a8767875e2a22359ce790ace1ddc2f5860307722a0c8a387670d6630123bbc5830b1e2aa22b2ce790ace45842b245678b9e1dda2b2c66f092e05ac20585fb0bd639e42b391750c06389408a811d10da068c4208853077230645ee8511027230748aa800902e60624069802708c615942cb8c13085e16ca2b2c5f51c0e15943c9870b1d61159e2c1853d877230720b5c4970bd639e410a8c490a221744302886b1cf64bcc5f682d10a7a2a4c7778c291d2a104c0b5453d892e17ac73c8c490ba21444302886d10a6458462785830cde39e462485d1181a1d348aa800902e60624077853d085e159c620479986ae4dca3b3c5eb07fe08544358e7b25e63bbc1db8c0517ba104c77c416b842a45540b59374892f1d9c24b878796ba0f0c52e4497892e1d9c3c391950f2b0f0c54483a315051e268b4930111151e1e3b3919515261e161d98c288f07173c2e88b628ecf1d9c5ae91610ef70ee45a647778ba231b23b8c58313c1117622e84aa8acf165c013809b22b5033e06781c52491125e24b92cd03d2059c0e880ff1e5a159a3b3c66f081b462c1ef918d038204dc0f7840d22a1109e1ff84268ec7160c5fa474186b23342034c62700d11b2e00c800d033905ae0b593728c23007c0b590d2832f17e485881968b9b1e4499645c9a61e44aa18ec1fb204d09ee13d9121063916263a880c3034a317c96d84591eca01ac27e88c909bf130c101431d98fa137c6288a490d9609ec2e48589063a2c7c06c8bd68b131bcc90e80d3063b0c742c445c99492314426f827b0d9617345eb8b1f01b2162476085c88b9b12ec2f885dd042e200c8ff80d31146486c2e48589963e31d41f885d714bd137e62884df0e822aaa26fc27b0d96314473c81d516de2f5c212881f0f8a20744298805103620341f7831d097617c420182151492177463a8589076e307c8bb835309be18442e680d30ece0fac7c682c9268a1b1c3b1476788260eb461945cda2ee17c44648f59031a080c09d85cc8c23319401180d30c21137e73c8bd716de085413d85f10bba12ec2e5851f14922fec26f811d0b463d2437b91ed1192449c76641d5897617c42ee841f1e3245548cf828503aa06723b1c22b08b21c3c12d472981a64a72365cc7d18de292413d8c510d961ca458f92971d820c72394c3c318de1774555807507aa31d40858c648e2f105c34746cb98de292462886cb18a21d0438b471b875e30ca362c01908cd19461818d5a84f709ec63d463d89763bd40f1427b8d8a314431e827b0ca21ba42f087291fcd194613d86510c7a3144362871b14911cb6552939a8e3749fc5fd8b1f11a62f5a13dcc510c7a194438d8bd704f60b6c18e9321104221249988c748e37) (ReplayFast.packedGroup 6 0x168466b425982d645c4302886b1cf614940938eef18523124208823d03461f1c08a88710f52315c12c8c410aa61dc45e345538b1e31242fd87930aa6169e1de8c0c84b3115c82a82588aa7313c620828125a1049e0b58b5c81cf45bc2f282150bea0f5407385cb098609f41018127049114961868a9302d629741e08a670bd6181443b88230ede29bc19d800480171f3400544c78b4e106a0b5c16b098e132e1e18a7a861b17442e78a9e82d7132c00284c70dda1dbc359881f10421f1442486070f3605ac18644cb8262481426383c30ecd131e26591950d49039e29285c50a3e4b1c230855301ce335472084c71cc51dfe3c9912d22d2197437a86350d7a203a352c30d1461132e2fb84cb16122a4c352858f0c0e21b43ec877e8eeb48845e3416b81ba05aa352ca93000a04c490286a48ee31b3c984470ba0321c2a3b7c40926411db60bd8c0a8ebb034c39d47018d9e1c7a352c3b3078a0cec5c3430d800a1ae43808bc70eba0374549939d0c0e0c343cf886d1732020404287d91882461c22b86a516120f54256475d98921c060028c270dda4c8441088490eee181a376c3c314dd1ae600283468d670f0c55146b19d060f84359925c84fb080c464404984fa013402488c88d5717d487642539e76094a126d14d04991a6e17f8e148ceb1a643bc424da40a4b94126467189c61a9a336ca4d0a1e28fa02ad12d0bca0152054c0a90ca310f4256405580aa1b02324c6b90cf64792278c29309e1191e37986aa8ad3189c358424da40a4aa412645058eda0002278c75f07390b8e16980d08553149415442598bea07342808fb50ada1d7c12c41cd88ae3fca093c1cd024d0aa63ae82e285430a8415492b6854336dc1508dc883bb077467081f319f5121610c87f687574ecc96243298bd61f8c979432194ee160453942f3a21a3b2a132c55d1fe509668d18710846730340e0c3a9185105ae9789204807712442428d18800b00ec518800523ea001401d82591bf500162c68004819f160c6274005800a13c400781c1037600ec0b580cf146105ae37584bb264e200c273810501e6026c74440cf89e200140b581c1001e00ec1fc89d3019e165c0ff833d04661fba067c4f1038200ec06791ef0e3237ba0e0c03b146213c401d8005273a07041328328838305ac00284f100764e742b4871305be14fc00784570dd6070412cc511189107062348def1be6378c25184a71baa37c4323866d089a20cc41c85051102186c34d8007053e4ab201dc64923ea0704199853f04b219243ba8469000a07046628e9508ae37b401d8835112220cc76882d106120fe41af82df065e0eac0dd85971c0e1dbc1908e1b0ce219d470a830305fe19447ac8dbf006a0bcc04d82631af60c6c68546758d6a1c02190c895064248f2324c1c10b1b0ccc278426589761bb400788031ed6139a0e0c1c104b20cf41e08a008467462c8c683df16020dda0e0c4f123ea07042c6816b000a09640e0856f258217ec278877508d23db46f6867510663b4411983ab232a3ccc301886d0fb227444f192eb148d08ce1af82df053e09ac6df826523d219246f084a11c1d07063b880050382200c3a887530bea08cc0d284611fc11dc62fd82590f261ecc7034329995a200c3a987510bc217d41ee84bb001e069431e92c9258507060e08e0704b21eca0e0c79d03821dc4067c0050bea003c05383290e5e033a3b8c259000a28d45238a39147e10bc1408dd683831e742788e0704b21dd4002816b0ee21ed40e093a30b06380c522476f8ede00021d5c9f9075627023cec2590f6d15a6007833d01750f26344867d09610a0622086630791096614083330bf6096414085690a8200143c98cc51d2a151494b91f516d115162038b50850309642b4854107e200141fc8281018a2d041d783c116762c941a8826b1ef60ddc3a481731ce21f6c3ec885510da42841c0c5ab26610a0614082590ad2174c2a0881d0fb24a0c5e480d3264e2da2140c2590ad215041f88281018a2d1a140c5fb0f26150440e87d923ea4a0c5b4425987020ccc2b48259232a0fc4613841a84b30e042b4816b103a20843ec8849250639c41ee833d04b215140b582590ad246548818ba3185a2fcc3ce92730b060a042cb8dc68f5b03fc8a843819d820e042b485fb0f261eb443687d9250639c43ce800503821dd23d6c16b04b2160c3d647d38b1631723cecc6d02f62a8a2b4c5690f3a00142fa8381066612ec40193270ea61d440d291ec8f4b4b5c19193b08f3b05ac2b4879d10d639ec3d283330fa51e962fd816b0f76233a2b4c16b232a09b61d78b048383165c22b821707f207048af85690b720d4490286d704da1e923e9cabf25e62bc23ddc51b0a222c523cec00502d617ec3ce87bb13a6200c8fa92d70ea61d443c9870704651eee3ce800502d61f4c3dd87df0a362c743fe86ed25ae1c0c38387ff8bc208aa3fec95915791eee3e9816b0f76146c1ee8b228fbf181430385eb21651f4e0b587bb0a222c5a3ddc16b0f62181a3cec16b161e2c7428b879c8f63160c58e470b983a2e54541436b8ba6173c5834369989e30349a98b0880b334a40228c5a800b00142fa836909761bb41b587bb08ae4b5c9d8870b0e061c1c2009327100617842738f390c6e016403987b08f7700141b486ed0d5712ec35588031d12139a1b5c00507ba)) (q (ReplayFast.packedGroup 6 0x2abc551883f152620e420085dd0be21f341dc83af15062a24135835107aa0ddc7bd809d0b26115c42282c5095102763a8818d042a027429584c10b9521162c9922c8f9b216c4e8851307722a0c14087cd1ba920e619d883890873dec14780c2907f0cbc41a8a92907b100437886570f1d20e653d8a9314aa4a644e844df9c8639842438d2c813b08540618751031a116434f852b095a172c04e84de8f330b442098798906f293c546818314f920d61e08a6690630cd4533482f94224cfc0eb482d8a3627b2414c40f0eb63ba2073c2f101cd1f5e41487d69057206c4068f489053217474b482784be3512412c5e926551fee1f787958a1e39323c2c15900111cb62fd872c8e030bd44c546d985ae1eda178c3c305e118465e0876f17c518061f783ed1775171e00480e900a50c0659c876f168d0bc606482f10b8e0bc451885d1019209ec2bd91930a22180418085a7178e037443887c50bf6055404089a30b3a399a180c5d101920bc413d857b232628c4288860110da214c3ec86eb0c22313c29086d9042a222c3a483b30a6e30a40b983511d2a2324412841506011b6658484f70e75184637585d10af6464c288860110da214c3ec87fb181a222c3a49377189d065e20a81968b8f09ec2bd85fb09b31e4c9cd41978bca467c0cb915489931d6c5c5436d86da28a2178c5d101921324308919318a2315c2bd850f0bfe21b443888410f520bc42fc8131274e43e45e386cf0e021bdc004915501a63f6c2e384d885e303242648611232631442bd85d118ae143c2ff886d100a20945ae93a9079e0f1c1988bc70d9e002406982f08c2318449c687848c23174406482db18a215ec301886d104e20920f8c009233e184407481f1274100ae3b2802b1851132619c84c9105243e43c28611801203a48aa84030bca085420a83e50492014c30886d90f2920a62e880c91049209e3ec83310ee9132658485d10192083c8c9858f0c0621b43ec885318a2313c290817b172a1cec29a83cd09922132412cc51102b2fb45ae87b588224ea2064c0c90f6a2a8a0f6c5150c0d07962e985eb081607b430181e51c49202e1f783f115b11ed606480e787863122064c0e71d821ed40648a5c8f6b17ac06485d11016205400287b50c0a21dc41188199526205e2128a6e902b202c2f580c901ce2a4c557921710ee208c212833114dd204e033937490170324405800515262744537879b87de4dc23bfc77d1bed18ee14582c6819318ec3bf80c9033b0f0c5ae40c98c7621ac73d85eb1dde1e6c10a800501ce17942018009233e45549098a11019206743db880f878630a23dbc4131e411e6e31d87b70eff1e6c2f58f330a221dfa3cdc5d10c061814288879a8f6f0f0c31d886d0fb200143ba463b878618ea3d7c28126bd18ee31d8b5c8eff29643034485890a0672319c6330f5d18ee2e885eb0c761dfc2f5886b1cf63bbc43b88230f6e10944098bc08f6f1dfc2f5886b1cf63bbc614477f90161edc07385fb08260854198877e900317948968b830a4907ce10a840308260d441f582d71f1a0a4c14880c30406444a0f6c1f30fae07b494a41f383e639c23dbc81310161edc4098801101d204e19880e6901f17ac2e8863a90170ce4073480190da1f641e187758eea2c223dbcb730f6e143c47447fd8a1e1ff4405912e8ffb1744424883f226d154e757855284b3115c208823f047a04540d18501039a066c12c47f781ba2ac23f7c1a3266d1f8e2c78a7a8643163c19047df8a12143c63447cd953a10bc55447c79e7640c23decaaf0b0a31e23dbcb3924422afa071d3bd13c6038c50647b58a1e14444e7479f96ce14545af41e583ca26623cecb150a2a2c2a34ac3ff0d290cb6008832c8d6717a435942539efa094a393c3f922391c1e2b893288a8b102c2a247038bbe01d2376c00504f51b8e24c900e816701ac05946b38b9e4a9a352c5ef191119362bd916a8b6b0fdc96e458983c224522a9c5d30c01148e20086eb0f1d049e62e851518e5039e09383c301ce2a8a227c40908162d1a073c0e70786049a073c0e70a22143c55789d1024e0f041a08a66874b3abc4664127824e312212cc5f50f79049e073850918820e9412c85d11526049c22781270b4e44b436c86e30bca43cc8b485f507aa1622227ca930bca2fb45ae939d082246b408a92810e061c1c393822b0b4d0e962e880e70a1209640938553074a2a2c2fd858f265d0e96073812704b214242e8855301ce09642e88a930a1245c40938bed16ba10445848c4f02f6113c08a823f0fca1f649108369074a2f1a227cc4f1612083c4c284570bea14fc0e6928109fe43cc3818707096a130c5e385252442038c05e87d71a7a361464f8d650b6a0444090811f0a4600a422786391075154e6208bed16ba4e7420891ad022a1cbc94042599892039c2888a3101ce14246208131240a096409385f7042e115c0e692811f6a468c38382330a4b0ff4061878a84b3039c09385090a2228c46208131240a17dc10b8457039a4a047da91a30e0e1c9c1158232824f3124073850f18ad039e09380e7099505ae2e985d115d1049e5f680e78a4a0f0c5048525024e10440b591710c0a21ac73d87c7022a3bbc326825922e2181443687d9146231249ce8c29067e2f1c9108b090b4e179407387070e0608ac061872722d1039e2fd80e72502) (ReplayFast.packedGroup 6 0x39c4e8406f8812219406480e704f6412c4df85e90f9900d6423803522c217ec037808f0dda17a420485790f9a1eec1e083af163a2b4c58283510fc1023e2f086f30a7501be8b086ed0bd2102403785790f9a09b2037c33d0dad00d6423840910e621f400285fb154a167496685e505be1e4c29d8789060a0d2418182f91c560a7c34a88c91ac600d41318765031a1fb473581670ff235f48a2811b028e080c0478d3700de38ca43ece7910f7039c1e08879867a299a439c6ed0bd200142fd886910e521d63c9872c90e7039c2fd859d154a1f346f7851114a521a62f086f307ba14ea423c84710d245844e98873163a160c571876f1042212498a8b1690e739d494c8bd090d3211c10b91610bf221941a348678b16160c63048658bc20ff49439327262e003c31e8863807e3d12423c409108e039c18680c904f615e42f480e71dd60fbc5374847908e217e2de8346908f211c42cc5d31097173c58e4847878629bc73a8a54908b17a41f885d3081215e4775483f8ba62ec43d5939926fe309a418c8490e0d1fce2e9929907e239d45da80c5177220743ec852d179116d616585b48fcb17a47758571148d1f8613583f906ee3dec0b987490d651f362e987f28ed34454277c7cd02bd12d625a842d09dd09fe13f910a8743178c1d040a38076028a2dbc3d9208111fe1ec817088f3004400681de807711e401d84de88f311fc245848d1a39083669693c308f23482051cbdf1a55025e0518097004d06c60d8820d03c2299214ac295072d06c619d81b088bb1da400042478b2e1172106c7e118a904ae0f585b90b6e136c12383df025610fc10681708fc306c4223883118e11b9e216912a83634c8c0d845d982f6175c95d41b183622f62267c09f03d506c65568c55250a4d541fe81b10bb231dc8b08b210bae31542f08351099e31ec0dd81c7264e034c0768bc90dce1f645fe881d0edd133e1f785750a42158412e83c117520cdc5fe82cb0ede207440284ce8bb3176462a46e1840202ac55345d98bb20f0c06e46618bea019c07645d983c231543f08c70848b02ac10441cf87ee452a0dac5e1039d04be20b812f042e17e490d84bb048a06d22b0c5d706a2416c1bc81730e924a4a009c635002506c60d88c548a870e8497a44fb8bea019a0d8cbd909f606c42a1936116424c8440e87d925d60eb461741cf8a76072609885f91f26094c7a84003825e48142fc921b0976140c0e781c91ea203b48088f591d9610f40014543a71a06c427d938b16424c8440e87d925d631da29dc3fd25ed133e9a3853105d50d8625d8360848b172c2b08f50836b17e40da41b183622dc41228aad27261d942a18c34848b4e4455641b5842e12ec09882450b961b847da41b18362133c2f081b50a7604cc838870d0e1e1e4c29245a982c60604016453b836214ec61041b58362102c26785e126b606d4990881b1cf608f40d18c7b244a30d42098351211e0cd496986610b230a4c7e1453b876a17621c6c115097617d41b0c06707a506c61b0840b099e178427d8adf164212ec2fa806707a60454094812d004e03b47f384e90d8e10b402781b100a230841fe9321103639ec11f8bfd0b5e0b2c1c6905b186906c60d885a30b562ff463b82cb26a6060c3ee87db101221549a383670a7506c6205823f03621f921e9c5f520e23d4412984630b210d8627d8c7b1642133c0da83fd0bc21e4c3c5878d0e921b1c5fe840b2642207442983d318ee12ec06985d70a4215d4887421f8fb227ec10f85a906c106d627d840b26422c840da8c208a3b1d4428e46e582ee1b922c8c0ed1fcd13ee20191f70b2231c21d0c0fd097613ec4d9432587d60c941d048398dde1ffa400c2cb0ede46ec9a34591898a133c2c881e1150d16462c8938d16e1164663f87931072102c26284cf03c230845ec84212642206c73d920318f616442fa8457164244b476488008093100c2f29133009120e626283b7099d20d62a88ee71ff920c63f0833f099d1f86267833917fa1f849dd8bd8824b049405586c904011f861dc80dd1642458461044cf899e31c23e6c12d004d02468fe93a707c206dc0de81eb0122445235bc7930d6d1c7e27c815e899f133c62a4227844e1f8438e469b8126009a34cc3511535133e63f80dd0e3e0cc426745d9866a2ea2267cbfd21f22c8420483f10f26106c19d881d17521f6434c85d91c1e034c35780ad063e37ec76984cf0d36342a38fcc7f01ba1c7c2108bd88e3f2c842f28e910e2f0ee461046c98316064c01346b7a25a229c8b442d385a644521f4c4c107d112de2cb933686fb0df43be91ca859f12dc37c86c9059e1ada36ac5210aea0e42005c00b030d1a4e930842489af1c743f090e88953115c30b879684df09bc01342efa74e04c49da8ff720223fca166cf7d0a550b26088815e856f175488f4155856e140a06ecaad2242037208cc3db05ae484a06ecaad09522abc5498aa314de1f3406e86cf0012034c1e98a7a81bb2a4c41a8aa305921c5c1848a6f14ba274436783ef084a144c06e881d103e201442087c50f521b5426b815102aa1c8c87f871f059a046434942c98e2e100c00480d3042a29bc52e86cf084a206c40e881f1cf620143d4934505de4c241648a9d07122aac9128a890f6e2a0c12f8830906b1f3455145d98bb22f223e6ca6f08422952254ca93106a))) (q (q (ReplayFast.packedGroup 6 0x2f241e083af02e6034c5928b3b22260cec3a48b2d20b62d04990842104ba14841e783d1167e0bb4299884d0bc212d20f7c5790bd20ff45a289e503de267c1d783c110da21dc59d8b25100a208c1a88b410fc22cb41f7932123060f3c55981911192450c82d428980562d1c14483058b062fe2144cbff03360a2435c91610bd6281c301886d0fb221ac73d853f03c20c145f691751cde0f0402f8af11ce22f241d78163006603040d9833b0fa2246430e43058bd6281c301887710460c145f28ae7070e2eb2144c5fb0336023c8b08bed0bd60a2443b8823060b10945d84289a40e1032124c5f51025084e2f184030a85066e0cd8bdc83df279428d8b44806b17ac01a419b8056084c265819b14e2163c59e85eb03de0ff422393170e922f9c124923f25ea1fc44368173085a0c620cdc3050bc20ff42fd87930a761e2c3f186ef0dbe1d440618669198a1cb4703853f08c2168425d8ded258e11a42ac844d03363c746d4883b000237440328fed071e0a221a1c3ef0643173c7a94249967a29c45f382490bd60e92136c42515a909265388bad17ce235c573421380560924182826d0dd61bb410985fb000a16746ff939b05be1c4c262861b110e3b5439b872f1bfa380435a866b0dfd0a5e1fe928684db0a5c1fe92870e5e0d0c19092d704d90d0e1a1829f07fa4a1c39b93170ea61ba42f0800f22560ae42b58f6b1b8e37942a39008852f07bc0738a57138629a43cd8a7484930d1c2fd86ed0426001426c42138a7e09b20f7ca7105e22f9201acaf11432460c5d8402b805600d45f6416b8eca00043ad8c0481eb174c07a412b81b603645da41259cf2039a015c02b006a303207ac51b1111035684192be805700d406a802b024a03d458485d3272601bc8c98c51189215e40b58c570a1e17fc095886d178e20140e7416b98520d041d88b988057035401a816b068e00141fc86ed005610541a8918f037e3f3c969821322320a5a0b5ca3102d60cf45cc83b103de30a20b5c16b178e461c3ec886d0ba640ec13d83430492033c30342498a2e1ee462041ef882a344c8c7416ba2c22c2206ac03501aa05ac54980e700362c220b5c0d5006a2a4c2fd80e7161216f4047834681ab035401a8a9302d6039a06ac03501aa039c54940d5806a07bc124827b04922a942e9920910da1f6406a83f7230e088c4e8817b148d03561248aa5241221b43ec842901aa2abc63c83cd17b510a650689d1148e0f363ae91fe81ab2a4c2fc84bb042e17842e5851f098a17ec047851b241221b442987d90bd2174c1078bd5128a05ec39d8b950c9a14d406a83cd0e92213473286290c9e1bec37c84b90e9618aa124c5f9042e001425d85d30bc2172c28f824917b62f545068a6f0852146c0bd860710da1f64429873b0a6a034c196c42d1d9509263bb8249155e274428d8e53230d092616583f70bc212ec2e98249148e235c0bd87dd0fb6202442a85350a6e10b43a48e650e5213a2124c5e1000a12ec10e85b5230e1b1c3ec886d0c0e45f428d8c691fce139c98793b083df08742fc821707ba21920dac57b0ae22aa201ac035036a2f7201ac1b5006a07bc38d85d30e1507be0da803504921b5c0f74249836a14e40f7c0e7150506f609885f923fa4e9c1eb81b7037a092419686b103dd1c6e9d381b7037a133c1248afe8e170fc420484cf01a6297a267d1fd07c24e9c9009115099d1b5e0128afe8a7314e41f885d3036a2a0c60f88251d5e1c2a29cc03503e317842fb813109763d44033846307a603b499341b5806a07c40b58305024a4e4c0da440da6622baa0dac76500022f8c3ad8bfa82d717ec0b581b484db09b42bd853884db29dc2b88a7883e300d40f880f5024a09b40f881252726211438d43e58bd215e43e643958af2160c58c431f98de1d6c6164125882a0d448c781bf256a0f9409241f183e20c7c1ca90f90dad0e560f88394863f10340f8c1f102d621ea0f8c16b01ce0c7c52a81f10ecd05ae1fe816a83db16040f646d78812039c0648aa31556295455785d10a1e17a41f88eec8d2b0fbc9894395872a103407380c9154629bc52a8aaf15560fbc36780091552034c2b887fc872b0e54206c5fb03690e56073831f95464eec537416b8bc24c5c10b81310bf218f2095c3f923fa02441ef839480df4e4c09885f9274e06dc0de806e81eb3a448a080f501d204aa037cf5101da3e4c18f9010806b00d45ee806f006a2862037c03500de1bb420691610bf621a40b5903b10da1f64578928317e5103603785fb10d20c160738a7a832f20c4410406f80de4584265406f89962bc42fc8217107e146c2888bff10ca2fca01ac06f006a2882037c03500de0c14211819705790c1601a806f080617942fc82170bf60c1420f8009233e484c92086b7081a032c80d88a312e50c1601a806f08120c1413d85e90d2a039c535874315011a5601a885f00dd0c1642f80c880df102403786ed0bd215e43e68afe80df2bfc2e983f11cea1fcc06288211092267c2c18bb6806b00d40378305000a458413d92c108121a541f887e48d2b45844f14305868e102410b85f922c221945068a3f1d3e278a131d2c10f9a3bac1f789d4840715e413d406f806a01bc1318e790405098e1a385bd040501be01a84090bf601bc1a380050dda412c43485e901ce1f344df406f8bf2085c03783dd0407) (ReplayFast.packedGroup 6 0xfbc57141f389da0a0c1af83050a66418c1c685eb228e180c436885302e60fec10a9317098e30a462787490ea20dbc20981f322ce3f4c1cc875f18a114ce1b584ed0bd6180c43687d9178e2c2446b8c4e89db0f440ce44e98b0a3d4a26cc40f15110c0673e8424854715149904283897a032418042218ba64604110405b80b60a8c7438282899704cc9d844c78c46189441c44bd86be0c142fd87930e5a12f470387a5110512f62fd87930e5a0d7c18287a50b41014e2f18f4f00a512e606a92bc896b1d440f3445fa6a221b21e9c3d3004d113623b8e5c885314fc3b28f350001109e1fb85d30445015e34f86a300ad10362f288a3111504be001812e87a70b5c80e43d186be3b0418243cf8e0e2aa21e6d225035a39ec43590ef207616942fe8828860b066c0278305079a0f3c29f8aa507a2173c55443d18bd2180c43b88230ede0f0443c8a6e879f2a4c1e6c04f033600ac1e18b5d074b1ed41c6c5cf189d0c16027853f060317ec43a42f381ce2aaa12cc41110b246b20d2c09f0d35013e02781a5033600ac12c82f306022dbc8b08b1f22ba17ac20487cc86030bc455542f3809e314212cc04f034a00ac5b28c4504b22c4c1f886d318d6098e2c18f5284b345840738aa0809f013c182819b034a0324005838d05e60c042e887eb04c60e941fe85eb0b060f3c056800f079a09621e7c58b0b0644049dd8bca879b39ec40d876f17a90e962f585d10c0621dc411876f074a0fc457143a58ba23d4a131c7b3082217ac131438d809e0c140cd81a500160bcc1c6833f071a274c40583a50fa63d4a1d2c3fd0bd60324056800f04b239ec40d876f17a10e362f58005101642d451f4305834a013c00582f31412312418080cf0bd6180c43687d90ee9013e015819b0016069418282f3009e0cfc1798b69157e4eec59c404f8f06013a179d161019106961c681a5001509f62c58c64834b09ec1fe82970dd24c5c3a98751264e003c49181a50dc622da04bc3fd262e1784374906525ea03f42ce818d09da45e425f84bd012e09f43ff845f0d3a12c205fc5e3017e03f4179438fa762219a1c6c00b03c712ec2fa83fd052e1ba42f0932709ce4c5c007806700961d440f1806b070f031c0134301867e1bb2027c005009d06062e985cf1575049630292171059013e4f98abf1cea2ce2005c19b041e00ac0928301009e314420885eb03020e542e981e507e228f420d881b103a39ec3ec823f1cde2f2408f812102c600cc2c189a10015060662885eb08221f3458f4059825213fa027c3010056066c10781250302013c02c858318f10d862c18b1a80b310442f580590192274c8ba8e250c06047c090886d10ee1f644118361179239c40198163075e07840d987d1137218721b0c76f15c20f0419d8ad080b30d3408a91750ba6173c58d404f833610442f5804f019201643d883f1146e106c2878515103639ec11f8e6f022a068c25b8a9480b3274c20885eb0f9a3d4c1f783c115c6014619d8ad2809f0ff40cd84110bd617ec2f0804f0ade17d41a684bb011e045409681290f2614ec033823f01da009c3c586df1cf63b2c061881b087a11843b780591799013e2f083fd082217ac3e685f5069a12ec08a812d0252019c8ba80ed004e173c1d78ecb009e014482d8b02869b17d42f083608303066c180802b041e04941a680cf070e066a070c0e1030208821c3c0c906d610448d681151c4a17ac301886d0bf6313c0d184b70fb21e4c62487750f5e31021a6c5fb0bc22c241a6856f0a764e748f792d708ae02b432484b0869b174c2f08411071a46b2180c02b16de00ac0cd820f024a0c145b9829d08120c045b48abf0a1e0fc42634301888e2dcc3c383fd070e0c042c18b3515764eec5b1430186021e0c204881b103a208442988490c0e180c28785ab0b5e16c45998ab910161e7c5b182cb147a165c056922d102205cc2168667069a4934299438788121e1c0dd85fb0bc212ec3c9853b07a61b1c36f8115025a04a429280ed004e118476592c7087a1bdc1c38b3110561dba1c3c5490a2a2d82182c02b16b9049609283050036482c0738a8f07820cec53143198bea453a092c125063231448b08aa5082217ac63a85cf1dd60fbc399412586322d641c38b372416049452d438787f61dbc40e882110a621248b085e514b6039c2c792f501fa2dac0b985cf26623b2c2d592aa860b482c1824319a2c20c1600d80c885134cc4626420f8d7209ea0cbc5eb032e4cc20cdc03517b9065e2e9840b0bd621ac4368e7b0fb239bc11f8e710b522f2201ac305032e00ac5a38bed0336458401a833d041d00d601a8341041f0f045bf41ef87ee27ec06b822300661b920cbc289032e15e43b141978056066c14481ef0336083c5f6819707820cec5bf426d8bf6023a0cbc5eb22c2102c18c87cd04da065c57543198f9a2bb2107c5eb033609ec1078beb142e102c2a08aef0632180c7128877035a208c61b83c1084a0d445be8427175d0c662e78bf6841f066c5f6820f04f6458418c83c1070e0d441c78541142a284c4fb850f0fc1083e2fd820f011e0c621c7c9d715d6146c3f083c115850e1e1c38541075e283a1c3caeb0e8e2b9218cc40b0bd61f3413189ff04d9083e832819a83df2cf45a28b4307fa17a42bc81ef22c22acc10785d307e2482443688770fb2201442988231ce2)) (q (ReplayFast.packedGroup 6 0x6cc0c58e8b037e0ed42f386030ade16040cb41b3a32a00ac1d18610832f091410480ad1739062e1d18be10ede2efa060d38d0181061e0c3939318a1061e0078c49178e135c60641818eb62c12060c0c1160a0e8c584416388f209e4762811081833b04015400f8182014c8b0884b06be003c027853f0182014c8b08395006a17a430188771046058c3b78b0882c70304029916115c504363b791bb0d2903061af800f009e14fc01580c105ee482443b8823006a04343b78b5c821b0d7c007802b167103061af800f009e15e41af810d0182174c007804f241221b43ec88b302e60b9c3a4803513f6034c43b88230ede08746278163085a0dd20b1c165177904361af800f009e15e4060835f001e00d420885d3009e48247128877035a208c3b78c2881830d7c007804f0a7e030401a85e90219050e42e85e90a4215342e9850f01c20b3c30e863910661a34390862108a21d2c2178374821b10443e68bc681bf15e45a740d790ee208c99040d587f60d4490884ed15224a44013405f9852103c0d68e3b189d00ce8b08052801f014c8b08ec1001e2ce4007803300be0712060c5790e09017e007830900be15045ea8945032d017e00782830067003c571800f07fa03542f585d30c0621b43ec8e71179200cc8ba80c110d639ec737816302e6068c02f805303c20ebc06b853f030e2f0206bc1b30fa2251430e40d5978e003e06b814301be3b0406b818116ba03547608b5d05ee003c2a287ab06724e8a06acec1021a062c00782db0c0621b43ec922116d1003e029841301aa0ce4007418b875e2d42086cec107ee0ff402986e9098e4c5c3a8810d05b2030c0f182db0c06062c4368351152201e4276905b05261f6412789fb1dae4d3a0c5c60310ee208c0a340df81ae037c0a1cec1157d037e76080d7053a037c76080d707fa014c2fd879303162d441a8841300f2444c276905b0cca1d440a181bb052633147e941bb80a60d4454884130732093c816802700863a041538b2a8287014c1fe807922261d441a8866520b613b454884131d8206ec06a81c70aca009c76b90e31f0613c4103838d1fa6156c0a18b60831706041c1840716e62db415187ab084220843e68b69109227cc16d81ed09962d8206fc0d71d822d7206bc0d70f62035c58e80d706862c2206bc0d701be062c11dc5410672291a0c5c23b01bd061e1a884132226423c2c8839681bf035c06785eb23060ce451840d78316035c06f4123963e12dc58740df85162c7206bc18b06120d7c02981e1055a15042e9840b0bd64c8451e881b103a39ec3ec8e6f047e27ec02f816301be035c0c381230f7e1f2a156c18b0477160c2e9823a852f102c2f585830f99062e5848c4f0b06315c2e985eb0c0621b43ec88b302e627ec06983fd052e062c61491130e922ef4628837505371784196418b8bd6174c301886b1cf6460c207922503150a5e02985d30bd6180c43687d9116605cc43787a70612078429f82970536101461480d50aca444c5cc87570e9219d214dc5eb0ba6180c43687d9235a389402f898503dd0a5e2e985eb0c0621b43ec88b302ee27ec06f9183081e46b4712898500590a2e2e782578b0608ee1f78f52831721ac73d85eb047a08fc2e9886d0fb222cc0bb89fb01be0c244bf802c829b12ec894414b8bea13fc22b8c40828f151420d40d5851649aa007c053028e003c8b080d5146a15e40a58a4881ab051c9608053001e0ff406a8309031617ac30188771046053411d842513b508ee184823b075e28c211dca23144a22c40cb414d940a275450588af032d051e029916100a6053410181bb001e08ec0a391ee8477014c007814d0316080c0dd8541028e44020e2c58315b505360299161031617ac0e2918300a6003c1fe80d5029907160c58ae30bd61504835418b80a6003c1fe80d51d822c9a0a6c3d107820ec455b40d586a203520a5c1bb028f029c04d8f5902764ec408740d580f22a9a014c7f71c462cca007cec100a6003c104820b0316064c06a83fd00f200a40e284b90536188c34092571ead0356029800f041606441048ec1028e381c68180d51402052c0a68d7b04ae356a0a3c5fb13210356257858314022dec8bf8ace80f30d4454884ed0d9100a60ef84bd00f20352007c34b0ade3b04029802922c20ab40d1800f052e340c08789d3164e356c712823b081e051c51442ad80a63b042b7802922c208040b98193001e0a5c68189d3164e17ac301886d0fb20ab4186842707a10ab615982ad1c1e420c6df40298bf60c2402981e108260d4454883fd09da1b2410082e70cca4ccc0e387510052166c234800f198a340c1898fd31ba219a444d44ed84361b6225ecf57257a01e40ef829b002242321e8cac7075e2b221b9c3731ff50e362cb80a7040d0dd62e787070a423f7a186cb77075e2dd2141c5831789014e029835f060a0cc404b41f38002368c2a58de2812f014c002835f060a025c74a85fb0b3a2a94656409780a61bb4214806d80a60d7c1828333097a039a029c05301920f4416d80e7061a2a94549860310ee208c40b8a5c80a71ddc0f9828307a20d7c18285fb07fa4c5c14b84ed05b61674549838d20c6025c1ba827b1b6a014c21493ad052201b403d87371b8e33ec6fe85471e550e361c6840b0f9a2952276c1e305050e361e88a5c83e7163c1e181f286df) (ReplayFast.packedGroup 6 0x7ac0cf85eb0c0621b442088530366313c0f18c0707760d045c641b3836631341018c3a8367078c61f8c070d9e143c3a692fe804300a48aa8009055e024c04d83d5038a052c50480c1001e06cc301886d10a6073c010915502e606dc6038c3d266a30ea0e2c0290296026c0078c0907762e3c1a081c4817f02fc29b42038ba214242ff88710f521dc2010c45b004212b20dbd155001205cc06981e3189d06ce2f485eb16b1067e5ab81e316a5017e02f8c5082970ee40d9814b036e067c00783b90f3628820f6c1c70411067e01481b7033e026c00781ed03d60ee42e883ef040630442c58f528407174412b41ed80524554004819f01a605cc0db809b018207ac5b681e316c107ae8aa8009055e024c1ea824683c71744284842f0b02078c43685ff0b5a16ac1b841e39082214c2d941b7836e026c00783b907de30542e78262839f026c01481c5801e17ec35b41b7813603045b4419f833e051413d80c107de026c007877b084a4dc44108849036d067e0cf802901820fbc04d800f038a073c04d87150052003c2fd86b707aa3d4c2b7827d001245541578093004212ca0e7c00f0136159c0608029038a0fbc2bc8f52838b0b6c3c182f70c0621b4429915502e62dbc0dfcb4d266a2db20dbc70718d9026e0078029013606dc0e281cf08064c5c37485e3042a12ec0df839308764f3a0e7c27b0af2100c98b87490dd2178c62786e706e907162fd8793039e03040db9171013600a4007912d22d2078c14486ef0bc6085428d8607038a14fc62541e3836e315c0e781e3018206dc8b880290bf61e4c89686c7001e012404d851b10e21ea4391869110d639ec4c68bed21fe1a5c5cc8c41016218ec614840f244a08fc24f827a83c703040db8b5c839f06dc04d8a30838b09ec0dfc4bb0d5506de0db800f07722eea0dbc00f0136052c0db81bf0bd6102c212881b1cf608fc08a882110920fbc85a838f133e48fc63c82e117f106fe13d842510422124383853c836f026c0cfc00f0fe9052e060800f0ef502fe28f852121ba17d413d409b805201768fb83db22a606249bd80fd222a1da404d80be80530174014800f181a048e07a8c4e814f10445f6405d961200a6014805d02461504053800f0772280a014c1230bd600a408a840b0d25048e06080a700ba003c0cf81c5036d029e01481bf0bd60454205823f1cf6206c09980a7077239ec43585eb001e4cc45db40a78ede0ee40cd405d8052045400782330bd6102c11f8e7b103610941dc8ad680530304007805d0052048c2e9814b014e2cbc5028bc3176617ac0c5c5110315029e060805d0052048c0a5810f001e2d742f58a3101b245fc69d87190a224ee460480b1014e2e3c13a8826829700a45e380c1005245c425d812300ba073c8c1917f0a2e052c10141cf80ba00a45184123961200a601481230182003c0e2c5410ef5048e091802900ba003c510840b147a060c5234123805201740e2402980ba030409181cf021e00a457183ef26e22c5a014cab90052242a0e7c05d13c50716060800f13ce06de07a89ee81f306e4013405d80ba313c2c1805d06d6003c06081ea811318cc04440d7a1d249bc0e7405d837e017406b80f903c606ce0078bba81f3035c07c80f5036608ec63693bb17f106ce07a83f1042208ec5fc876f103a14b410f40f981ae003c14b8c1c81af0ee40d9405d83da06fc02e89d301f20ee41f8800f01ae2ed43ca8bb881af17ac00780d70c0618140db8583183506de21284210a2a206c60a8c0f1cf615c473787ef182d03e64e981b707da03e456c879515c103e64e981b7038a035c1b089d30bd618142129217103603e43ce8e7b1c6e4cda0dbc00f15fa2bdc3fd8ad680bb06fc0f6812300ba06dc0f1c0f517a906de0df812303da06dc02e81e307e2174c20585eb028a109440d881d147a39ec3ec817f02ea39bc11f8225134e00b4184834d22b9078e2058183147901760078c1d036e102c00785710b0228f402e93b1183d06de1f885d3081617ac7128603034621b43ec8ff50445048e58e81bf036e078c1f6840b0ae2160420d881b1cf639bc0d1812281af102c06b41e3801e2be42b8858115f64ec457a41b78182078c0db41bf818206fc0cf41ed8ade030400781ed0ade081c0df85eb08161f342b7820703c606fa119c0c1157d081e2b780c1033e17ac20587cd036507b61b581eba2e207a6301886d0fb20da20f1c84b038b0fb47a941bf81822afc0ddc0f516d906de0078af915ae0d0c55a41b3801e2bfa0cfc00f1699065e0cf82191fb1062e16a8604830f038c51f4087a6f6021c0db858703d5021e20b843909b6062404385bf08fd03060c380c10316065c060818703163b0410b91550bca467c00484030312484c06585f903d2228c4b98346832f09c48c6418b883e03020c3c1bd018103d69a987d910da160c1c08390818303d40c385d31d8203046278bd51cea2fe2060c0f50182291a0c3cb1d01eb03040c381970b9e003c0c587dd0fb21f14404886d0e0e30341fa8ec1036609ec9028bed14622f1c08a82cb01b203d40a887c305d6315c28b808104be31049b48b988367003c11941979d820ee4015418ba6a628849078bba830f2c242fc8e8b1d8200ac1d18b0481834e3476080c10056313c1d18c3081833b0401580c126a61f6440e886d00de061c383802b0b9e)))) (q (q (q (ReplayFast.packedGroup 6 0x32401587652076000443681810fb20fd48f8831e81834c1c1b6405b8bd203ac5848c4f09ee060c2b88220806b016c018802b004a107c01a89d1155210241f685bd0b9e031455788210a3626b4424860705121334441405b81d6032413d85e90ace00c4015803507da0ab42048aa51dd500d61568a92806300d45b68031006a002c0f18b4d0b9e030401a80310016078c5a68a5d01d6084c1198b6e806b00c401a800b14f6066c027c3b717d900d602780350062016c01881230bd6002c0f180eb04be307c90a8aaa80b7002c0f1805b01be03ac2f0800b0976080c2fa834d00ce045409480ed004e0964765843d1105037e60f8c75154a067a02dc5d300161ed454182d91551013e01a80310016078c57f822514a900d6018800b03c600d407580fd00b6037c1db804f183d037e07580fd0016013c555405b81d603f4628804f8742232201ac00b009e016c60e80351505016e0da83b707da0c84554404f874a2a4a01ac5cf0f6900c6018803514ba078c5a683b716b900d60108031006a2d741e0833d165500c6018805b01be008442c8777009d037e42c800522ba013a02dc0350062278c07b8a3103ca2742018c03500620b84374888b0e9239e4010915502e64dd49c182150bc2037c16a805b04f5037e5548c4f076e307202dc5f50c7900c602d803100421bb408b80df033606dc16c8bf881bf008437689d301bd045e01a80f780420cf450083c1146100c6018805b81ce2a8c53d867913a100c62f280350042148c3a480c90ace4574018804f969e0baa018c5670192457413d80a71c4a06ac8d6821d01ce291c51f8a311176286402d82d30772047c21880310f96061201ac17716e600d43768021009e05dc5a683bd14b900d601a817701ee2db400785e10de6200c3a486e700b503de01a826d02ee17a428d8b6d169a1c1c2b8852110da0a5c4298abf054e1b6c52e4035806a0a7407b40e191962afa01ac17704da1e0c06482db024a21ac43687d910a606fc01a8b6d16d2243c43887a90f8a146c019828b01b640140a8811b022e1f64070868d0e42050a0dfcb4d0f062da44658abf263206fa136c9f302ef09bc01a804f02ee09b49798e7b10d61c1c63c426d949a05de1378035009e05dc167826d001d0b3e336805322c2278c51b8a3084df0b3c1378bff17f2173c17842cf84de0b3c17385cf18f10b9e5a78c790f7a00842b886ec859f09bc9798e7b10d6146c30390ef0dda00843bb426f943209bc51082cf14921bb42fa84bb004227442f08a470bd61614466819f10da278c42982150b96147c36d42cf88220b3c4e893a90b9e291a167c0211cf20b3a137c26f05ce0baa178c19b0bd6029c4d68bec85d7066c1dc8bec85cf19e46398567123d0b3e4f182d9148d09be3fa8a3080f30fe4276807906a2416c548826e82ef4bcc28d8e7b10d643ba0a1c2cf0af21f640bb861f02861d6431542e19cf2003a16cc571033d0b562e782d38e0e14842b88fdc85670d641ab852a855b108c01042a79cf20082151c1c322d90326064800500410a763768020812f025c4e242978aa64d4a149c0cb11450a2e2e78af1157e2c5c19486cd0ae21bb457142898bd22aaa141d3110c7909f60c08b1e84eb30e49624263a2e64d4c5ea422f9eaa36ac117425f8bc24c9c25d82030cc1095e29085790721093e41b82450ed9091e3ad8c28848b05e40be8b06847f06e43e040fb81f60edc015423b8de6421a0e2c5e1025d02261af800b0111048e09181c500da30341e1812284670edc40a422d915608961db8b08838b0714108d15701d5071609188ab0246049e1e18b0882470ce40058a93001629ec075800b088e29bc3b7882110920f3a090c72f0a5d03ee005938d085103de06482f281d7002c0738a930016039c02983b9150502269c682bc80170084198800a80a3007c075400b81f6049c02880210bf61e4c00580f7033602240278c0d0bd6174c1f88c23083a143c8fa8c188113066c0538051046e02b423485d3004207840a28579207646b4712886d10ee048408f81ab0fb2208c108898518ae47d46248c4f0a1e03840448d3281ef01441dc8122801703ec01080f7038a08b40058225089e2d72116c1c51699089607b8021038a01441f28b5c81ef014407a802116da024604880f7099d087e07a8bf8842301441f8844f0835049e07d80210bf61e4c8fa81271bf503ee19f802081d71b24393405180a2008407d83ff045a0624337808d01d613ba028cb0900420f04028405b8ae20dd2017c02f00b504be037812e824f1f7c093405587fe0152103c5d725d103862ea80e0807715bc01d40a78816029a101c12d063107ae10c879880db078403641e386be0c12027c35f009d00d61af8034839f131417840eb81d60b4a073c1e101cd015610a8054838b0cc401541b7962e19e4578419f87ea067a0d9c36706ca1aca0cfc5cf0306033a0a5c4790401033e2f5845f0c05030607a8abe81371544602402982d2077a010c14b178e052c067814b0136282406080210052003c0e78b5d14621fac6068bed066e02fe1dd8b988053026c0a5802101822d542f58c43266221b442980290806179404d814b1886003c604874d14124554004921302e6062406580be80430084014814b0136312c0f591ee804307140a5809b141200a4060800f22aa00240b980d30042) (ReplayFast.packedGroup 6 0x104c10a840322aa467c8b4912d031219743aa83591db60b5c5488026805b007489083b9038200b4004801d0092014e1a580050a7e4844029810301322a449c487410c75014e00292110806104c2ef853f042a04649098edb019600d629592ee805b0074002808b0a7e085420983ff05a23b6c80391910ec24e2200ec00326ae003a002c005006a45645ee801d00a600d4016834680a700d4339801d803a00d48ac800500a62d3493887e710c2026c60e401d806a00140298055003a00d48ac8005169a1804005401d806a001473b80d30116070c73c9159169a10242f6811d24e200743f487c5029e02041048599183214346094055a2b23032029c03522b200145104035800a45840018c208067000c0d040318006290a012c025000606844f88747144d00960018c030e8e2d2a002c025000a107c0029155031200b400484030bbe17cc29f82150ce609c490990270196172c20680690a5500b63c8834e804b0094015c00326ad0096002800f0be6177c012840322aa114c882843524820c72012c00f000a19cc1a3402180063152007c0031495002e2f690b4800b0ee400180050bc614fc10a840318aa34348aa80f1031217340018c55097617c42e582cd23d90016002800322423152002cc4f1462000c00480d300162d6c2f6800480170f543818c411892042c62b40058006311c6298be90a260c2a001c0251d82000c00780250bf60014199808e800b000c0078025066600b42e9800300a600ac2f4800b000a2da44f98b7316ba1a1c0924005805a0094001800f00a600842e985fb0016001401582d107f20d7c3c98cc500be150401a402d8006014c015800f0062009455f8021079a2c12010c1eb00f1000e016802500060714075400380062d34001802d001600840198003004a00b41988bbb07ee002c54185d3019e05ec60e4033800600c457f402d8062000c0128a2115fe30342a08ec1169900862c78a82800700843bb80028043000c2bc802a800700b4001802101d600942f08033074e04bc5a84033804200b4005808914b900b600180210bd6002c0a28025061200cc2e983f5019e180c0bc817f02ea21b446884d90fb246b4712802d0d1500ce005803114aa0e9c582400380aa008407585e1004a0fd42e9800b0066016c7e881790fb2033c436860300060efc0dd400381d6000c16d405b80162aa4555819f077e297202ac03107722c22010c06d0042015401583a3012e2a2202ac3a300a9008603683ed00622164010802b04f6465402d80bd0fb221b430185eb076e297202dcf53157d00860188021006608b452a40339156016a010c033004247d42c6802480db01b43768031161228c45e39183004a3b048b840bd8dda00ac01888591fa2098c4e8406d806221642f481e880b7095c55440338062039c01280df004200ac02d83a300aa0ccc019405580622c1412b8c30806700c407380df005603dc4e985e90c0621b43ec805b00aa00cc932802480ab102c2a089ad164500ce0708b6880630154019803101ce01b405e8e79169a307430085cf09d102f6019803100da303204bc06d0f4100ce1de8031806600c452e80559d820092018c0550bc600cc0298031028a00940838a6f1526109441088490976025c124827a812f00cc1e74055806600c40a280c904f62a8c2e885eb0a2218144358e7b244a2a2443b882300a6009440c81eb26e9013e10a87b6806701540128021026a00cc73c8b6880670094010833300aa00940108135005617442f480310a2218145ae8877104600cc5a683ed009e051a02ac2a70062159c02a80250666008202ac05500560094205804f012e051401080050bf61e4c8ae912d1c4a06b460281910606232204bc40b0bd226b41d18c3680ab01548b08c0c80ab0eec04b404f80420b442fd8413009e188c3c98054812f0084012832f1731013e09c85e505a20ffc10a841303d63b6c9b9823503ce0a4409f826680630844018809708060854012802100560b4409a8035804a28844f987b7079a28a2018c0350062134c075403586be100c2f28025061217ec018800b01d63b0407e92f50266111c10987931d961b2c5378049154a16747158e691e7a358c6be825104c205840168dac80630ee4518402b8042002c3764025806200940158035043e2bc201ac02b055a013c53d4025804a00d40f081cf006200ac1af80c1017a03d46c980fb0e261cbc39b87351b1e362c6c686430cd61ad437e86d081f7051401a8031005608b410740f582fa05e458e40c1818200d407385bd00610306012803501ce0514018802b1cf2030413d84cd01ea0edc62b40f5806a1e8c018802b0a36181c43887c5076e31040a983a7022a481461440c18182173c1db8c4e818320944368805076e313c62b8bc702fa0b5428d82cb07e61d2444586c703660bb2012c03501ce00c4015821701ea009442c80c101f63f440bc87db10aa0edc6278c510bc216142fb825f0392186207dc03501ce00c40f88b1e804b00d40738031004a00d401880c1005503d601a80e7006200ac45580c122ae03ec58440c1876e28c201ac0350182045c52a8031005603d45544117804200c42fd91f507ba1e4a07bca4704ae278a060c031005600d406080df93a603ac0648a5515462744144818a818303ac01086ed13a6032401880c1260e00c407580210dda)) (q (ReplayFast.packedGroup 6 0x177402a40978bb612ec977404385be031c0c3401d8a0204dc0218415003a00ac12d80030bee090c25484fd0b8a15b444f8131027a096c89080970286125a09ec25b2242025c5268153092d04de02183df027e04f409b413f805617dc28384c3086d04f62fb80430486059c293856d082a00ac2b4813d0952096c770801d026202d400191211d5a1cf444f4137826e1eb40b34139849e09145794043808600ac8fe8ec107b60f6410b937322420d1a047c44123ba3a12021c7c903a604e400e802b04b6000c2fb85010c2e39b4098813702820b740a784a902c205ac02180bb049a05c439e8ee1218e0a0409f8589011d05c617a813f1741010e00e802b02721f240e981cb03a217dc73685010952185c0b0816b02820b7412d813102ce000c19e82bd113e3a8c0218fb10e7905ae12d85010262000c39b9025058a1f3c44f8143010a33e20b0cd890055053e2ef8385242504e67608139042e0fac172802b224212a42fb92cf09b647f415885dd04b6007477b91230abe053a0a9c50b147d053e00187cf113e02140a1804306ba3ec4698876b1a5d010e00187cf113e050c0428cf9258a010c1be83468287143428c8c72827f0a7c3254139803a1f240e982bc805700ac02a800e80434584010401da72604e42ca801c827304e42fb80ea82734e4c00e41358dde0b0a097c12508ea34d2092c11f0246122c2398d248247123c246844c823f08349e1849108f6395208dc5b920fd04661eb928e822f177441e410da2920152083cce319ce12046744007888e001c001833b020e0f0c5cc410b8eca00042648ba6820f001c22383c50005040e2ab93ae81fb0f0c06640f78786000a066c76501f9027e7ce8054812301542f8806e811b177487a4007800e0152016c66303b5001e7ce80550b32023419f833b000e027c01684470d2e0a043578090813f027c19880550b3216543b285dd067e0cec357885b000e2e8400080f500b64af47ab922f05fe1b7204fc0550b32027c620833b00aa216c2ca85990802027c5d0833f0d5e001c02d83511eae030417e82ff047603da04fc08d0d2e01542cc8401005a0d44060833f06761abc0038090805b01542ca885b0676016c5cc805510b6165402d802c811b0cc419d833f000e01542cc86af011a30fc04f8b968183431c5cd408d8b321abc2ca808d009e2e9404fd2bd1eae427c863873c812333f46f884831bb102360278c6280c3029c120400780aa177487a808d000e016c0664007812202b404f806103fe001a030c0550bba0184200815b02ba02b404f809306760cc407580e70b7e170c17181a5224a08149d581b901820dda030c0611e6103f607a8000806f44342218e89006d033619d802d1731001e19d840102ba1c041be8307227e0334078800707822e8a07bc00718b903c60038c4881cf16ec815409180aa18540fe81ff02b605742ee84010c261e343c585bf0b821bc417c80d1034a05c49d5835b0ea9013e07e8c79009e1b5461185750a421d1c04c80e707fa17741f88c370ac203c45ed826b012103c612e93bb021a20042988c7281cf2ffc19a809187822eaa027cb73013203dc2f9804f18d201be2cc80ea809f11a45b9809901ee17cc10b81030a7e013c9d391fd00de024407384cf05de0f7c1eb80f081ef2dcc0a280f7155d040e10e80fd878602641dc8c23164603ee8ac801b000503de526938d075a30da06fc0df00a90186049809f03fa07fc0ae815b00c10396025903e81bf4e4c037809104aa439c2f982170e2647f409893a701ce06f426782ef07be0f5c0fd861301be03943c78b831e8e15ca072d1912196119c07240f5848e3142078c1fb01bd03be1e18a9c81d7177430740e785de3bda070c2550be6177c157818f087e4972044c0890c29037e684829306f5037620592632455035625d85f11d52094c28140cf8bb6172490e40cb9872404475440c98bb644aa063c0e301b22c5a019c033001d030620c82fa817b1aa478492da81470ff415884150be6085c2ee83510c6a18b435e86c30ec23994451839a8007000c06e409b80062ab204cc00318fd025e2b48eac811f361c6c584751b09022e063815726c902262f793a7026209943094087a5121dac93e4079850a09cc1eb884f02cd01b6038846680d313d42ab405f8bbe45ea02dc73900aa013e1dc804f21e20ebc602404f8772013c57f8b4d081617b4990881b103a39ec3ec9229022a30742eb89fb01a6057c05583c11709015600181b0809f000c0d885dd00a6013c1dc8c23088e01d460c8c130d2e142c0348edd1be1013e5dd804f17ad014e00191210361013e5ea86d515c500ee0018c668063028c01d803109be120c7254031891e0c52016c3bb1819008601080258bbe001487a827a804300840018716800b00147608003005a45640d0802d22b200c4002802501aa1a62018c003005a45641fd800505a204d402781a1004b0d7c0128030805b01540028087005a2d3400e80551cf2114c0048049005a30743a380531809015602d8005003a00b429f879100aa05aa02dc05b00be00742ef853f042a100c8aa800904e2484c0c4933f019617c42e593af09fd017e02d805e80d3307460c8c230216304a02fc02d003a001402f913d0039017e04580190cde177c1ff82311cee03bc0ff83110ce20cbc17e8f571709016e381801c80ab) (ReplayFast.packedGroup 6 0x3ec1178d05170a0ea45c540df80ca001c100813302be45540b140c78f220432013c077025213d436480270312065a04ac4431dc2052a01ecdb3162200f468c408f811e38f40dc8d1e811f0714110408d80de01540018065041205d40b481df00f6023430a8737023d0236001820900de01940ba816903be01ec046808f0d5e047a047c3d509550236104806502ea05a40ef8073000e058c0af406f8006023402a406580aa17cc0cf8065011e000c03783c318ad023e9c9938d00aa17cc0cf806f012a10ca032c08f0682019402a4095842231f2047c0550be646747608121030102260de8cf880df0384389806f018e01549d381cb011247f403283d702623b040c085f301d61574306801d09fe023c0d584c3012a053a063c0e100de037c389805523fa01941eb83df271a04c49d38ec10302031c0af82bf1f760ddc15e406f8e260154032938d02624e9c7608181015e07340af806f018f001c06392330221038602a8f191d821c4c0c085f322aa467c004878522ae1a3c070815d054a03a481380ff02d24c6c2cf937507aa12b4792809d18b103761f8836e818b089467c406780ce03146ec81ad1bcd03160e081b71ba5026e1a882010dc202ac1eb829480c3018413f830e80cf378c6ea81b31be101962f882171d8204c4033901a80730b442098e950909002e549800b14ba037420a809b0d1e29541f88065028200e453d80c5103a1f640c540798016297404d80790005037654483af152500e601c89d10136000c06980d9243a1bcc53740679f26025c79b8f7d085500e601c80658136002c52e85f315263a0c20a87668073002c0988a5c8017002c5378a930006026c379803914aa4bb440e87d9045900e60058a6f1cf2000a005c00b14f6026c0018065155e053401c40659526000c25d809b0be2002c53d840b0bb601944e880dd0406019c26580ed01c607ac92a932081bb002c53d809b000612ec2f8806513a204cc281870d0e1e037454987d9103a109206ec0030136455c52a8aa90bae12ec2f88a9307de176c9a98223150605cc06183fd01ab0d4c1bd40659526000c25d809b0be2002c53d83ef08160514990881b103a207c73d885d0fb21f143d4806504f603742f69223244a04540d18a890a063d44225811d14aa085420180971552147c2ba854d0eae0acc0c340658136000c2f885db00ca1c3c38680d514aa04769078aa881ab12ec10a814901863bd4355813524b1019625d85f10a064b5c08a81c903ca46cc0a8400b95260fbc20582370136000c184806513a204742f884bb264242d4005881b0b4609ec4068e751e92295437b91ed25ae129476640658136000c03287911cb5019654980030136455c52a830908164c8440e87d900ca045406a822da43a034c0c5cbc90bae2aa2032ca930816000c8ab8a5507de4c8440e87d91036203473d82cb11a203741d78239061e01940c58aa8839b164c0e641b199ee06c467a4005800a09ea115ce471cb206d469842259be207446ea42219a4e06b4697421f8be2084c8089036842717c47a890351e2d08463ad8c36841f33ac2a58cf6841b39cc1ce406f80aa17cc03780de84171a1427c8467040b09e40af40cf8bb6033c89584951d5107c683b9045199a3af20f7c37b13d6496a0f2c1c903c907ae099921f243a1bdc9ac41e982e20796071872283c70804105814f02c610ac8d88fc902bd077600181d58b2a016a0e6c1cd1ded01662f8805883a704dc81e403b890e00ea0e8c4890075073e286803a8393146401d41c5890600ea0e0c481007506fe2be803a837b11f401d41bb88f600ea0dcc477007506de23a803a836b11c401d41b388de00ea0d8c46d007506b6235803a824b123c01d40e38d2e00ea021c0e30085028e051812483571cac3e3403988a600e2070c18901c1055e0ab8862811302240154051803201420d0c0330a49067e7a68054833700cc11541918066399204ec0330139062e2eb81ee830f104c19241858bbe3e1c0208896830703544914181868a001c1a4417f823e053c2c9844082fb1ab43534085810a00ea021c04317a104f60348466825704ac09e409581420254013417997222b240c18b8082ef01140164175841607740014031806212cc01d41718a1600ea083c03b020e22a447e416b88b24b6c33d814e805b40040168444818f00340088cdb03ad00ce06385dd0065054e32f8f0c8273078409c414d8be2053208fc4b1023e00ea0a7c4ad02871cf401d413f885e00ea097c7d7172900ee01d8c4081df1dfc6f9403b807604bc2ee90f501dd00e688286e9238e1e4401c85dd0be20a0a065c0cf1fce032c90f41058de610040828fe680f33c642f885df042a04fc25d807903a904fe25d86a503a904be0978a9d07863102097c1431472319401d813f161e04bc8788b610bda310420583f1252e39fc9768c5d022a20743ec921f1d5240440388c611c62175c5f74143988200ec632813f161e04bc8788b6100b60d441fe8c610bae001c20583f1179a109440d881d1cf61f649118223034605cc370413f988203bc01d85df1d220ee4609413d93b24ef457b412b82562872083c107027a365c2478d98827b12242418d9c820b44ac0828036825f10cc632875b1855049602a80328247177c7c38231258a01ac125411f823e0494091812f1a4504de3138cc2818f))) (q (q (ReplayFast.packedGroup 6 0x2e6c027cdd9038a0892026c0550bde32340d78e6d07d201a408d402780260f0c02a80270b260132024cebb0dbe1af48ed837319ca33646478cd30b26074201ac5df0b8d006e1a0801980362e62004c0530012004c032800700362c245ae8bc7189e17b40d383f711ae04bc3ed876b10aa081a004c0130786315c00c8013006a0f0c0048335017d002600983c317da45540b9800901a6455c00983c30afe0fcc62486cf225e313c40385210e9a0ada00cc01900260f0c60640358032004c003803507862eca01ac3bd00250066032801916ba006e1e180128033004c02a805f02e60f0c627801b189217542908c5707aa069c2f680191f3205740ac85df0b8e0fec2bf853f000e01243c7804f0a6a04fc77f800700aa006c02f818d0bbe08548e886350d7600d2027cc4910a2215c42e87a90a9e07a422584ad0be23b248e84049989e17542908c5702e614fc3a487531d32214442b885d0f52153c0f4844b095a17c404e80bc8033006c009800707862f1c62b86cf1891004e02480190026016c02c804e80b7006402a800b0026176c87a806f18f9012600c806f18ad006602a80490016019400c805b00ba07545ae405d8026015400584bb0be21c4c2ed90f5000e023426383fd06a606040f8813301290066005801300ba01ec02a800b0026176c87a808f0032024c62885ed066a029c00580ab00aa01242cc856f000e038c5f68bc7189e2c2460682cb0e3a0ea43a6822710a2214c61480d31cf6203444e815f0ef204543ab80608127015438980490c16023200cc08f00aa002c024807b0c161664812871303020154024800b0b32004c2ed90f5000e12ec099837f03e2140c7a8870f062e1c348088019001a024c3b480d3013634145c88b931592089c5c0409b87fa0d4c0618378811f004c02a87130016012403d860b0bb643d400381d5098e0ff40478181097604cc1a981f1012b140c25a8378811f012402a800b03aa01ec3058713011b002c19a801300aa0ff402485990bb643d425d835301823b340ac818280f7015472d801280df0164009405ba2ae004a02cc4bb00aa17c472d87350e5e48740ac85028093015479b80138026027a00bcc230d9e3022009c003002e012402c8013021a01542ca806f00b607ec0e1807b0b32001c812808d029e041c7398e2902f2188c13b8d04811b01ec02a8599088243548ee866302be0154306860b0b2a1e3c0cf813707b20f5c0c0831b0731004e00180170092016403d80550b32004c086860b0c1a40940a7844121aa4774331815f00aa16543c7819f026e060418d85b680ff023c72b8d2f036a3912009c07f00aa16542cc8e73000e0e743448fc3026e1d84890801280ff01542cc85951ce601ec003808d08ce1a248c885b722422e0c0ed407b80aa16542cc809303fa41cc03d807f00ce0e7c106407fa356074c1ce407b82ba01ec1ab8f59034901ee02a85990b2a056c0fe807b20ea3d0202cc049002e0154001800706a20164056809300fe16540fe81ff20e6026c19c807b01231abc033407f812605740ad8055000e046c073807f034a1b2411f407f86a2034413483e107b62a9c0fc930480b3000c00b805501f601fc02a8209038605d436480e700b208240ba8193038e024404a407f8006005c02a80490b3216540638ea306a21abc0c0814300f7104c73981951e81012600b80550006001c1a080ab00f6012407d8351013e1664751807f029e0aec160916307fa06441bb902d03f60e7203fc0550b3202ac03d8e7300fe3a0404ace7300aa001c04684670be203a4344812901f20e72046c077040901fe0038055115217c406e407b8b2a07b2037c1fb09263e1a024c003002e02ac02a800700de01fc2cc859503aa0a6403d814f009239cc163407b80aa000c00b807f0b3216541a0800700f501fe03780ab00aa07b489e805a80df027c1a0800700aa16642ca806f00f70aec8b1807f0cfa464403d407f8d4e42f409b807b83b60f647d4406f866a001c1a080550b32013462b8c0d18922f1c5f68c4f02e2035c09f8e4305322c22026c0e318ad00a62f780ea804f3bdc02a401780aa000c0328007011a02ac03780270b321824104816908f2077c00b8073227a0b22013c06f00060234055805500fe00a402680fb2272001c1a080ab1ce601540148065009a01ec8aa85df0c16009c0af82af08ca012433882c680f711e40c7820080530194104817500f600a2026c06500aa02ac04a8e73000e1774086860b01ba22a423382c70c5e078c026802701d10376006812d01d101fe0378003011a01fc03280ab012a0d040a782c100ca025406f805b000e01941fe80dd02e608040b192a102be04b40ef40df8eca03d41158c4902e2315a06ec065000e03743b281470002207413e87d904463a342eb8c6c80ff455400180df011a02ac032806f012a053c15d81fb031213ac3c2807e81bf01bc001808d01560154032820902ea05a40ef80731149023602a800300de023489080ad0d5e024c00390730216019c73984670542188c871408d80a6000c0378055011a166406f86af00ca02540a740df80a60604001806f01be3324029818100060154037808d0b32001c07085f1026644e407440e1800601bc0468053030201542cc8e73000e182c09980e101d3057c1058a4081c3023402a860d0006166402986af000e) (ReplayFast.packedGroup 6 0x428c037405d817a029c14f800900aa413a024c0af00be3b2c059814e806f0a7c01b40458932011401ec00d017100de01b909f0073024c1bf4037815e3b8c05e4033a30a3ec2011c923199a059200cc00500b5003607a8005811e00340558013006602f476e800500350036011808f000a026402e801907ce024c0068cab024a320a011c08f0156001404c8df1001200e4657805d01da0062002c1fd0012008403d8069011e02640028049006e00f402286e302a602bc01180cb24ea01ac1978f388093023c04c80ab004e408c0248091007201da01bc08f00ce023c04c800900f602ac0389011006e029404680390115023601080690136028476580f91e89022e047809901dd00de038808f0132002405580b7007e059401c80ee800b4e9c80d808d09b60f5c04580eb018e001407d8157006e059207dc08b011a03e606386468117023426d920d203601ec0558021011603ec07c800702320afc0c040fb811a4834055834681f3018403a407b8012029c055807b011e00e46fd40efa0460e7c2828df08037006c019801881db024c00640538cfe02ac02940e587923f0a064c16d13d63c7c0238164808303240208cc72342406a070c55503ad037e047805a8177002413d40899e5e037a01ac03501ca047a036c0092766119c4548623115a00c4045803f01c1017602e80ba807701b405780bd00ba37c40448ec28037006c01d4077813209ec0fe81f280db029c01380bc80bb01b40dc81251bcd003602f805d09c2443403b8011001a040a062c52102f61cec2eb929a8177378c0448df0812312ec0498155017901fe00482c5017501f69a081ee80ef13748ee406d99fa06dc67b401b803606b40e28cf680c7248c25d805f0aae0176945809700963eac31386230d8a14aa01ec4a320e500ce33f8052802719ec029400780121cd400380f50d8e00e40098f5f0ac601b2009c0f5000e1cd401c803d0026018c01980ba8027004c8ee8dd4807b07f48ee80c51baa3d7c00940078e6a001a014d01b08c201da003d1dd000e00a407680668053001c014916300cd00a6003809105fe0b7c14f8029000e00ce1628066805303d401c80070136053c32a8ead004e014c340822b09fa19a467680330efa171403f856d005209ec3f687f90eb60a1a014c03d26f236ca003c00700ba19fc01c86c71be21dcc077400781ea026c03480070f020024014406d81de11746f8402980da01f410a8271242600a480a407d8072014c0878df11a9a038c63993bd149901b601c805300d9001e02980f5000e00e403e806d813201b407c407d8006001c01c82df00a603d4363877d0d8203ec03e806d1b66199c062407d81de37c46d1864501f609ec739806d0352371403e8cf881f7156c28e82a9057901de03b813c81f3477406240f580c20132076c73100ba014a075c09900b503a602f821b1d49027e030809e81cf00241a5402b9d7600aa070c21f0055037e109802a819f033c01540dd830a00aa06bc177005500b6016802a8197032c01540d19e2e00aa04bc09700550326091802a80eb01d401540c78cee00aa061c4d50055008e011802a81830d3c01540bf871200aa05ec25b005502be754802a815b1e5c01540aba24200aa053ce5b0055028690f802a813f43d4015409d9e3200aa04dc60b005502662ca802a812b164c01540938be200aa047c599005502362f9802a80f71854015406f8c1e00aa034c60d005501962ef802a80c31774015405f8bb600aa02ec0071705016e79b802a80b300ac2ed86ef0c7d015601585f11ea20c8c12d404d9dee00aa012c02b07fe177c01282308073005c0268a3e804b00ac01281011ced0096015885b004a08541ff803880a71abc00786a6806b00d467d8de5036a375a027cef508b63cfa026c171002e2932024c6af001e3ab201bc045006d00be20583010479009e7b7800f2061005e0e481cf18e5003e00b800f1bf5005e32a800f1be6003c32d86590caa195c3508641009a36cc3c980c90322138c08b80270092002416282bb068e0c241b3812b002e33746ae83af005d009e0c8810f009e0d9c1b280271b3d013e0278017802e2eca027c3c303b9012672280491ac101367ce86a10f25012626882e917a100ee0098dd4806700cc6874035836200ec0dd8dd2806738b40da8e2e805313cc2cf4027800e0e2c0ed401399f206d46f1400f8d421a8c007801318e6073c0048a4c803733d40dc8dd280271964350800f00260262007c0090d4605c40e48a3f0d460724007865900271954064400980260f140044019818a006467a81c119f90066092804e8013004c1e183bd181a004c1e180190012314200cc01900260ecc407401980aa17bc00c8013003607841a8802707ae00a40ae80af057e0b1405082b91f3203ac1bb8b9b02260e742ad80668053006c00c802900aa164c01383d706a2030401983e3066a00d479d84f3029e19ec0be403580aa164c01383d706a2030400983c300660f8c003803502b201a4766814f22c603c201ac05522de00d4003815f0e12487c7f44027804e4b4c76c855f005300a402a402786a20cd400981e1000e015414782b9056a0a3415d803507fa0de41bb875301860124013877d08aa1afc0cc8f1f09ce05fc023871e804f004c02a835107fa0de43a8875306ee1774024877d004e01340fa8dfd0b26)) (q (ReplayFast.packedGroup 6 0x18410e81e107fa002c10b8005001e0034627829b00f5003e00180bb001200144018c4f0e92176439d400d807e026c00f84bf012644ec29580d500f9001606580d3178e47fc00440018012000406980cb23fe2eca000c001000e001401f8b490012020400180bb0afe08740f08c0b02721cec3ed87d510aa07dc10382bd03461d2481c880301b100160008b49042e00240038005000602ec2bf821d03c2025c0b280c9094604e46a0400987860022003c3c3000e000c05d800d0012200c3a48037189d002610e80e7001231240628d4d043a078462780ed02f6361a006c0070016085c00180bb189e1b545ca80370fba1d2440483b3178e303461483fd032210541a886c72605001e1f88007001a1bcc8ff80d31246000c05d842d00f6313a006c3f707e22f1a003c3f10006002410e800d018e0314066800701723532003c003001200340628cf901060fc41fa800b000e30345cc835104d6028c42182c6801b0fc4624400b80020672003c3c30012001c67c80c5001601a4624400b800a126c07a4007800a0184003849b0099001e0418b99000a1a7c00180bb189e1b5460680070322066c3a484c11d8e0294103803701a22fb437b885107960f1c08a9134800f000400180bb189e1b5460680050d3e001c0078b5d0efa03e402b83551d8202dc05e8f7b0165001e62786d5181a00ac07c81a0800b002407d808519f20784004807f0009000e00480bf000a02fc001805300260072001c001001202fc04280e3043a07845b6817b000600cc03f8d8a800703ec67c4001801a000c003800b0022005c8aa80211e9e12ec3a781a70a7e085411b8015012e05b403b913b1b4a1dac00040159e7a005422d80ae802f455411b80110a7e006400d81a70786005a00dc0210c6202340b4804a803300441e181a70a7e008411b801703b218c479e90e508b601cc06885010982009405b80ef089205aa00bcda3018a3122008c065015a02ea005c0030042002a003c003004201e400380038006049c01e400d800600240058021013100261e180c0800f07840038011016a040403880af080600b40148066800f129400d400581c603ec6f84003800e08740018009000a008c02d8008800b016c25d805f09f60014006801b0076118c2ab8051190632ac02380dc801b017c07f8fe702a60592004c21d0172010c00b8d4c800702fc003800900c202ec02780750005002610e800900b6037c25184a7093a0594057804901520362004c0910012016c24d805480130874053800d0efa1e0402c8061001202f405092d708b202ec09a85ed008204ec21e8031000a002c02281a7189e00bc5ea40098976079c0208019000a025401a8165001201bc01c808b1f160b1a01ac43d09ca04ec0704019896200c422d84f9087a13941e9400d843a033c02d4007803200342008063002e018410e8035000602140b08cf9000e017406b80f0806b08740028c49018e027c00b80bb037e357c03680890069018e030800d009a001404a8003189e011405d400d801a03da00cc05f00320412028c0af00b6006c07084e50156018a00cc019001602fc05d804f808a0f0c627401980be1bcc7f380f310060064027811501d6001405d85ed00d602c402880e5010d01462f68050810f313c41a86d51852303415186c9257101ae5cc805187e239fa027c05f0de63f9c491843d00b2200c20080af0142013c22d80db0ca6021c028806a8157320c042800a8053014c0098500801300240144033801200ca049c09301d1004e055801280bb00241d540178156005c02e40cf8012033a021c0090085040600491a081ff002413a40fb83920172042c08500b903e60498ec881df02ac79d40ed80120aaa073c00909ed0386718805c81bb46fc02e40db81563df206cc0091e8903560498ef4816b002405a40cb81b20172063c0db00b90316289805c818302ac62b40b98012043a05bc0ab0e2102ce05586f4814b024c73640838106017204dc009021102660558b22812302ac00483468113002401f808880bb0024518800d01ee017402d404f812612ec02f8f9309fe013c0f340278012009a02ec05d011f0014005405d87860172046c009105d022e04980d480fb0d5403e408780c218da00dc0ab003501ee2bb80c48083086402040778e7e4332037c0ab01cd01ae055818080430024010406980d601bc03b807b029e10ec6418001017a12ec02f809300d21a0c8d1822880d70024037807b190609ec08f84bb00be024c10785cb00ee01ac215407b814e02f433d84bb00de01dc02d84a109ce320c04b872520a2024c76480570e8a13fc324832b064e3dca03bc02300b501be02d8095007501ae002816f0976024c27f80bd00e6029c0708ec102ce19443958f7c80d33f9405e405d801228c2025c065112d011e0258386804f025401340458bda069c0bd85d7010e0f1c01b876b025d01062948096807b00340054029808e2b2c0844011802200fc06e4027818208540328029000a0104252814f004e0072014c55d005100de1b18206804700142cf4019853e024c02e80231f2a017c00c849500dd006600c805d004600dc25d809300be01bc14f803d0b3e431c6428556807b01c4022402380ba024c02f829f1d96008c038803f007a1274037402380d200dc14f80231a0901a614f805f12460174049867f0caa) (ReplayFast.packedGroup 1 0x3d4047800307fa000400580c3000a009c07e40058002027400540038786169a000c3c316120f0c00180bb000a000436a8c4e800b002400380030176))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28875 : (runProg 6 (evenMask 217) (s28875,get4 s28875 0) p28875).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [12, 60] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [12] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 54] [12] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 54] [60] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  intro h16 h28 h60 h63 h64 h80 h88 h96 h103 h104 h106 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u92 := (R u28 Z1413 28)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s28875 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3505,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z612 u80 80) u92 92),(R (R Z4798 u63 63) u127 127),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z5587 u96 96),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R Z2457 u16 16),(R (R Z7470 u16 16) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z141,Z3799,Z141,Z141⟩,⟨Z941,Z4982,Z941,Z941⟩,⟨Z1830,(R (R Z5895 u16 16) u80 80),Z1830,Z1830⟩,(R u113 Z2605 113)⟩,⟨⟨Z290,(R Z4210 u96 96),Z290,Z290⟩,⟨(R u88 Z1135 88),(R Z5127 u96 96),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R (R u103 Z2026 103) u104 104),(R (R Z6791 u16 16) u80 80),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,(R (R Z2813 u39 39) u63 63)⟩,⟨⟨Z477,(R Z4534 u96 96),Z477,Z477⟩,⟨(R Z1359 u92 92),(R Z5341 u96 96),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2253,(R (R Z7189 u16 16) u80 80),Z2253,Z2253⟩,(R u126 Z3199 126)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3618,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z693 u16 16),(R (R Z4837 u63 63) u127 127),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5646 u63 63) u127 127),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2505 49),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z179,Z3861,Z179,Z179⟩,⟨(R u28 Z991 28),Z5023,(R u28 Z991 28),(R u28 Z991 28)⟩,⟨Z1858,(R (R Z6294 u16 16) u80 80),Z1858,Z1858⟩,Z2667⟩,⟨⟨Z317,(R Z4270 u96 96),Z317,Z317⟩,⟨(R u88 Z1183 88),(R (R Z5186 u63 63) u127 127),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R u45 Z2084 45),(R Z6848 u104 104),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R (R Z2865 u24 24) u64 64)⟩,⟨⟨(R Z511 u106 106),(R Z4649 u106 106),(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1412,(R (R Z5381 u63 63) u127 127),Z1412,Z1412⟩,⟨(R (R Z2294 u106 106) u124 124),(R (R Z7298 u16 16) u80 80),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3668,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z750,(R Z4883 u106 106),Z750,Z750⟩,⟨(R Z1759 u106 106),(R (R (R Z5716 u63 63) u96 96) u127 127),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2522,(R Z7741 u104 104),Z2522,Z2522⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4048 u63 63) u127 127),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u88 Z1028 88),Z5073,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z6343 u16 16) u80 80),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R u113 Z2720 113)⟩,⟨⟨(R u103 Z346 103),Z4352,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u88 Z1246 88),(R Z5228 u106 106),(R u88 Z1246 88),(R u88 Z1246 88)⟩,⟨Z2191,Z6910,Z2191,Z2191⟩,(R u113 Z2928 113)⟩,⟨⟨Z545,Z4735,Z545,Z545⟩,⟨(R u60 (R u28 Z1431 28) 60),(R (R Z5453 u63 63) u127 127),(R u60 (R u28 Z1431 28) 60),(R u60 (R u28 Z1431 28) 60)⟩,⟨(R u109 Z2319 109),(R (R Z7413 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3719,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z900,Z4942,Z900,Z900⟩,⟨(R u103 Z1808 103),(R (R (R Z5773 u63 63) u106 106) u127 127),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2555 113),(R Z7797 u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z265,Z4138,Z265,Z265⟩,⟨Z1101,Z5098,Z1101,Z1101⟩,⟨Z1967,(R (R Z6749 u16 16) u80 80),Z1967,Z1967⟩,(R u126 Z2769 126)⟩,⟨⟨Z406,(R (R Z4418 u63 63) u127 127),Z406,Z406⟩,⟨Z1315,(R (R Z5276 u63 63) u127 127),Z1315,Z1315⟩,⟨Z2230,(R Z7013 u104 104),Z2230,Z2230⟩,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨Z565,(R Z4761 u106 106),Z565,Z565⟩,⟨(R u93 Z1490 93),Z5526,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u126 (R u109 Z2363 109) 126),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3531,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z616 u80 80) u92 92),Z4804,(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨(R u29 Z1555 29),(R Z5599 u96 96),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z7474 u16 16) u80 80),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨Z163,Z3811,Z163,Z163⟩,⟨Z962,(R (R Z5001 u63 63) u127 127),Z962,Z962⟩,⟨Z1834,Z5990,Z1834,Z1834⟩,(R u113 Z2615 113)⟩,⟨⟨Z294,(R Z4226 u106 106),Z294,Z294⟩,⟨Z1148,(R (R (R Z5147 u63 63) u96 96) u127 127),Z1148,Z1148⟩,⟨Z2041,Z6800,Z2041,Z2041⟩,Z2820⟩,⟨⟨Z486,(R (R (R Z4551 u63 63) u96 96) u127 127),Z486,Z486⟩,⟨(R u28 Z1368 28),Z5353,(R u28 Z1368 28),(R u28 Z1368 28)⟩,⟨(R u60 Z2258 60),(R (R Z7195 u16 16) u80 80),(R u60 Z2258 60),(R u60 Z2258 60)⟩,(R u126 (R Z3206 u125 125) 126)⟩⟩,⟨⟨⟨Z35,Z3633,Z35,Z35⟩,⟨Z714,(R (R Z4848 u63 63) u127 127),Z714,Z714⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5662 u63 63) u96 96) u127 127),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2509 113),Z7546,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z183,Z3881,Z183,Z183⟩,⟨(R u28 Z998 28),(R (R (R Z5041 u63 63) u106 106) u127 127),(R u28 Z998 28),(R u28 Z998 28)⟩,⟨(R Z1865 u104 104),(R (R Z6315 u16 16) u80 80),(R Z1865 u104 104),(R Z1865 u104 104)⟩,(R Z2676 u124 124)⟩,⟨⟨(R u103 Z330 103),Z4294,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1193,(R Z5197 u96 96),Z1193,Z1193⟩,⟨(R u109 Z2128 109),(R Z6855 u64 64),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u88 Z2870 88)⟩,⟨⟨Z522,(R (R (R Z4670 u63 63) u106 106) u127 127),Z522,Z522⟩,⟨(R u60 (R u28 Z1417 28) 60),(R (R Z5411 u63 63) u127 127),(R u60 (R u28 Z1417 28) 60),(R u60 (R u28 Z1417 28) 60)⟩,⟨(R u45 Z2300 45),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3335⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3677,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z773 u80 80),(R (R Z4893 u63 63) u127 127),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1763 u106 106),(R (R (R Z5724 u63 63) u96 96) u127 127),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2526 49),(R (R Z7747 u64 64) u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z226 65),Z4074,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1042,(R Z5077 u96 96),Z1042,Z1042⟩,⟨Z1931,Z6350,Z1931,Z1931⟩,Z2737⟩,⟨⟨Z357,(R (R Z4367 u63 63) u127 127),Z357,Z357⟩,⟨(R (R u88 Z1252 88) u96 96),(R Z5236 u96 96),(R (R u88 Z1252 88) u96 96),(R (R u88 Z1252 88) u96 96)⟩,⟨Z2203,(R (R Z6936 u16 16) u80 80),Z2203,Z2203⟩,Z2946⟩,⟨⟨Z550,Z4741,Z550,Z550⟩,⟨(R u29 Z1469 29),Z5464,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2326 109),(R (R Z7417 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3408⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3756,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z907,Z4952,Z907,Z907⟩,⟨Z1818,(R (R Z5785 u63 63) u127 127),Z1818,Z1818⟩,⟨Z2575,(R Z7806 u104 104),Z2575,Z2575⟩⟩,⟨⟨Z275,Z4156,Z275,Z275⟩,⟨Z1114,Z5106,Z1114,Z1114⟩,⟨(R Z1972 u104 104),Z6758,(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R u126 Z2774 126)⟩,⟨⟨(R u65 Z434 65),(R Z4442 u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1327,(R (R Z5284 u63 63) u127 127),Z1327,Z1327⟩,⟨Z2239,(R (R Z7069 u16 16) u80 80),Z2239,Z2239⟩,(R u60 Z3054 60)⟩,⟨⟨(R u28 Z573 28),(R Z4773 u96 96),(R u28 Z573 28),(R u28 Z573 28)⟩,⟨(R u93 Z1496 93),(R Z5537 u96 96),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2383 45),(R (R Z7457 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3464⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3589,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4816,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1567 29),(R Z5610 u106 106),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R Z2484 u80 80),(R (R Z7479 u16 16) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z167,Z3821,Z167,Z167⟩,⟨Z979,(R Z5007 u96 96),Z979,Z979⟩,⟨Z1838,(R (R Z6041 u16 16) u80 80),Z1838,Z1838⟩,Z2628⟩,⟨⟨Z298,(R (R Z4250 u63 63) u127 127),Z298,Z298⟩,⟨(R Z1172 u24 24),(R Z5158 u106 106),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2045,Z6811,Z2045,Z2045⟩,(R Z2835 u127 127)⟩,⟨⟨Z497,(R (R Z4588 u63 63) u127 127),Z497,Z497⟩,⟨Z1400,(R (R Z5366 u96 96) u106 106),Z1400,Z1400⟩,⟨(R u60 Z2262 60),(R (R Z7200 u16 16) u80 80),(R u60 Z2262 60),(R u60 Z2262 60)⟩,(R u126 Z3304 126)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3642,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z720 u80 80),(R (R (R Z4858 u63 63) u96 96) u127 127),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1730,(R (R (R Z5692 u63 63) u106 106) u127 127),Z1730,Z1730⟩,⟨(R u113 Z2513 113),Z7612,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z187,Z4001,Z187,Z187⟩,⟨Z1005,Z5058,Z1005,Z1005⟩,⟨(R Z1869 u104 104),(R (R Z6327 u16 16) u80 80),(R Z1869 u104 104),(R Z1869 u104 104)⟩,(R Z2680 u124 124)⟩,⟨⟨(R u103 Z335 103),Z4314,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u88 Z1230 88),Z5212,(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨Z2156,(R Z6861 u104 104),Z2156,Z2156⟩,Z2877⟩,⟨⟨Z535,(R (R Z4691 u63 63) u127 127),Z535,Z535⟩,⟨(R u60 (R u28 Z1422 28) 60),(R (R Z5430 u63 63) u127 127),(R u60 (R u28 Z1422 28) 60),(R u60 (R u28 Z1422 28) 60)⟩,⟨(R u45 Z2305 45),(R (R Z7402 u16 16) u80 80),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3707,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4911,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1788 u39 39),(R (R (R Z5742 u63 63) u96 96) u127 127),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2531 49),Z7757,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z244,(R (R Z4117 u63 63) u127 127),Z244,Z244⟩,⟨(R u93 Z1070 93),Z5084,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1943,(R Z6538 u104 104),Z1943,Z1943⟩,(R Z2755 u62 62)⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z4378 u96 96),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u93 Z1281 93),(R (R Z5257 u63 63) u127 127),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2212,(R (R Z6940 u16 16) u80 80),Z2212,Z2212⟩,(R u126 Z2979 126)⟩,⟨⟨Z556,(R (R Z4750 u63 63) u127 127),Z556,Z556⟩,⟨(R u29 Z1476 29),(R (R Z5480 u63 63) u127 127),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2331 45),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3424⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3761,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z927,(R Z4968 u96 96),Z927,Z927⟩,⟨Z1822,(R (R Z5810 u63 63) u127 127),Z1822,Z1822⟩,(R u49 Z2587 49)⟩,⟨⟨Z282,(R (R Z4186 u63 63) u127 127),Z282,Z282⟩,⟨(R Z1119 u24 24),(R (R Z5114 u63 63) u127 127),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R Z1976 u104 104),(R (R Z6779 u16 16) u80 80),(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u126 Z2778 126)⟩,⟨⟨Z455,(R (R Z4467 u63 63) u127 127),Z455,Z455⟩,⟨Z1351,(R (R Z5306 u63 63) u127 127),Z1351,Z1351⟩,⟨Z2243,(R (R Z7075 u16 16) u80 80),Z2243,Z2243⟩,(R u60 Z3066 60)⟩,⟨⟨Z580,Z4779,Z580,Z580⟩,⟨(R u29 Z1503 29),(R Z5552 u106 106),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R (R Z7462 u16 16) u80 80) u104 104),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3613,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u109 (R u93 Z663 93) 109),(R (R Z4825 u63 63) u127 127),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1604 u96 96) u127 127),(R (R Z5624 u63 63) u127 127),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u49 Z2490 49),(R (R Z7484 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z175,Z3847,Z175,Z175⟩,⟨Z985,Z5015,Z985,Z985⟩,⟨Z1848,Z6062,Z1848,Z1848⟩,(R u60 Z2646 60)⟩,⟨⟨Z305,Z4257,Z305,Z305⟩,⟨(R u88 Z1179 88),(R Z5172 u106 106),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z2049,(R Z6840 u104 104),Z2049,Z2049⟩,Z2846⟩,⟨⟨(R Z507 u106 106),Z4608,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R Z1408 u92 92),(R (R (R Z5372 u63 63) u96 96) u127 127),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2286,Z7251,Z2286,Z2286⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3649,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z745 u16 16),(R (R Z4867 u63 63) u127 127),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1736,(R Z5708 u96 96),Z1736,Z1736⟩,⟨(R u113 Z2517 113),Z7734,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z191,Z4036,Z191,Z191⟩,⟨(R u88 Z1021 88),Z5064,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R Z1894 u39 39),(R (R Z6335 u16 16) u80 80),(R Z1894 u39 39),(R Z1894 u39 39)⟩,(R u113 Z2708 113)⟩,⟨⟨(R u103 Z342 103),Z4331,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u88 Z1237 88),(R (R Z5221 u63 63) u127 127),(R u88 Z1237 88),(R u88 Z1237 88)⟩,⟨Z2160,(R Z6873 u64 64),Z2160,Z2160⟩,(R Z2887 u104 104)⟩,⟨⟨Z541,(R (R Z4717 u63 63) u127 127),Z541,Z541⟩,⟨(R u60 (R u28 Z1426 28) 60),Z5439,(R u60 (R u28 Z1426 28) 60),(R u60 (R u28 Z1426 28) 60)⟩,⟨(R u109 Z2314 109),(R (R Z7406 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3713,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4930 u106 106),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u103 Z1797 103),(R Z5754 u106 106),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2551 113),(R Z7774 u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z261,Z4122,Z261,Z261⟩,⟨(R u93 Z1083 93),Z5093,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1948,(R Z6670 u64 64),Z1948,Z1948⟩,(R u126 Z2762 126)⟩,⟨⟨(R u88 Z382 88),(R Z4394 u106 106),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u93 Z1293 93),(R Z5262 u96 96),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2222,(R (R Z6944 u16 16) u80 80),Z2222,Z2222⟩,(R u60 Z3002 60)⟩,⟨⟨Z561,Z4755,Z561,Z561⟩,⟨(R u93 Z1485 93),(R (R Z5502 u63 63) u127 127),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2338 45),(R (R Z7447 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3773,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z932,Z4973,Z932,Z932⟩,⟨Z1826,(R (R (R Z5849 u63 63) u106 106) u127 127),Z1826,Z1826⟩,(R u49 Z2591 49)⟩,⟨⟨Z286,Z4194,Z286,Z286⟩,⟨(R u88 Z1125 88),(R Z5120 u106 106),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R u103 Z2022 103),(R (R (R Z6785 u16 16) u80 80) u104 104),(R u103 Z2022 103),(R u103 Z2022 103)⟩,Z2791⟩,⟨⟨Z471,(R (R Z4511 u63 63) u127 127),Z471,Z471⟩,⟨(R Z1355 u92 92),Z5318,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u60 Z2248 60),(R (R Z7080 u16 16) u80 80),(R u60 Z2248 60),(R u60 Z2248 60)⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨Z593,Z4787,Z593,Z593⟩,⟨(R u93 Z1531 93),(R (R (R Z5571 u63 63) u106 106) u127 127),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R (R Z7466 u16 16) u80 80) u104 104),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3506,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z613 u80 80),Z4800,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5593,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7471 u16 16) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z158,Z3800,Z158,Z158⟩,⟨Z957,(R (R Z4990 u63 63) u127 127),Z957,Z957⟩,⟨Z1831,(R (R Z5970 u16 16) u80 80),Z1831,Z1831⟩,(R u113 Z2612 113)⟩,⟨⟨Z291,Z4214,Z291,Z291⟩,⟨(R u88 Z1137 88),(R Z5131 u106 106),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R (R u103 Z2027 103) u104 104),(R (R (R Z6792 u16 16) u64 64) u80 80),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,(R u103 Z2816 103)⟩,⟨⟨Z478,(R Z4538 u96 96),Z478,Z478⟩,⟨Z1360,(R Z5345 u106 106),Z1360,Z1360⟩,⟨(R u60 Z2254 60),(R (R Z7192 u16 16) u80 80),(R u60 Z2254 60),(R u60 Z2254 60)⟩,(R u126 Z3200 126)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3619,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z694 u16 16),(R Z4838 u96 96),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5649 u63 63) u127 127),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2506 113),Z7494,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z180,Z3866,Z180,Z180⟩,⟨Z992,(R (R Z5028 u63 63) u127 127),Z992,Z992⟩,⟨Z1859,(R (R Z6298 u16 16) u80 80),Z1859,Z1859⟩,Z2670⟩,⟨⟨(R Z323 u39 39),Z4274,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u88 Z1184 88),(R (R Z5189 u63 63) u127 127),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u45 Z2090 45),Z6849,(R u45 Z2090 45),(R u45 Z2090 45)⟩,(R (R Z2866 u24 24) u64 64)⟩,⟨⟨Z512,(R Z4650 u106 106),Z512,Z512⟩,⟨(R u28 Z1414 28),(R (R Z5389 u63 63) u127 127),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u45 Z2297 45),(R (R (R Z7299 u16 16) u80 80) u104 104),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3672,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z767,(R Z4884 u106 106),Z767,Z767⟩,⟨(R Z1760 u106 106),(R (R Z5718 u96 96) u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2523 49),(R Z7742 u104 104),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u1 Z200 1),Z4050,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1031,Z5074,Z1031,Z1031⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R u113 Z2726 113)⟩,⟨⟨Z347,Z4354,Z347,Z347⟩,⟨(R (R u88 Z1248 88) u96 96),Z5229,(R (R u88 Z1248 88) u96 96),(R (R u88 Z1248 88) u96 96)⟩,⟨Z2197,(R (R Z6917 u16 16) u80 80),Z2197,Z2197⟩,(R u113 Z2933 113)⟩,⟨⟨Z546,Z4737,Z546,Z546⟩,⟨(R u60 (R u28 Z1432 28) 60),(R Z5455 u96 96),(R u60 (R u28 Z1432 28) 60),(R u60 (R u28 Z1432 28) 60)⟩,⟨(R u109 Z2321 109),(R (R Z7414 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3393⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3724,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z904,Z4946,Z904,Z904⟩,⟨(R u103 Z1809 103),Z5775,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2556 113),(R Z7798 u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z267,Z4142,Z267,Z267⟩,⟨Z1102,(R (R Z5101 u63 63) u127 127),Z1102,Z1102⟩,⟨Z1968,Z6754,Z1968,Z1968⟩,(R u126 Z2771 126)⟩,⟨⟨(R u1 Z408 1),(R (R Z4419 u63 63) u127 127),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1316,(R Z5278 u106 106),Z1316,Z1316⟩,⟨Z2235,(R Z7021 u64 64),Z2235,Z2235⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨Z567,(R (R Z4767 u63 63) u127 127),Z567,Z567⟩,⟨(R u93 Z1491 93),(R (R Z5531 u63 63) u127 127),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2364 109),(R (R (R Z7453 u16 16) u80 80) u104 104),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3533,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z617 u80 80) u92 92),(R Z4806 u106 106),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨(R u29 Z1556 29),(R (R Z5601 u96 96) u106 106),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2467,(R (R Z7475 u16 16) u80 80),Z2467,Z2467⟩⟩,⟨⟨Z164,Z3813,Z164,Z164⟩,⟨Z967,(R Z5002 u96 96),Z967,Z967⟩,⟨Z1835,Z5994,Z1835,Z1835⟩,(R u113 Z2616 113)⟩,⟨⟨Z295,Z4230,Z295,Z295⟩,⟨Z1160,Z5148,Z1160,Z1160⟩,⟨Z2042,(R Z6805 u64 64),Z2042,Z2042⟩,(R u103 Z2823 103)⟩,⟨⟨Z488,(R (R (R Z4552 u63 63) u96 96) u127 127),Z488,Z488⟩,⟨(R u28 Z1369 28),(R (R Z5362 u63 63) u127 127),(R u28 Z1369 28),(R u28 Z1369 28)⟩,⟨(R u60 Z2259 60),(R (R Z7196 u16 16) u80 80),(R u60 Z2259 60),(R u60 Z2259 60)⟩,(R u126 (R Z3207 u125 125) 126)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3635,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z715,(R Z4849 u96 96),Z715,Z715⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5671 u63 63) u127 127),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2510 113),(R Z7551 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z184,Z3923,Z184,Z184⟩,⟨Z999,(R (R Z5046 u63 63) u127 127),Z999,Z999⟩,⟨(R Z1866 u104 104),(R (R (R Z6318 u16 16) u80 80) u104 104),(R Z1866 u104 104),(R Z1866 u104 104)⟩,Z2677⟩,⟨⟨Z331,Z4298,Z331,Z331⟩,⟨Z1194,(R (R Z5207 u63 63) u127 127),Z1194,Z1194⟩,⟨(R Z2133 u106 106),(R Z6856 u104 104),(R Z2133 u106 106),(R Z2133 u106 106)⟩,Z2871⟩,⟨⟨Z525,(R (R (R Z4671 u63 63) u106 106) u127 127),Z525,Z525⟩,⟨(R u28 Z1418 28),(R (R Z5414 u63 63) u127 127),(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R u45 Z2302 45),Z7323,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3689,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z774 u80 80),(R (R Z4897 u63 63) u127 127),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1765,(R (R Z5732 u96 96) u106 106),Z1765,Z1765⟩,⟨(R u49 Z2528 49),Z7748,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4078 u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u29 Z1044 29),Z5078,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1936,Z6378,Z1936,Z1936⟩,Z2746⟩,⟨⟨Z360,(R (R Z4368 u63 63) u127 127),Z360,Z360⟩,⟨(R (R u88 Z1253 88) u96 96),Z5242,(R (R u88 Z1253 88) u96 96),(R (R u88 Z1253 88) u96 96)⟩,⟨Z2209,(R (R Z6937 u16 16) u80 80),Z2209,Z2209⟩,(R u60 Z2949 60)⟩,⟨⟨Z551,(R Z4744 u106 106),Z551,Z551⟩,⟨(R u29 Z1470 29),(R Z5466 u106 106),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R (R u109 Z2328 109) u125 125),(R (R Z7418 u16 16) u80 80),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3758,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z920,Z4953,Z920,Z920⟩,⟨Z1819,(R Z5796 u106 106),Z1819,Z1819⟩,⟨(R u49 Z2576 49),(R Z7832 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z276,(R Z4162 u106 106),Z276,Z276⟩,⟨(R Z1116 u24 24),(R Z5108 u106 106),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R Z1973 u104 104),(R (R Z6764 u16 16) u80 80),(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u126 Z2775 126)⟩,⟨⟨(R u65 Z440 65),Z4450,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1341,(R Z5292 u106 106),Z1341,Z1341⟩,⟨Z2240,(R (R Z7072 u16 16) u80 80),Z2240,Z2240⟩,(R u60 (R u28 Z3056 28) 60)⟩,⟨⟨Z574,Z4774,Z574,Z574⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5538 u96 96),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u45 Z2386 45),(R (R Z7459 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3591,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u45 (R u29 Z637 29) 45),Z4817,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1590 93),(R (R Z5616 u63 63) u127 127),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R Z7481 u16 16) u80 80),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩⟩,⟨⟨Z172,Z3823,Z172,Z172⟩,⟨Z980,(R (R (R Z5011 u63 63) u96 96) u127 127),Z980,Z980⟩,⟨Z1839,(R (R Z6042 u16 16) u80 80),Z1839,Z1839⟩,(R u60 Z2633 60)⟩,⟨⟨Z299,(R (R Z4251 u63 63) u127 127),Z299,Z299⟩,⟨(R u88 Z1175 88),Z5159,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z2046,Z6812,Z2046,Z2046⟩,Z2840⟩,⟨⟨Z499,Z4602,Z499,Z499⟩,⟨Z1403,(R Z5367 u96 96),Z1403,Z1403⟩,⟨Z2273,(R (R (R Z7201 u16 16) u64 64) u80 80),Z2273,Z2273⟩,(R (R (R Z3315 u96 96) u124 124) u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3644,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z721 u80 80),Z4859,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1733,(R (R Z5697 u63 63) u127 127),Z1733,Z1733⟩,⟨(R u113 Z2514 113),(R Z7617 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z188,(R Z4006 u96 96),Z188,Z188⟩,⟨(R u28 Z1009 28),Z5059,(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨(R Z1870 u104 104),(R (R Z6330 u16 16) u80 80),(R Z1870 u104 104),(R Z1870 u104 104)⟩,Z2681⟩,⟨⟨(R u103 Z336 103),Z4318,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u88 Z1231 88),Z5213,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨Z2157,(R (R Z6862 u64 64) u104 104),Z2157,Z2157⟩,(R u88 Z2879 88)⟩,⟨⟨Z536,(R (R Z4692 u63 63) u127 127),Z536,Z536⟩,⟨(R u60 (R u28 Z1423 28) 60),(R Z5432 u96 96),(R u60 (R u28 Z1423 28) 60),(R u60 (R u28 Z1423 28) 60)⟩,⟨(R u45 Z2306 45),(R (R (R Z7403 u16 16) u80 80) u104 104),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3353⟩⟩,⟨⟨⟨Z87,Z3708,Z87,Z87⟩,⟨(R u49 (R u1 Z846 1) 49),Z4912,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1789,(R Z5743 u96 96),Z1789,Z1789⟩,⟨(R u49 Z2532 49),(R Z7769 u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z247,(R (R Z4118 u63 63) u127 127),Z247,Z247⟩,⟨(R u93 Z1076 93),(R (R Z5087 u63 63) u127 127),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1945,(R Z6566 u64 64),Z1945,Z1945⟩,Z2757⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4382,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u93 Z1286 93),(R Z5258 u96 96),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2217,(R (R Z6941 u16 16) u80 80),Z2217,Z2217⟩,(R u126 Z2990 126)⟩,⟨⟨Z557,Z4752,Z557,Z557⟩,⟨(R u29 Z1477 29),(R Z5488 u106 106),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2333 45),(R (R Z7444 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3762,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z929,Z4969,Z929,Z929⟩,⟨Z1823,(R (R Z5813 u63 63) u127 127),Z1823,Z1823⟩,(R u49 Z2588 49)⟩,⟨⟨Z283,(R (R Z4187 u63 63) u127 127),Z283,Z283⟩,⟨(R Z1121 u24 24),(R Z5116 u96 96),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u103 Z2015 103),(R (R Z6780 u16 16) u80 80),(R u103 Z2015 103),(R u103 Z2015 103)⟩,(R u126 Z2780 126)⟩,⟨⟨Z459,(R Z4470 u96 96),Z459,Z459⟩,⟨Z1352,(R (R Z5309 u63 63) u127 127),Z1352,Z1352⟩,⟨Z2244,(R (R Z7076 u16 16) u80 80),Z2244,Z2244⟩,(R u60 (R u28 Z3067 28) 60)⟩,⟨⟨(R u28 Z581 28),(R (R Z4783 u63 63) u127 127),(R u28 Z581 28),(R u28 Z581 28)⟩,⟨(R u29 Z1505 29),(R (R Z5558 u63 63) u127 127),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2412 109),(R (R (R Z7463 u16 16) u80 80) u104 104),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3614,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u109 (R u93 Z664 93) 109),(R Z4827 u96 96),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z5634 u106 106),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2491 49),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z176,Z3854,Z176,Z176⟩,⟨Z986,Z5016,Z986,Z986⟩,⟨Z1852,(R Z6070 u104 104),Z1852,Z1852⟩,Z2651⟩,⟨⟨Z306,Z4258,Z306,Z306⟩,⟨(R u88 Z1180 88),(R Z5174 u106 106),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z2050,Z6841,Z2050,Z2050⟩,Z2852⟩,⟨⟨(R Z508 u106 106),(R (R Z4618 u63 63) u127 127),(R Z508 u106 106),(R Z508 u106 106)⟩,⟨(R Z1409 u92 92),Z5373,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z7257 u104 104),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,Z3320⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3651,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z746 u16 16),(R Z4869 u106 106),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1750,(R (R Z5710 u96 96) u106 106),Z1750,Z1750⟩,⟨(R u113 Z2518 113),Z7735,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z192,(R (R Z4045 u63 63) u127 127),Z192,Z192⟩,⟨(R u88 Z1022 88),(R Z5066 u106 106),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z6338 u16 16) u80 80),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,(R u113 Z2713 113)⟩,⟨⟨Z343,Z4334,Z343,Z343⟩,⟨(R u88 Z1239 88),Z5223,(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨Z2161,(R (R Z6886 u16 16) u80 80),Z2161,Z2161⟩,(R u49 Z2902 49)⟩,⟨⟨Z542,(R (R Z4719 u63 63) u127 127),Z542,Z542⟩,⟨(R u60 (R u28 Z1428 28) 60),(R (R Z5442 u63 63) u127 127),(R u60 (R u28 Z1428 28) 60),(R u60 (R u28 Z1428 28) 60)⟩,⟨(R u109 Z2315 109),(R (R Z7407 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3715,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4931,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u103 Z1798 103),Z5757,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2552 113),(R (R Z7775 u64 64) u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z262,Z4126,Z262,Z262⟩,⟨(R u93 Z1088 93),(R Z5095 u106 106),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1950,(R (R Z6716 u16 16) u80 80),Z1950,Z1950⟩,Z2763⟩,⟨⟨(R u88 Z385 88),Z4398,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u93 Z1299 93),(R Z5263 u96 96),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2223,(R (R (R Z6945 u16 16) u64 64) u80 80),Z2223,Z2223⟩,(R u60 Z3009 60)⟩,⟨⟨Z562,(R Z4757 u96 96),Z562,Z562⟩,⟨(R u93 Z1486 93),(R (R Z5505 u63 63) u127 127),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2357 109),(R (R Z7448 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3774,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z933,(R (R Z4978 u63 63) u127 127),Z933,Z933⟩,⟨Z1827,(R (R Z5856 u63 63) u127 127),Z1827,Z1827⟩,(R u113 Z2602 113)⟩,⟨⟨Z287,Z4198,Z287,Z287⟩,⟨(R u88 Z1132 88),Z5121,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u103 Z2023 103),(R (R Z6786 u16 16) u80 80),(R u103 Z2023 103),(R u103 Z2023 103)⟩,Z2794⟩,⟨⟨Z472,(R Z4518 u96 96),Z472,Z472⟩,⟨(R Z1356 u92 92),(R (R Z5326 u63 63) u127 127),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2249,(R (R (R Z7081 u16 16) u64 64) u80 80),Z2249,Z2249⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨Z595,(R Z4788 u96 96),Z595,Z595⟩,⟨(R u93 Z1532 93),(R (R Z5576 u63 63) u127 127),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2435,(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),Z2435,Z2435⟩,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3528,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z614 u80 80) u92 92),(R Z4802 u96 96),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1553,(R (R Z5597 u63 63) u127 127),Z1553,Z1553⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7472 u16 16) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z159,Z3801,Z159,Z159⟩,⟨Z959,(R Z4991 u96 96),Z959,Z959⟩,⟨Z1832,Z5974,Z1832,Z1832⟩,(R u113 Z2613 113)⟩,⟨⟨Z292,Z4215,Z292,Z292⟩,⟨Z1140,(R (R Z5137 u63 63) u127 127),Z1140,Z1140⟩,⟨(R (R u103 Z2028 103) u104 104),Z6793,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,Z2817⟩,⟨⟨Z480,(R (R (R Z4549 u63 63) u96 96) u127 127),Z480,Z480⟩,⟨(R u28 Z1362 28),(R (R Z5351 u63 63) u127 127),(R u28 Z1362 28),(R u28 Z1362 28)⟩,⟨Z2255,(R (R Z7193 u16 16) u80 80),Z2255,Z2255⟩,(R u126 Z3202 126)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3620,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z695 u16 16),(R Z4842 u106 106),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5653 u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2507 113),Z7495,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z181,Z3868,Z181,Z181⟩,⟨Z993,(R Z5036 u106 106),Z993,Z993⟩,⟨Z1860,(R (R Z6310 u16 16) u80 80),Z1860,Z1860⟩,Z2673⟩,⟨⟨Z328,Z4275,Z328,Z328⟩,⟨Z1187,Z5194,Z1187,Z1187⟩,⟨(R u109 Z2121 109),Z6850,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2867⟩,⟨⟨Z518,(R Z4651 u106 106),Z518,Z518⟩,⟨(R u28 Z1415 28),Z5404,(R u28 Z1415 28),(R u28 Z1415 28)⟩,⟨(R u45 Z2298 45),(R (R Z7304 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3674,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z771 u80 80),(R Z4885 u106 106),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1761,(R Z5719 u96 96),Z1761,Z1761⟩,⟨(R u49 Z2524 49),(R Z7745 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u1 Z207 1),Z4062,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u88 Z1034 88),Z5075,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1924,(R (R (R Z6346 u16 16) u64 64) u80 80),Z1924,Z1924⟩,(R Z2731 u125 125)⟩,⟨⟨Z353,(R (R Z4365 u63 63) u127 127),Z353,Z353⟩,⟨(R (R u88 Z1249 88) u96 96),Z5231,(R (R u88 Z1249 88) u96 96),(R (R u88 Z1249 88) u96 96)⟩,⟨Z2198,(R (R Z6932 u16 16) u80 80),Z2198,Z2198⟩,(R u113 Z2939 113)⟩,⟨⟨Z547,Z4738,Z547,Z547⟩,⟨(R u60 (R u28 Z1433 28) 60),(R (R Z5457 u96 96) u106 106),(R u60 (R u28 Z1433 28) 60),(R u60 (R u28 Z1433 28) 60)⟩,⟨(R u109 Z2322 109),(R (R (R Z7415 u16 16) u80 80) u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3395⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3733,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z905,Z4947,Z905,Z905⟩,⟨(R u103 Z1810 103),(R (R Z5778 u63 63) u127 127),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2557 113),(R Z7801 u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z269,(R Z4146 u96 96),Z269,Z269⟩,⟨Z1112,Z5103,Z1112,Z1112⟩,⟨Z1969,Z6755,Z1969,Z1969⟩,Z2772⟩,⟨⟨(R u1 Z414 1),Z4422,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u28 Z1321 28),Z5279,(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨Z2237,(R (R Z7038 u16 16) u80 80),Z2237,Z2237⟩,(R (R Z3048 u124 124) u127 127)⟩,⟨⟨(R u28 Z568 28),Z4770,(R u28 Z568 28),(R u28 Z568 28)⟩,⟨(R u93 Z1493 93),(R Z5533 u96 96),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u126 (R u109 Z2365 109) 126),(R (R Z7454 u16 16) u80 80),(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩,Z3462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3536,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z618,(R (R Z4812 u63 63) u127 127),Z618,Z618⟩,⟨(R u29 Z1564 29),(R (R (R Z5607 u63 63) u96 96) u127 127),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2473,(R (R Z7477 u16 16) u80 80),Z2473,Z2473⟩⟩,⟨⟨Z165,Z3816,Z165,Z165⟩,⟨Z970,(R (R Z5005 u96 96) u106 106),Z970,Z970⟩,⟨Z1836,Z6006,Z1836,Z1836⟩,(R u113 Z2617 113)⟩,⟨⟨Z296,Z4238,Z296,Z296⟩,⟨Z1167,(R Z5150 u106 106),Z1167,Z1167⟩,⟨Z2043,Z6809,Z2043,Z2043⟩,(R u103 Z2829 103)⟩,⟨⟨Z491,(R Z4562 u106 106),Z491,Z491⟩,⟨Z1374,(R Z5363 u96 96),Z1374,Z1374⟩,⟨Z2260,(R (R Z7197 u16 16) u80 80),Z2260,Z2260⟩,(R u126 (R Z3208 u125 125) 126)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3639,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z718 u80 80),(R Z4850 u96 96),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1712,(R (R Z5679 u63 63) u127 127),Z1712,Z1712⟩,⟨(R u113 Z2511 113),(R Z7589 u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z185,Z3974,Z185,Z185⟩,⟨(R u28 Z1003 28),(R (R Z5050 u63 63) u127 127),(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨(R Z1867 u104 104),(R (R Z6322 u16 16) u80 80),(R Z1867 u104 104),(R Z1867 u104 104)⟩,(R Z2678 u124 124)⟩,⟨⟨(R u103 Z333 103),(R (R Z4310 u63 63) u127 127),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1200,Z5208,Z1200,Z1200⟩,⟨Z2150,(R Z6857 u104 104),Z2150,Z2150⟩,(R u88 Z2873 88)⟩,⟨⟨Z531,(R (R (R Z4672 u63 63) u106 106) u127 127),Z531,Z531⟩,⟨(R u28 Z1419 28),(R Z5420 u96 96),(R u28 Z1419 28),(R u28 Z1419 28)⟩,⟨(R u45 Z2303 45),(R Z7382 u64 64),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3690,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z776,(R (R Z4900 u63 63) u127 127),Z776,Z776⟩,⟨(R Z1786 u39 39),(R (R Z5734 u96 96) u106 106),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2529 49),(R Z7753 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4094 u106 106),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u29 Z1051 29),Z5079,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1937,Z6426,Z1937,Z1937⟩,Z2747⟩,⟨⟨Z366,Z4370,Z366,Z366⟩,⟨Z1254,(R (R Z5246 u63 63) u127 127),Z1254,Z1254⟩,⟨Z2210,(R (R (R Z6938 u16 16) u80 80) u104 104),Z2210,Z2210⟩,(R u60 Z2962 60)⟩,⟨⟨Z554,Z4745,Z554,Z554⟩,⟨(R u29 Z1472 29),(R (R Z5472 u63 63) u127 127),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2329,(R (R Z7419 u16 16) u80 80),Z2329,Z2329⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3759,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z923,Z4960,Z923,Z923⟩,⟨Z1820,(R (R (R Z5801 u63 63) u106 106) u127 127),Z1820,Z1820⟩,(R u49 Z2578 49)⟩,⟨⟨Z277,Z4170,Z277,Z277⟩,⟨(R Z1117 u24 24),Z5109,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R Z1974 u104 104),Z6766,(R Z1974 u104 104),(R Z1974 u104 104)⟩,Z2776⟩,⟨⟨(R u65 Z441 65),Z4454,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1342,(R (R (R Z5297 u63 63) u106 106) u127 127),Z1342,Z1342⟩,⟨Z2241,(R (R Z7073 u16 16) u80 80),Z2241,Z2241⟩,(R u60 (R u28 Z3061 28) 60)⟩,⟨⟨(R u28 Z575 28),Z4775,(R u28 Z575 28),(R u28 Z575 28)⟩,⟨(R u29 Z1501 29),(R (R (R Z5541 u63 63) u96 96) u127 127),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2395 45),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3594,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u109 (R u93 Z654 93) 109),(R Z4819 u106 106),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1591 93),(R Z5618 u106 106),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2486 u80 80) u104 104),(R (R (R Z7482 u16 16) u64 64) u80 80),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩⟩,⟨⟨Z173,Z3829,Z173,Z173⟩,⟨Z983,Z5012,Z983,Z983⟩,⟨Z1846,(R (R Z6043 u16 16) u80 80),Z1846,Z1846⟩,(R u60 Z2639 60)⟩,⟨⟨Z300,(R (R Z4252 u63 63) u127 127),Z300,Z300⟩,⟨(R u88 Z1177 88),Z5161,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z2047,(R Z6817 u64 64),Z2047,Z2047⟩,Z2841⟩,⟨⟨Z502,Z4606,Z502,Z502⟩,⟨Z1406,(R Z5368 u96 96),Z1406,Z1406⟩,⟨Z2275,Z7248,Z2275,Z2275⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3645,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z722,(R Z4861 u106 106),Z722,Z722⟩,⟨Z1734,(R (R Z5701 u63 63) u127 127),Z1734,Z1734⟩,⟨(R u113 Z2515 113),(R Z7622 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z189,Z4014,Z189,Z189⟩,⟨(R u88 Z1016 88),Z5060,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1871,(R (R Z6333 u16 16) u80 80),Z1871,Z1871⟩,(R u49 Z2682 49)⟩,⟨⟨Z340,Z4322,Z340,Z340⟩,⟨(R u88 Z1233 88),(R Z5215 u106 106),(R u88 Z1233 88),(R u88 Z1233 88)⟩,⟨Z2158,Z6863,Z2158,Z2158⟩,(R u88 Z2881 88)⟩,⟨⟨Z537,(R (R Z4707 u63 63) u127 127),Z537,Z537⟩,⟨(R u28 Z1424 28),Z5434,(R u28 Z1424 28),(R u28 Z1424 28)⟩,⟨(R u45 Z2312 45),(R (R Z7404 u16 16) u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3357⟩⟩,⟨⟨⟨Z88,Z3710,Z88,Z88⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4920 u63 63) u127 127),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1791 u39 39),(R (R (R Z5746 u63 63) u96 96) u127 127),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2549 113),(R Z7770 u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z249,(R (R Z4119 u63 63) u127 127),Z249,Z249⟩,⟨(R u93 Z1077 93),Z5088,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1946,(R Z6601 u104 104),Z1946,Z1946⟩,(R Z2758 u62 62)⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4383,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u93 Z1287 93),(R Z5259 u96 96),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2219,(R (R Z6942 u16 16) u80 80),Z2219,Z2219⟩,(R (R Z2996 u106 106) u124 124)⟩,⟨⟨Z559,Z4753,Z559,Z559⟩,⟨(R u29 Z1483 29),(R (R (R Z5493 u63 63) u106 106) u127 127),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2334 45),(R (R (R Z7445 u16 16) u80 80) u104 104),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3763,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z930,Z4970,Z930,Z930⟩,⟨Z1824,(R (R (R Z5842 u63 63) u106 106) u127 127),Z1824,Z1824⟩,(R u49 Z2589 49)⟩,⟨⟨Z284,(R (R Z4188 u63 63) u127 127),Z284,Z284⟩,⟨(R u88 Z1122 88),Z5117,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R u103 Z2016 103),(R (R Z6783 u16 16) u80 80),(R u103 Z2016 103),(R u103 Z2016 103)⟩,Z2783⟩,⟨⟨Z465,Z4494,Z465,Z465⟩,⟨Z1353,Z5315,Z1353,Z1353⟩,⟨(R u60 Z2245 60),(R (R Z7077 u16 16) u80 80),(R u60 Z2245 60),(R u60 Z2245 60)⟩,(R u60 (R u28 Z3068 28) 60)⟩,⟨⟨(R u28 Z585 28),Z4784,(R u28 Z585 28),(R u28 Z585 28)⟩,⟨(R u29 Z1506 29),(R Z5566 u106 106),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R (R Z7464 u16 16) u80 80) u104 104),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3615,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z671,Z4829,Z671,Z671⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5637 u63 63) u106 106) u127 127),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2494 49),(R (R Z7486 u16 16) u80 80),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z177,Z3859,Z177,Z177⟩,⟨Z988,(R (R Z5020 u63 63) u127 127),Z988,Z988⟩,⟨Z1853,(R (R Z6110 u16 16) u80 80),Z1853,Z1853⟩,Z2660⟩,⟨⟨Z308,Z4262,Z308,Z308⟩,⟨(R u88 Z1181 88),(R (R (R Z5177 u63 63) u106 106) u127 127),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R Z2053 u39 39),Z6842,(R Z2053 u39 39),(R Z2053 u39 39)⟩,(R (R Z2862 u24 24) u64 64)⟩,⟨⟨(R Z509 u106 106),(R (R Z4619 u63 63) u127 127),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨(R Z1410 u92 92),Z5376,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R (R Z2291 u106 106) u124 124),(R Z7266 u104 104),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,Z3321⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3653,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z747 u16 16),Z4872,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1751,(R Z5711 u96 96),Z1751,Z1751⟩,⟨(R u113 Z2519 113),Z7738,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z193,(R (R Z4046 u63 63) u127 127),Z193,Z193⟩,⟨Z1025,Z5069,Z1025,Z1025⟩,⟨(R u109 Z1905 109),(R (R Z6341 u16 16) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u113 Z2714 113)⟩,⟨⟨(R u103 Z344 103),(R Z4342 u106 106),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u88 Z1240 88),(R Z5224 u96 96),(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨Z2162,(R (R Z6902 u16 16) u80 80),Z2162,Z2162⟩,(R u113 Z2921 113)⟩,⟨⟨Z543,(R (R Z4720 u63 63) u127 127),Z543,Z543⟩,⟨(R u60 (R u28 Z1429 28) 60),(R Z5443 u96 96),(R u60 (R u28 Z1429 28) 60),(R u60 (R u28 Z1429 28) 60)⟩,⟨(R u109 Z2317 109),(R (R Z7409 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3716,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z883,(R (R Z4936 u63 63) u127 127),Z883,Z883⟩,⟨Z1800,(R (R Z5760 u63 63) u127 127),Z1800,Z1800⟩,⟨(R u113 Z2553 113),Z7776,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z263,Z4130,Z263,Z263⟩,⟨Z1091,Z5096,Z1091,Z1091⟩,⟨Z1956,(R Z6723 u104 104),Z1956,Z1956⟩,Z2764⟩,⟨⟨(R u88 Z391 88),Z4402,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1304,(R (R (R Z5267 u63 63) u96 96) u127 127),Z1304,Z1304⟩,⟨Z2224,(R Z6963 u104 104),Z2224,Z2224⟩,Z3041⟩,⟨⟨Z563,Z4758,Z563,Z563⟩,⟨(R u93 Z1487 93),(R (R Z5520 u63 63) u127 127),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R (R Z7449 u16 16) u80 80),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3793,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z934,(R Z4980 u96 96),Z934,Z934⟩,⟨Z1828,(R (R Z5859 u63 63) u127 127),Z1828,Z1828⟩,(R u113 Z2603 113)⟩,⟨⟨Z288,Z4202,Z288,Z288⟩,⟨(R u88 Z1133 88),Z5123,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R (R u103 Z2024 103) u104 104),(R (R Z6787 u16 16) u80 80),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,(R (R Z2808 u39 39) u63 63)⟩,⟨⟨Z475,(R (R Z4526 u96 96) u106 106),Z475,Z475⟩,⟨(R Z1357 u92 92),Z5336,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u60 Z2250 60),(R Z7157 u64 64),(R u60 Z2250 60),(R u60 Z2250 60)⟩,(R u126 Z3195 126)⟩,⟨⟨Z600,Z4789,Z600,Z600⟩,⟨(R u126 (R u93 Z1533 93) 126),(R (R Z5580 u63 63) u127 127),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨Z2446,(R (R Z7468 u16 16) u80 80),Z2446,Z2446⟩,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3530,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z615 u92 92),Z4803,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u29 Z1554 29),(R Z5598 u96 96),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R (R Z7473 u16 16) u64 64) u80 80),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z162,Z3810,Z162,Z162⟩,⟨Z960,Z4997,Z960,Z960⟩,⟨Z1833,Z5978,Z1833,Z1833⟩,(R u113 Z2614 113)⟩,⟨⟨Z293,Z4218,Z293,Z293⟩,⟨Z1146,(R (R Z5141 u96 96) u106 106),Z1146,Z1146⟩,⟨(R u103 Z2029 103),Z6799,(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R u103 Z2819 103)⟩,⟨⟨Z483,(R (R (R Z4550 u63 63) u96 96) u127 127),Z483,Z483⟩,⟨(R u28 Z1365 28),(R Z5352 u96 96),(R u28 Z1365 28),(R u28 Z1365 28)⟩,⟨(R u60 Z2256 60),(R (R (R Z7194 u16 16) u80 80) u104 104),(R u60 Z2256 60),(R u60 Z2256 60)⟩,(R u126 (R Z3205 u125 125) 126)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3632,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z696,Z4844,Z696,Z696⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5654 u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2508 113),(R Z7500 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z182,Z3875,Z182,Z182⟩,⟨(R u28 Z997 28),(R Z5037 u106 106),(R u28 Z997 28),(R u28 Z997 28)⟩,⟨Z1864,(R (R Z6311 u16 16) u80 80),Z1864,Z1864⟩,(R Z2675 u124 124)⟩,⟨⟨Z329,Z4278,Z329,Z329⟩,⟨Z1190,Z5196,Z1190,Z1190⟩,⟨(R u109 Z2122 109),Z6853,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2868⟩,⟨⟨Z519,(R (R (R Z4669 u63 63) u106 106) u127 127),Z519,Z519⟩,⟨(R u28 Z1416 28),(R (R Z5407 u63 63) u127 127),(R u28 Z1416 28),(R u28 Z1416 28)⟩,⟨(R u45 Z2299 45),(R (R Z7305 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3333⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3675,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z772 u80 80),(R (R (R Z4888 u63 63) u106 106) u127 127),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1762 u106 106),(R Z5720 u96 96),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2525 49),(R Z7746 u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z221 65),Z4070,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1039 u92 92),Z5076,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1930,(R (R (R Z6347 u16 16) u64 64) u80 80),Z1930,Z1930⟩,Z2734⟩,⟨⟨Z354,(R (R Z4366 u63 63) u127 127),Z354,Z354⟩,⟨(R (R u88 Z1251 88) u96 96),(R (R Z5234 u63 63) u127 127),(R (R u88 Z1251 88) u96 96),(R (R u88 Z1251 88) u96 96)⟩,⟨Z2199,(R (R Z6933 u16 16) u80 80),Z2199,Z2199⟩,(R Z2942 u125 125)⟩,⟨⟨Z548,Z4739,Z548,Z548⟩,⟨(R u29 Z1468 29),(R (R (R Z5463 u63 63) u96 96) u127 127),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2324 109),(R (R Z7416 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3399⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3735,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z906,(R (R Z4951 u63 63) u127 127),Z906,Z906⟩,⟨Z1815,(R (R Z5782 u63 63) u127 127),Z1815,Z1815⟩,⟨(R u113 Z2558 113),(R (R Z7802 u64 64) u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z270,Z4154,Z270,Z270⟩,⟨Z1113,(R Z5104 u96 96),Z1113,Z1113⟩,⟨(R Z1971 u104 104),(R Z6756 u104 104),(R Z1971 u104 104),(R Z1971 u104 104)⟩,Z2773⟩,⟨⟨Z429,(R Z4426 u96 96),Z429,Z429⟩,⟨(R u28 Z1322 28),Z5281,(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨Z2238,(R (R Z7068 u16 16) u80 80),Z2238,Z2238⟩,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨Z569,Z4771,Z569,Z569⟩,⟨(R u93 Z1494 93),(R (R Z5535 u96 96) u106 106),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2382,(R (R Z7455 u16 16) u80 80),Z2382,Z2382⟩,Z3463⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3540,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4814,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1565 29),Z5608,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R Z2483 u80 80) u104 104),(R (R (R Z7478 u16 16) u64 64) u80 80),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩⟩,⟨⟨Z166,Z3818,Z166,Z166⟩,⟨Z971,(R Z5006 u96 96),Z971,Z971⟩,⟨Z1837,(R Z6026 u64 64),Z1837,Z1837⟩,Z2626⟩,⟨⟨Z297,(R (R Z4249 u63 63) u127 127),Z297,Z297⟩,⟨(R Z1169 u24 24),(R (R Z5156 u63 63) u127 127),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2044,(R Z6810 u104 104),Z2044,Z2044⟩,(R u103 Z2832 103)⟩,⟨⟨Z496,(R (R Z4587 u63 63) u127 127),Z496,Z496⟩,⟨Z1380,(R Z5364 u96 96),Z1380,Z1380⟩,⟨(R u60 Z2261 60),(R (R Z7198 u16 16) u80 80),(R u60 Z2261 60),(R u60 Z2261 60)⟩,(R u126 (R Z3209 u125 125) 126)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3641,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z719 u80 80),(R (R Z4852 u96 96) u106 106),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1723,(R Z5688 u106 106),Z1723,Z1723⟩,⟨(R u113 Z2512 113),(R Z7597 u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z186,Z3989,Z186,Z186⟩,⟨(R u28 Z1004 28),(R (R Z5053 u63 63) u127 127),(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨Z1868,(R (R Z6326 u16 16) u80 80),Z1868,Z1868⟩,(R Z2679 u124 124)⟩,⟨⟨Z334,(R (R Z4312 u63 63) u127 127),Z334,Z334⟩,⟨(R u88 Z1228 88),(R Z5211 u96 96),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2151,(R Z6860 u104 104),Z2151,Z2151⟩,(R u88 Z2875 88)⟩,⟨⟨Z533,Z4678,Z533,Z533⟩,⟨(R u60 (R u28 Z1420 28) 60),Z5427,(R u60 (R u28 Z1420 28) 60),(R u60 (R u28 Z1420 28) 60)⟩,⟨(R u45 Z2304 45),(R (R Z7398 u16 16) u80 80),(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3691,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z830,(R Z4910 u96 96),Z830,Z830⟩,⟨(R Z1787 u39 39),(R (R (R (R Z5737 u63 63) u96 96) u106 106) u127 127),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2530 49),Z7756,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z233 65),Z4100,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u29 Z1057 29),(R Z5081 u106 106),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1940,Z6534,Z1940,Z1940⟩,Z2750⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4374,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u29 Z1255 29),(R Z5247 u96 96),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2211,(R (R Z6939 u16 16) u80 80),Z2211,Z2211⟩,(R Z2971 u62 62)⟩,⟨⟨Z555,Z4747,Z555,Z555⟩,⟨(R u29 Z1474 29),Z5475,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2330 45),(R (R Z7421 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3760,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z926,(R (R Z4965 u63 63) u127 127),Z926,Z926⟩,⟨Z1821,(R (R Z5806 u63 63) u127 127),Z1821,Z1821⟩,(R u49 Z2579 49)⟩,⟨⟨Z281,Z4174,Z281,Z281⟩,⟨(R Z1118 u24 24),Z5111,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1975,Z6770,Z1975,Z1975⟩,(R u126 Z2777 126)⟩,⟨⟨(R u65 Z447 65),(R (R Z4466 u63 63) u127 127),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1343,(R (R Z5302 u63 63) u127 127),Z1343,Z1343⟩,⟨Z2242,(R (R (R Z7074 u16 16) u80 80) u104 104),Z2242,Z2242⟩,(R u60 (R u28 Z3062 28) 60)⟩,⟨⟨(R u28 Z579 28),(R Z4777 u106 106),(R u28 Z579 28),(R u28 Z579 28)⟩,⟨(R u29 Z1502 29),Z5542,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2409 109),(R (R (R Z7461 u16 16) u80 80) u104 104),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3595,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4822,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1593 93),Z5619,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R Z2487 u80 80) u104 104),(R (R Z7483 u16 16) u80 80),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩⟩,⟨⟨Z174,Z3830,Z174,Z174⟩,⟨Z984,(R Z5014 u106 106),Z984,Z984⟩,⟨Z1847,Z6046,Z1847,Z1847⟩,(R u60 Z2645 60)⟩,⟨⟨Z303,Z4254,Z303,Z303⟩,⟨(R u88 Z1178 88),(R (R Z5164 u63 63) u127 127),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z2048,Z6839,Z2048,Z2048⟩,Z2843⟩,⟨⟨Z506,Z4607,Z506,Z506⟩,⟨(R Z1407 u92 92),(R Z5369 u96 96),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2277,(R Z7249 u104 104),Z2277,Z2277⟩,Z3318⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3647,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z724,Z4864,Z724,Z724⟩,⟨Z1735,(R (R Z5704 u63 63) u127 127),Z1735,Z1735⟩,⟨(R u113 Z2516 113),(R Z7733 u104 104),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z190,Z4016,Z190,Z190⟩,⟨Z1019,(R Z5062 u96 96),Z1019,Z1019⟩,⟨(R u45 Z1879 45),(R (R Z6334 u16 16) u80 80),(R u45 Z1879 45),(R u45 Z1879 45)⟩,Z2705⟩,⟨⟨(R u103 Z341 103),(R Z4326 u96 96),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u88 Z1234 88),Z5216,(R u88 Z1234 88),(R u88 Z1234 88)⟩,⟨Z2159,(R Z6868 u64 64),Z2159,Z2159⟩,(R u88 Z2884 88)⟩,⟨⟨Z539,(R (R Z4708 u63 63) u127 127),Z539,Z539⟩,⟨(R u28 Z1425 28),(R Z5436 u106 106),(R u28 Z1425 28),(R u28 Z1425 28)⟩,⟨(R u109 Z2313 109),(R (R Z7405 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3712,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4923,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u103 Z1796 103),(R (R (R Z5749 u63 63) u96 96) u127 127),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2550 113),(R Z7773 u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z255,(R (R Z4120 u63 63) u127 127),Z255,Z255⟩,⟨(R u93 Z1082 93),Z5089,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1947,(R Z6603 u104 104),Z1947,Z1947⟩,(R Z2760 u62 62)⟩,⟨⟨Z380,Z4386,Z380,Z380⟩,⟨(R u93 Z1292 93),(R (R Z5261 u96 96) u106 106),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2220,(R (R Z6943 u16 16) u80 80),Z2220,Z2220⟩,Z2999⟩,⟨⟨Z560,Z4754,Z560,Z560⟩,⟨(R u93 Z1484 93),(R (R Z5498 u63 63) u127 127),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2336 45),(R (R Z7446 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3764,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z931,(R Z4972 u106 106),Z931,Z931⟩,⟨Z1825,(R (R (R Z5846 u63 63) u106 106) u127 127),Z1825,Z1825⟩,(R u49 Z2590 49)⟩,⟨⟨Z285,Z4190,Z285,Z285⟩,⟨(R u88 Z1124 88),Z5118,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R u103 Z2021 103),(R (R Z6784 u16 16) u80 80),(R u103 Z2021 103),(R u103 Z2021 103)⟩,Z2787⟩,⟨⟨Z466,Z4498,Z466,Z466⟩,⟨(R Z1354 u92 92),(R Z5316 u96 96),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2246,(R (R Z7078 u16 16) u80 80),Z2246,Z2246⟩,(R u60 (R u28 Z3072 28) 60)⟩,⟨⟨(R Z587 u16 16),Z4785,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u29 Z1508 29),(R Z5568 u106 106),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2421 109),(R (R (R Z7465 u16 16) u80 80) u104 104),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3617,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z692 u16 16),(R Z4831 u106 106),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5642 u63 63) u127 127),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2497 49),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z178,Z3860,Z178,Z178⟩,⟨Z989,(R Z5022 u106 106),Z989,Z989⟩,⟨Z1854,(R (R Z6175 u16 16) u80 80),Z1854,Z1854⟩,Z2664⟩,⟨⟨Z314,Z4266,Z314,Z314⟩,⟨(R u88 Z1182 88),(R (R Z5182 u63 63) u127 127),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z2083,Z6845,Z2083,Z2083⟩,(R (R Z2864 u24 24) u64 64)⟩,⟨⟨(R Z510 u106 106),(R (R Z4620 u63 63) u127 127),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R Z1411 u92 92),Z5378,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z7269 u104 104),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,Z3323⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3658,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z748 u16 16),(R (R Z4875 u63 63) u127 127),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1754,(R Z5713 u96 96),Z1754,Z1754⟩,⟨(R u113 Z2521 113),(R Z7740 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z194,(R (R Z4047 u63 63) u127 127),Z194,Z194⟩,⟨(R u88 Z1027 88),(R (R Z5072 u63 63) u127 127),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R u109 Z1906 109),(R (R Z6342 u16 16) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u113 Z2719 113)⟩,⟨⟨(R u103 Z345 103),Z4350,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u88 Z1243 88),Z5226,(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨Z2189,Z6907,Z2189,Z2189⟩,(R u113 Z2927 113)⟩,⟨⟨Z544,Z4733,Z544,Z544⟩,⟨(R u28 Z1430 28),Z5448,(R u28 Z1430 28),(R u28 Z1430 28)⟩,⟨(R u109 Z2318 109),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3718,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z894,Z4939,Z894,Z894⟩,⟨Z1801,(R Z5769 u106 106),Z1801,Z1801⟩,⟨(R u113 Z2554 113),(R Z7781 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z264,Z4134,Z264,Z264⟩,⟨Z1095,Z5097,Z1095,Z1095⟩,⟨Z1957,(R (R Z6733 u16 16) u80 80),Z1957,Z1957⟩,(R u126 Z2768 126)⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4406,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1307,Z5268,Z1307,Z1307⟩,⟨Z2225,(R Z7009 u104 104),Z2225,Z2225⟩,Z3045⟩,⟨⟨Z564,Z4759,Z564,Z564⟩,⟨(R u93 Z1489 93),(R Z5521 u96 96),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2359 109),(R (R Z7451 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3456⟩⟩,⟨⟨⟨Z139,Z3794,Z139,Z139⟩,⟨Z936,Z4981,Z936,Z936⟩,⟨Z1829,(R (R Z5865 u63 63) u127 127),Z1829,Z1829⟩,(R u113 Z2604 113)⟩,⟨⟨Z289,Z4206,Z289,Z289⟩,⟨(R u88 Z1134 88),(R (R Z5126 u63 63) u127 127),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R (R u103 Z2025 103) u104 104),(R (R Z6789 u16 16) u80 80),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,(R Z2810 u39 39)⟩,⟨⟨Z476,(R Z4529 u96 96),Z476,Z476⟩,⟨Z1358,(R (R Z5339 u63 63) u127 127),Z1358,Z1358⟩,⟨(R u60 Z2252 60),(R (R Z7188 u16 16) u80 80),(R u60 Z2252 60),(R u60 Z2252 60)⟩,(R u126 Z3196 126)⟩,⟨⟨Z606,Z4790,Z606,Z606⟩,⟨(R u93 Z1534 93),(R (R Z5583 u63 63) u127 127),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R Z2456 u64 64),(R (R Z7469 u16 16) u80 80),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3503⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28875 ok28875)
