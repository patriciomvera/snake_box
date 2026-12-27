import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1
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
private def s41271 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17249001695) (lf 8707800032884510294036) (lf 57349)) (node (lf 1279055281468424204) (lf 954848888547205148) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 1564861) (lf 7379481341585722294300) (lf 1564861) (lf 1564861)) (node (lf 103367511432038389123694614) (lf 1062934733606715404) (lf 103367511432038389123694614) (lf 103367511432038389123694614))) (node (node (lf 13355901063) (lf 3490079) (lf 16375513136) (lf 13355901063)) (node (lf 8486285992611741450374) (lf 918841537910636588) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1613893) (lf 7896026205547059920926) (lf 1613893) (lf 1613893)) (node (lf 1843423) (lf 118758262923300) (lf 1843423) (lf 1843423))) (node (node (lf 25840603750407) (lf 3359055) (lf 8560172045895129923620) (lf 25840603750407)) (node (lf 95119232770189) (lf 112155421147171) (lf 95119232770189) (lf 95119232770189)) (node (lf 128107668906181) (lf 7822239236948668891180) (lf 128107668906181) (lf 128107668906181)) (node (lf 16443547813) (lf 1108016360619688046) (lf 16443547813) (lf 16443547813))) (node (node (lf 47832447000599) (lf 3375485) (lf 1044953873154637880) (lf 47832447000599)) (node (lf 16443023509) (lf 7895981166252251250712) (lf 16443023509) (lf 16443023509)) (node (lf 53331750395977) (lf 1008906378532208694) (lf 53331750395977) (lf 53331750395977)) (node (lf 16040943791) (lf 1153051256106614792) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 1597575) (lf 3219847) (lf 738672805482364950) (lf 1597575)) (node (lf 999886538786652302) (lf 864777994168983582) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 499757) (lf 7896071240443822080028) (lf 499757) (lf 499757)) (node (lf 9076798002144061472918) (lf 1071941932995690510) (lf 9076798002144061472918) (lf 9076798002144061472918))) (node (node (lf 11342520453) (lf 3195179) (lf 129755526299716) (lf 11342520453)) (node (lf 31338833158153) (lf 900827139535339566) (lf 31338833158153) (lf 31338833158153)) (node (lf 8412670172896167502018) (lf 954849988058923038) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 141302345474257) (lf 1098969578946330662) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 14026924169) (lf 3408215) (lf 7674674288259443916838) (lf 14026924169)) (node (lf 61026184060967) (lf 117653516173379) (lf 61026184060967) (lf 61026184060967)) (node (lf 15772262603) (lf 7896125292435443646508) (lf 15772262603) (lf 15772262603)) (node (lf 15638257863) (lf 14496628744) (lf 15638257863) (lf 15638257863))) (node (node (lf 118209782161559) (lf 734173610880778264) (lf 1153035866970128452) (lf 118209782161559)) (node (lf 93696104730989123407757334) (lf 7379562404179991855128) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5704933395) (lf 7896161332227578953792) (lf 5704933395) (lf 5704933395)) (node (lf 140753462198504) (lf 972885281047347212) (lf 140753462198504) (lf 140753462198504)))) (node (node (node (lf 4630683653) (lf 3293449) (lf 8707908120375079010326) (lf 4630683653)) (node (lf 88255274378863047984037892) (lf 1008893184392323102) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953575599) (lf 6346436652957855711262) (lf 12953575599) (lf 12953575599)) (node (lf 1008925627905540248) (lf 747682760361295894) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 13624500363) (lf 3359031) (lf 130855843250256) (lf 13624500363)) (node (lf 128104447402121) (lf 954863187500105782) (lf 128104447402121) (lf 128104447402121)) (node (lf 127008023044231) (lf 783718699374067752) (lf 127008023044231) (lf 127008023044231)) (node (lf 1990885) (lf 891820488761327684) (lf 1990885) (lf 1990885))) (node (node (lf 14161207443) (lf 3490145) (lf 118759604289584) (lf 14161207443)) (node (lf 1071961176664260774) (lf 7526974227183351070744) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 114912724082885) (lf 7527136368864564609070) (lf 114912724082885) (lf 114912724082885)) (node (lf 15638241449) (lf 1153012773199069192) (lf 15638241449) (lf 15638241449))) (node (node (lf 31337759301653) (lf 83568118751256) (lf 1044953874094161990) (lf 31337759301653)) (node (lf 9076626847213796245654) (lf 8265096191712208519192) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1531270608053633044) (lf 1008922871206674510) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 7852679253) (lf 135249460641806) (lf 7852679253) (lf 7852679253)))) (node (node (node (lf 2617319431) (lf 3162391) (lf 101166210285606) (lf 2617319431)) (node (lf 30239724199943) (lf 1008898686447255592) (lf 30239724199943) (lf 30239724199943)) (node (lf 1441187618913452080) (lf 7822194193255813709854) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 999920077649821850) (lf 13959913552) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 112710479093899) (lf 3178821) (lf 135255903092846) (lf 112710479093899)) (node (lf 11611234443) (lf 954868679756505152) (lf 11611234443) (lf 11611234443)) (node (lf 57729796874249) (lf 8265042157312772997160) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047258181) (lf 118761215713360) (lf 7047258181) (lf 7047258181))) (node (node (lf 86321931657349) (lf 3342701) (lf 17181638704) (lf 86321931657349)) (node (lf 1990835) (lf 6420223625954293252120) (lf 1990835) (lf 1990835)) (node (lf 44535523139599) (lf 8265096203806836424750) (lf 44535523139599) (lf 44535523139599)) (node (lf 7315693645) (lf 7674737322161552801800) (lf 7315693645) (lf 7315693645))) (node (node (lf 972861642219094152) (lf 783715955829489692) (lf 9003074071839315427408) (lf 972861642219094152)) (node (lf 12416639129) (lf 7084306414808068325404) (lf 12416639129) (lf 12416639129)) (node (lf 9003002018649834406084) (lf 1071941932593037320) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577650871) (lf 1153022669206519822) (lf 16577650871) (lf 16577650871))))) (node (node (node (node (lf 90119) (lf 140753999085790) (lf 1153049057888632852) (lf 90119)) (node (lf 990895282651873428) (lf 963877533110681628) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1564851) (lf 7895990175650529263644) (lf 1564851) (lf 1564851)) (node (lf 135804250415303) (lf 140747891376140) (lf 135804250415303) (lf 135804250415303))) (node (node (lf 40134926082057) (lf 3227941) (lf 108863999754296) (lf 40134926082057)) (node (lf 26940786663461) (lf 954857684640227372) (lf 26940786663461) (lf 26940786663461)) (node (lf 97926681115943860034904130) (lf 864777995108745246) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1826975) (lf 1098968479434702884) (lf 1826975) (lf 1826975))) (node (node (lf 9961593097067773902854) (lf 3539279) (lf 9076689887159191650340) (lf 9961593097067773902854)) (node (lf 130303739076749) (lf 954875282128011340) (lf 130303739076749) (lf 130303739076749)) (node (lf 119311039013001) (lf 7527136367765052981292) (lf 119311039013001) (lf 119311039013001)) (node (lf 7449944167) (lf 639585917098639368) (lf 7449944167) (lf 7449944167))) (node (node (lf 30238650327047) (lf 3473789) (lf 7674737355146901635140) (lf 30238650327047)) (node (lf 1098979476094877844) (lf 7379481339386699038744) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 1513262256791060552) (lf 7527172407557188288576) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 16040943791) (lf 675616913140924428) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 1335443) (lf 3318163) (lf 8560027923010472411158) (lf 1335443)) (node (lf 1335331) (lf 900809546275553310) (lf 1335331) (lf 1335331)) (node (lf 12953559197) (lf 7822320292945868685340) (lf 12953559197) (lf 12953559197)) (node (lf 119311441764505) (lf 738675560972320788) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 13490135177) (lf 3359023) (lf 17181474884) (lf 13490135177)) (node (lf 57728186064937) (lf 107214061289518) (lf 57728186064937) (lf 57728186064937)) (node (lf 8412670172895966150788) (lf 8265096195010743402526) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1153045214564942040) (lf 108862053597232) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 114358739894408) (lf 3539287) (lf 1153029267886997542) (lf 114358739894408)) (node (lf 61026049777679) (lf 963886874261880899) (lf 61026049777679) (lf 61026049777679)) (node (lf 1679437) (lf 1008900880974069804) (lf 1679437) (lf 1679437)) (node (lf 16040911015) (lf 17180983304) (lf 16040911015) (lf 16040911015))) (node (node (lf 100615985488007) (lf 774708756306296856) (lf 140751985475652) (lf 100615985488007)) (node (lf 101717107859607) (lf 7896071238244798824472) (lf 101717107859607) (lf 101717107859607)) (node (lf 14430150867) (lf 8265060189303468556360) (lf 14430150867) (lf 14430150867)) (node (lf 140753327947984) (lf 8707908114877520871436) (lf 140753327947984) (lf 140753327947984)))) (node (node (node (lf 11074084997) (lf 3244301) (lf 101166076067876) (lf 11074084997)) (node (lf 95119098552453) (lf 878296496611885096) (lf 95119098552453) (lf 95119098552453)) (node (lf 12819292319) (lf 7379454321087469649950) (lf 12819292319) (lf 12819292319)) (node (lf 680011) (lf 936833944711200790) (lf 680011) (lf 680011))) (node (node (lf 42333143932939) (lf 3359035) (lf 15571026024) (lf 42333143932939)) (node (lf 128105521160329) (lf 1008906378532118582) (lf 128105521160329) (lf 128105521160329)) (node (lf 8486466154191170060422) (lf 7527091329569755938856) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1990887) (lf 1062957274601717828) (lf 1990887) (lf 1990887))) (node (node (lf 46731190509587) (lf 3195235) (lf 118760409694256) (lf 46731190509587)) (node (lf 26941189365801) (lf 8264843990133075312664) (lf 26941189365801) (lf 26941189365801)) (node (lf 130306155323589) (lf 8265006131814288850990) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449976939) (lf 1044909887320358920) (lf 7449976939) (lf 7449976939))) (node (node (lf 1261038683667218440) (lf 963853888912646168) (lf 8707908146763358076998) (lf 1261038683667218440)) (node (lf 35737953558569) (lf 6420178592157042720796) (lf 35737953558569) (lf 35737953558569)) (node (lf 134704738771155) (lf 698136016694919176) (lf 134704738771155) (lf 134704738771155)) (node (lf 16443547861) (lf 7231862345302922264590) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 4764852231) (lf 3424537) (lf 127554489745446) (lf 4764852231)) (node (lf 88859811084653856798556166) (lf 783720904101576748) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 140750441922748) (lf 7084333437505344225310) (lf 140750441922748) (lf 140750441922748)) (node (lf 14832804045) (lf 15838961772) (lf 14832804045) (lf 14832804045))) (node (node (lf 11611119757) (lf 3293509) (lf 17181884534) (lf 11611119757)) (node (lf 15771984011) (lf 963875879145463872) (lf 15771984011) (lf 15771984011)) (node (lf 119310502125765) (lf 8265105207707556298792) (lf 119310502125765) (lf 119310502125765)) (node (lf 7315693605) (lf 140751448268880) (lf 7315693605) (lf 7315693605))) (node (node (lf 117108257235077) (lf 3285391) (lf 7674728341350577111096) (lf 117108257235077)) (node (lf 12416606357) (lf 7527028270378879615000) (lf 12416606357) (lf 12416606357)) (node (lf 52232238784527) (lf 864791189248278582) (lf 52232238784527) (lf 52232238784527)) (node (lf 15906726093) (lf 1153030365385375752) (lf 15906726093) (lf 15906726093))) (node (node (lf 972878684850651272) (lf 878301993364799516) (lf 1071984269159415912) (lf 972878684850651272)) (node (lf 12953526441) (lf 8264898035527627112476) (lf 12953526441) (lf 12953526441)) (node (lf 9003002017000365523092) (lf 698139315498287116) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7986913337) (lf 1098997065864609806) (lf 7986913337) (lf 7986913337))))) (node (node (node (node (lf 1106053) (lf 135255903944894) (lf 101165136543766) (lf 1106053)) (node (lf 34636696838159) (lf 756694358199435294) (lf 34636696838159) (lf 34636696838159)) (node (lf 1466523) (lf 7527091322972686172188) (lf 1466523) (lf 1466523)) (node (lf 118211661586583) (lf 747682759824424974) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 79791760605869319544422404) (lf 3162407) (lf 129754720993336) (lf 79791760605869319544422404)) (node (lf 26940786663433) (lf 1008900880973979692) (lf 26940786663433) (lf 26940786663433)) (node (lf 117111747322053) (lf 7527172388865490616350) (lf 117111747322053) (lf 117111747322053)) (node (lf 23623114846) (lf 828753601303609382) (lf 23623114846) (lf 23623114846))) (node (node (lf 11745222795) (lf 3277139) (lf 140751985213476) (lf 11745222795)) (node (lf 1062952877763674252) (lf 963882483530252364) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 7969930299079227113608) (lf 8265006130714777223212) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7986864231) (lf 8707538817509052563464) (lf 7986864231) (lf 7986864231))) (node (node (lf 87421443301523) (lf 89620398759960) (lf 9002902928456405270596) (lf 87421443301523)) (node (lf 31339772796951) (lf 7895990173451506008088) (lf 31339772796951) (lf 31339772796951)) (node (lf 15101206733) (lf 8265042170506912530496) (lf 15101206733) (lf 15101206733)) (node (lf 16040960209) (lf 107761535320076) (lf 16040960209) (lf 16040960209)))) (node (node (node (lf 872488965) (lf 3449251) (lf 140747555078166) (lf 872488965)) (node (lf 417827) (lf 918821190502998046) (lf 417827) (lf 417827)) (node (lf 1564735) (lf 7822338307344378200092) (lf 1564735) (lf 1564735)) (node (lf 123709622493385) (lf 891797948303196180) (lf 123709622493385) (lf 123709622493385))) (node (node (lf 1006739467) (lf 3211569) (lf 129755660517446) (lf 1006739467)) (node (lf 89464347826474012186542088) (lf 1008901980485607470) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 56630687948871) (lf 7084324435803647606824) (lf 56630687948871) (lf 56630687948871)) (node (lf 843877) (lf 129752774836272) (lf 843877) (lf 843877))) (node (node (lf 1543675923) (lf 3473755) (lf 1044953871946678310) (lf 1543675923)) (node (lf 91277957943849737030778894) (lf 1008923977362178134) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 59928820162629) (lf 7084369475098456277038) (lf 59928820162629) (lf 59928820162629)) (node (lf 9076870068535266164902) (lf 747672308155727880) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 6715326495144419672198) (lf 819738698689306648) (lf 1153052359644790852) (lf 6715326495144419672198)) (node (lf 135801968418983) (lf 8265042148516679974936) (lf 135801968418983) (lf 135801968418983)) (node (lf 14430134419) (lf 8265105225299742343240) (lf 14430134419) (lf 14430134419)) (node (lf 16577896691) (lf 90169483231246) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 13221601413) (lf 3211535) (lf 14496858148) (lf 13221601413)) (node (lf 11611185285) (lf 864783498371137576) (lf 11611185285) (lf 11611185285)) (node (lf 1564831) (lf 7895963155152276619294) (lf 1564831) (lf 1564831)) (node (lf 1810635) (lf 11007123492) (lf 1810635) (lf 1810635))) (node (node (lf 9887652997285959254020) (lf 3350935) (lf 2097368) (lf 9887652997285959254020)) (node (lf 8560118005452542083208) (lf 918839882200645667) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 57729259987013) (lf 8264961092519480180776) (lf 57729259987013) (lf 57729259987013)) (node (lf 1925315) (lf 936857584546742342) (lf 1925315) (lf 1925315))) (node (node (lf 46731190509573) (lf 3178857) (lf 140750776483888) (lf 46731190509573)) (node (lf 1369121227842879528) (lf 6715326495137909162008) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 121509793800333) (lf 8265042160611307880494) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906726059) (lf 8560117987306438590472) (lf 15906726059) (lf 15906726059))) (node (node (lf 101715094462601) (lf 1008913529116033048) (lf 1062968273274765392) (lf 101715094462601)) (node (lf 3825655849) (lf 7526983236581629083676) (lf 3825655849) (lf 3825655849)) (node (lf 134705007239381) (lf 747682759421771784) (lf 134705007239381) (lf 134705007239381)) (node (lf 7986798679) (lf 9002749776382260445198) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 9597689991) (lf 3440925) (lf 12348489776) (lf 9597689991)) (node (lf 96218610196615) (lf 864785690750451747) (lf 96218610196615) (lf 96218610196615)) (node (lf 565315) (lf 7822203200455068467230) (lf 565315) (lf 565315)) (node (lf 1826911) (lf 16510050422) (lf 1826911) (lf 1826911))) (node (node (lf 112710479093893) (lf 3227975) (lf 8707610890496253411364) (lf 112710479093893)) (node (lf 59926403964941) (lf 1008913531800387648) (lf 59926403964941) (lf 59926403964941)) (node (lf 128107132035271) (lf 7527055302971760164908) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906709733) (lf 1071984265065775208) (lf 15906709733) (lf 15906709733))) (node (node (lf 14295474325) (lf 3252619) (lf 1153029269094957112) (lf 14295474325)) (node (lf 12685090981) (lf 8264898033328603856920) (lf 12685090981) (lf 12685090981)) (node (lf 100949364644900102929465414) (lf 900819986267308086) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15906480301) (lf 1153035862943596552) (lf 15906480301) (lf 15906480301))) (node (node (lf 1286299) (lf 900805692213452828) (lf 140753462034542) (lf 1286299)) (node (lf 516157) (lf 7379472334386467536924) (lf 516157) (lf 516157)) (node (lf 47834326425623) (lf 747682759690207244) (lf 47834326425623) (lf 47834326425623)) (node (lf 206716105818168) (lf 107762072190996) (lf 206716105818168) (lf 206716105818168))))) (node (node (node (node (lf 1597573) (lf 17248821441) (lf 129752439291926) (lf 1597573)) (node (lf 10551960982613777399830) (lf 774706001822973982) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362575917) (lf 7379562406379015110684) (lf 4362575917) (lf 4362575917)) (node (lf 9076798002144061571270) (lf 936833944174329870) (lf 9076798002144061571270) (lf 9076798002144061571270))) (node (node (lf 11342520455) (lf 3309863) (lf 108864805060676) (lf 11342520455)) (node (lf 57727112241161) (lf 864786796906020910) (lf 57727112241161) (lf 57727112241161)) (node (lf 125908377247941) (lf 918821190637289502) (lf 125908377247941) (lf 125908377247941)) (node (lf 141302345490649) (lf 118758397141030) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 96217938911371) (lf 3424597) (lf 936839987327270950) (lf 96217938911371)) (node (lf 26941189349391) (lf 1008918479804039244) (lf 26941189349391) (lf 26941189349391)) (node (lf 1663051) (lf 7896107278036934131756) (lf 1663051) (lf 1663051)) (node (lf 7986798631) (lf 101164197019656) (lf 7986798631) (lf 7986798631))) (node (node (lf 100615985504407) (lf 123158389325859) (lf 8560226106682844512324) (lf 100615985504407)) (node (lf 93694038668630720082395158) (lf 7527091320773662916632) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1712329) (lf 8265060184905422045248) (lf 1712329) (lf 1712329)) (node (lf 17248919785) (lf 135249326424076) (lf 17248919785) (lf 17248919785)))) (node (node (node (lf 1409392645) (lf 3178761) (lf 1153035863883120662) (lf 1409392645)) (node (lf 1466531) (lf 954852741804097566) (lf 1466531) (lf 1466531)) (node (lf 4228309039) (lf 963856087936253980) (lf 4228309039) (lf 4228309039)) (node (lf 1008925627905638600) (lf 1062934734143586324) (lf 1008925627905638600) (lf 1008925627905638600))) (node (node (lf 11476770955) (lf 3195187) (lf 17181491270) (lf 11476770955)) (node (lf 92919941079177) (lf 878307492667850806) (lf 92919941079177) (lf 92919941079177)) (node (lf 98531217785703672605851654) (lf 8264916056523206393896) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 843811) (lf 891813891691561016) (lf 843811) (lf 843811))) (node (node (lf 5570224147) (lf 3375457) (lf 8707908129171172032550) (lf 5570224147)) (node (lf 105015105872015) (lf 6420169582758764707864) (lf 105015105872015) (lf 105015105872015)) (node (lf 12248998395249496195084) (lf 7822239238048180518958) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 15638257865) (lf 7674593206973476683784) (lf 15638257865) (lf 15638257865))) (node (node (lf 7896026205551489900678) (lf 878307490654584856) (lf 8707800060372300988486) (lf 7896026205551489900678)) (node (lf 135801968320663) (lf 8265060162915189489688) (lf 135801968320663) (lf 135801968320663)) (node (lf 46734814781461) (lf 7896161338824648720460) (lf 46734814781461) (lf 46734814781461)) (node (lf 1108019665060905138) (lf 107761669537806) (lf 1108019665060905138) (lf 1108019665060905138)))) (node (node (node (lf 7231862348606289805445) (lf 3195157) (lf 134151425392676) (lf 7231862348606289805445)) (node (lf 1368103) (lf 92369916117032) (lf 1368103) (lf 1368103)) (node (lf 11806208975238779568176) (lf 7084324430306089467934) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1826971) (lf 13153894427) (lf 1826971) (lf 1826971))) (node (node (lf 10537246859) (lf 3473729) (lf 17181769832) (lf 10537246859)) (node (lf 3154485291) (lf 105558351282211) (lf 3154485291) (lf 3154485291)) (node (lf 57729259986953) (lf 7527172394363048755240) (lf 57729259986953) (lf 57729259986953)) (node (lf 8929278100447367282850) (lf 1071965573368102982) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 117108257235091) (lf 3178861) (lf 1107999865461932080) (lf 117108257235091)) (node (lf 7717969971) (lf 7822131139562495524888) (lf 7717969971) (lf 7717969971)) (node (lf 8707800064226900869260) (lf 8265060175009817395246) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1071986469458493610) (lf 972885280778911752) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 119307280490633) (lf 756694358065217564) (lf 8707908152260916215888) (lf 119307280490633)) (node (lf 4362543129) (lf 8264852999531353325596) (lf 4362543129) (lf 4362543129)) (node (lf 134704738771093) (lf 891797947497889800) (lf 134704738771093) (lf 134704738771093)) (node (lf 16577880247) (lf 882783596853985294) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 10134610055) (lf 3359007) (lf 1769520) (lf 10134610055)) (node (lf 127005875364007) (lf 900814494413422636) (lf 127005875364007) (lf 127005875364007)) (node (lf 1614019) (lf 7379517371482252951582) (lf 1614019) (lf 1614019)) (node (lf 6376054863) (lf 828752501791981604) (lf 6376054863) (lf 6376054863))) (node (node (lf 1171471) (lf 3375437) (lf 140748494602276) (lf 1171471)) (node (lf 59926403915789) (lf 109964249645128) (lf 59926403915789) (lf 59926403915789)) (node (lf 128106595147913) (lf 8264925065921484406828) (lf 128106595147913) (lf 128106595147913)) (node (lf 16443613413) (lf 1099008061853302892) (lf 16443613413) (lf 16443613413))) (node (node (lf 30238650343447) (lf 3506553) (lf 9076689898154307928120) (lf 30238650343447)) (node (lf 16443187365) (lf 7379472332187444281368) (lf 16443187365) (lf 16443187365)) (node (lf 1712209) (lf 918834384776822838) (lf 1712209) (lf 1712209)) (node (lf 1648378493627318350) (lf 8707908112678497615880) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 1286173) (lf 89620667285532) (lf 1286173) (lf 1286173)) (node (lf 516139) (lf 7895981168451274506268) (lf 516139) (lf 516139)) (node (lf 12617996332616565440534) (lf 891797947766325260) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 25502318652) (lf 135249863294996) (lf 25502318652) (lf 25502318652)))))) (node (node (node (node (node (lf 90117) (lf 17249001663) (lf 1153035863748902932) (lf 90117)) (node (lf 103914386137229) (lf 954870333855924252) (lf 103914386137229) (lf 103914386137229)) (node (lf 1548467) (lf 7527055294175667142684) (lf 1548467) (lf 1548467)) (node (lf 119311441748167) (lf 1071941932861472780) (lf 119311441748167) (lf 119311441748167))) (node (node (lf 13356032135) (lf 3522847) (lf 16509747248) (lf 13356032135)) (node (lf 8486322021408760414342) (lf 94568939372588) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 46734412161093) (lf 8264961087021922041886) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101321375) (lf 1044925283906158628) (lf 15101321375) (lf 15101321375))) (node (node (lf 43433863536647) (lf 3408207) (lf 1153029267752779812) (lf 43433863536647)) (node (lf 130303739125925) (lf 112161125417036) (lf 130303739125925) (lf 130303739125925)) (node (lf 119310502109321) (lf 7896026213243641315372) (lf 119310502109321) (lf 119310502109321)) (node (lf 15369543845) (lf 8707493781512778776584) (lf 15369543845) (lf 15369543845))) (node (node (lf 30238650327059) (lf 3391869) (lf 1062968271664152632) (lf 30238650327059)) (node (lf 846777896962130068) (lf 8264916047727113371672) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 1513254010252525640) (lf 7896161326730020814902) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 1958119) (lf 1153055654153191432) (lf 1958119) (lf 1958119)))) (node (node (node (lf 1204363) (lf 3227907) (lf 7231862349700968775702) (lf 1204363)) (node (lf 999903581552459926) (lf 864780749256523806) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 499741) (lf 8265006121918684200988) (lf 499741) (lf 499741)) (node (lf 9076798001593970114710) (lf 140747891392526) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 13490004101) (lf 3391789) (lf 130855037943876) (lf 13490004101)) (node (lf 57728185999397) (lf 918829992434565166) (lf 57728185999397) (lf 57728185999397)) (node (lf 7822338331541218279556) (lf 963857187447881758) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 141302345441489) (lf 1107976778201088038) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 14026907785) (lf 3424599) (lf 8560118003799113007142) (lf 14026907785)) (node (lf 61026184060943) (lf 117660831105102) (lf 61026184060943) (lf 61026184060943)) (node (lf 13758980235) (lf 8265060173910305767468) (lf 13758980235) (lf 13758980235)) (node (lf 15638257831) (lf 127552476479496) (lf 15638257831) (lf 15638257831))) (node (node (lf 100615985488019) (lf 711652308504789016) (lf 1044953873959944260) (lf 100615985488019)) (node (lf 101717107957927) (lf 7527136356769936703512) (lf 101717107957927) (lf 101717107957927)) (node (lf 7718232147) (lf 8265096213702441074752) (lf 7718232147) (lf 7718232147)) (node (lf 130857723298000) (lf 972891878117212172) (lf 130857723298000) (lf 130857723298000)))) (node (node (node (lf 4630814725) (lf 3326217) (lf 1153049058022850582) (lf 4630814725)) (node (lf 10773348921001831055364) (lf 1008893184392585246) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12953575583) (lf 6420223629252828135454) (lf 12953575583) (lf 12953575583)) (node (lf 1008925627771322520) (lf 85222217875478) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 7453250302387237781643) (lf 3408183) (lf 134154378182736) (lf 7453250302387237781643)) (node (lf 101716168319113) (lf 954863182198366262) (lf 101716168319113) (lf 101716168319113)) (node (lf 1035945575462789314) (lf 8264925063722461151272) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1876163) (lf 936856485035114564) (lf 1876163) (lf 1876163))) (node (node (lf 7748434236364146507923) (lf 3514795) (lf 1044936275599491120) (lf 7748434236364146507923)) (node (lf 1071952929991475342) (lf 702645109988229144) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 130305886871749) (lf 864786791201767470) (lf 130305886871749) (lf 130305886871749)) (node (lf 128108474212521) (lf 828737101985349640) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 31337759301641) (lf 107212584894488) (lf 1062968272603676742) (lf 31337759301641)) (node (lf 9076653869361651826838) (lf 8265105198911463276568) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1531287650685304852) (lf 1008923970718318670) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 958565) (lf 6125057700878335901710) (lf 958565) (lf 958565)))) (node (node (node (lf 4764803079) (lf 3211543) (lf 107763280150566) (lf 4764803079)) (node (lf 56628540203047) (lf 1008898681950724136) (lf 56628540203047) (lf 56628540203047)) (node (lf 106115624304824) (lf 7895981169550786134046) (lf 106115624304824) (lf 106115624304824)) (node (lf 15101305045) (lf 1769499) (lf 15101305045) (lf 15101305045))) (node (node (lf 10537246853) (lf 3195205) (lf 17181818990) (lf 10537246853)) (node (lf 15772000427) (lf 954870336271843392) (lf 15772000427) (lf 15772000427)) (node (lf 12101532530700077023300) (lf 8265060171711282511912) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 7047258149) (lf 1044949473161969744) (lf 7047258149) (lf 7047258149))) (node (node (lf 10537345173) (lf 3162479) (lf 1062977062656868400) (lf 10537345173)) (node (lf 12282388627) (lf 6715371531134182948888) (lf 12282388627) (lf 12282388627)) (node (lf 52232238784583) (lf 8265105211006091182126) (lf 52232238784583) (lf 52232238784583)) (node (lf 7315693613) (lf 972886380290555912) (lf 7315693613) (lf 7315693613))) (node (node (lf 972878684850667668) (lf 878297595318222876) (lf 1153055658985029712) (lf 972878684850667668)) (node (lf 106115288719529) (lf 7527028272577902870556) (lf 106115288719529) (lf 106115288719529)) (node (lf 8117540287063797563540) (lf 1107970729612066824) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 135805189939383) (lf 1153029266276384782) (lf 135805189939383) (lf 135805189939383))))) (node (node (node (node (lf 548871) (lf 140753999085758) (lf 90170020102166) (lf 548871)) (node (lf 990895282651873420) (lf 1008895937198424092) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1564843) (lf 8264925057125391384604) (lf 1564843) (lf 1564843)) (node (lf 119311441649815) (lf 698140415144149006) (lf 119311441649815) (lf 119311441649815))) (node (node (lf 9740061028098481635332) (lf 3260709) (lf 114361557975096) (lf 9740061028098481635332)) (node (lf 22542605918217) (lf 954870334929666092) (lf 22542605918217) (lf 22542605918217)) (node (lf 97926681079912863791333380) (lf 7822284265248361283614) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1843297) (lf 1107975678689460260) (lf 1843297) (lf 1843297))) (node (node (lf 9961593105863866925062) (lf 3178833) (lf 1153030367264423972) (lf 9961593105863866925062)) (node (lf 846771849111306380) (lf 954875276826345539) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 128107132035209) (lf 864785691690139692) (lf 128107132035209) (lf 128107132035209)) (node (lf 7986815079) (lf 8707502788712033533960) (lf 7986815079) (lf 7986815079))) (node (node (lf 47830836371463) (lf 3506557) (lf 972886384317087812) (lf 47830836371463)) (node (lf 1098981675118133396) (lf 7527055291976643887128) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 14027432137) (lf 900825483825446976) (lf 14027432137) (lf 14027432137)) (node (lf 16040911023) (lf 90169349013516) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 1597587) (lf 3326211) (lf 8781388851895389683734) (lf 1597587)) (node (lf 303139) (lf 900827138461597726) (lf 303139) (lf 303139)) (node (lf 1548461) (lf 7896107269240841109532) (lf 1548461) (lf 1548461)) (node (lf 123709622509769) (lf 747682760227078164) (lf 123709622509769) (lf 123709622509769))) (node (node (lf 13490266249) (lf 3457327) (lf 114362497499206) (lf 13490266249)) (node (lf 57727649128457) (lf 954870335063883822) (lf 57727649128457) (lf 57727649128457)) (node (lf 1630279) (lf 8265105202209998159902) (lf 1630279) (lf 1630279)) (node (lf 1153045214564942032) (lf 114359611818032) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 13959807116) (lf 3359067) (lf 972886382303821862) (lf 13959807116)) (node (lf 91276186993368266130636814) (lf 1008922871206674499) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 59928551710789) (lf 7896161321232462676012) (lf 59928551710789) (lf 59928551710789)) (node (lf 16577781959) (lf 738665108900970504) (lf 16577781959) (lf 16577781959))) (node (node (lf 118208171532423) (lf 878296495538143256) (lf 9003056050843736145988) (lf 118208171532423)) (node (lf 135802102669479) (lf 8265006119719660945432) (lf 135802102669479) (lf 135802102669479)) (node (lf 16309199059) (lf 963880277192065096) (lf 16309199059) (lf 16309199059)) (node (lf 1990771) (lf 1153049057351761932) (lf 1990771) (lf 1990771)))) (node (node (node (lf 13221568645) (lf 3293453) (lf 107763145932836) (lf 13221568645)) (node (lf 11342749829) (lf 783718705078321192) (lf 11342749829) (lf 11342749829)) (node (lf 1564855) (lf 7527028273677414498334) (lf 1564855) (lf 1564855)) (node (lf 1558297153620230170) (lf 1044920335768289302) (lf 1558297153620230170) (lf 1558297153620230170))) (node (node (lf 24740957888517) (lf 3391803) (lf 15839461484) (lf 24740957888517)) (node (lf 828755251310133384) (lf 1008913531129298998) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1035945575395639430) (lf 819747496393097256) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1892547) (lf 1071964473856475204) (lf 1892547) (lf 1892547))) (node (node (lf 15944596496389) (lf 3260771) (lf 140750642249776) (lf 15944596496389)) (node (lf 35737416622125) (lf 6198817661073102192664) (lf 35737416622125) (lf 35737416622125)) (node (lf 114912724033677) (lf 7527172397661583638574) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315742763) (lf 140746615554056) (lf 7315742763) (lf 7315742763))) (node (node (lf 1261038683667202056) (lf 963859940656201752) (lf 9003056051943247773766) (lf 1261038683667202056)) (node (lf 35737953558553) (lf 6715326497336932417564) (lf 35737953558553) (lf 35737953558553)) (node (lf 134704470319301) (lf 698140414741495816) (lf 134704470319301) (lf 134704470319301)) (node (lf 134706416615636) (lf 7305649321597894688782) (lf 134706416615636) (lf 134706416615636)))) (node (node (node (lf 2617434119) (lf 3522841) (lf 130853024677926) (lf 2617434119)) (node (lf 88859811120682653817520134) (lf 878297596391964716) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 140750441922744) (lf 7379481342685233922078) (lf 140750441922744) (lf 140750441922744)) (node (lf 14832803997) (lf 15973179502) (lf 14832803997) (lf 14832803997))) (node (node (lf 13758603405) (lf 3342661) (lf 747687701318516772) (lf 13758603405)) (node (lf 8633859947400709554314) (lf 963877535526600768) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128106595147973) (lf 6715398563727063498796) (lf 128106595147973) (lf 128106595147973)) (node (lf 7852564549) (lf 127557845606504) (lf 7852564549) (lf 7852564549))) (node (node (lf 14295441557) (lf 3309935) (lf 972885284000137272) (lf 14295441557)) (node (lf 16443187379) (lf 756688305516773400) (lf 16443187379) (lf 16443187379)) (node (lf 61028331806735) (lf 7822284278442500816950) (lf 61028331806735) (lf 61028331806735)) (node (lf 15906726061) (lf 972891877848776712) (lf 15906726061) (lf 15906726061))) (node (node (lf 1269787) (lf 864780749122306076) (lf 1108013066178445416) (lf 1269787)) (node (lf 12953526425) (lf 6420241642551826022428) (lf 12953526425) (lf 12953526425)) (node (lf 9003002018649834291348) (lf 698140415009931276) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 7986815033) (lf 90169885884436) (lf 7986815033) (lf 7986815033))))) (node (node (node (node (lf 1138821) (lf 2105569) (lf 108861718052886) (lf 1138821)) (node (lf 52228882882575) (lf 878294296917508126) (lf 52228882882575) (lf 52228882882575)) (node (lf 1400987) (lf 819740899323330588) (lf 1400987) (lf 1400987)) (node (lf 135804116164759) (lf 85221681004558) (lf 135804116164759) (lf 135804116164759))) (node (node (lf 9740205152083657170950) (lf 3211559) (lf 130854232637496) (lf 9740205152083657170950)) (node (lf 57727649128487) (lf 1008913530458210348) (lf 57727649128487) (lf 57727649128487)) (node (lf 112713432342661) (lf 900806792127774750) (lf 112713432342661) (lf 112713432342661)) (node (lf 193520556818512) (lf 882796796832153638) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 10671480967) (lf 3342675) (lf 8707908128071660404772) (lf 10671480967)) (node (lf 8707709974640019669132) (lf 1008918473160097827) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8560226109437932765320) (lf 7527172396562072010796) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449927751) (lf 90169080578056) (lf 7449927751) (lf 7449927751))) (node (node (lf 100615582834835) (lf 89620801413150) (lf 9076689904751377694788) (lf 100615582834835)) (node (lf 31339772698647) (lf 8264925054926368129048) (lf 31339772698647) (lf 31339772698647)) (node (lf 1712333) (lf 918839882334961728) (lf 1712333) (lf 1712333)) (node (lf 17248936169) (lf 108861046964236) (lf 17248936169) (lf 17248936169)))) (node (node (node (lf 1409359877) (lf 3482023) (lf 972878684648570902) (lf 1409359877)) (node (lf 1351843) (lf 918841536971112478) (lf 1351843) (lf 1351843)) (node (lf 4362592311) (lf 7896125283639350624284) (lf 4362592311) (lf 4362592311)) (node (lf 123709622493337) (lf 936833944576983060) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 5033271307) (lf 3244337) (lf 130855172161606) (lf 5033271307)) (node (lf 89464347826477860678582280) (lf 1008913530592428078) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 47834057990151) (lf 7379472340983537303592) (lf 47834057990151) (lf 47834057990151)) (node (lf 876645) (lf 130852286480432) (lf 876645) (lf 876645))) (node (node (lf 3422724115) (lf 3490139) (lf 1062968270456193062) (lf 3422724115)) (node (lf 96218744414351) (lf 5829873772398985314328) (lf 96218744414351) (lf 96218744414351)) (node (lf 44535388872717) (lf 7379517380278345973806) (lf 44535388872717) (lf 44535388872717)) (node (lf 1908841) (lf 6789149491433807593480) (lf 1908841) (lf 1908841))) (node (node (lf 7895918115861830975622) (lf 819744752580083736) (lf 1153056757691367492) (lf 7895918115861830975622)) (node (lf 135801968418967) (lf 918817892102406168) (lf 135801968418967) (lf 135801968418967)) (node (lf 8929188018558074372242) (lf 954875276826361932) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16443662547) (lf 91268994875406) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 11074183301) (lf 3244303) (lf 127554355527716) (lf 11074183301)) (node (lf 15369347237) (lf 900827139132686376) (lf 15369347237) (lf 15369347237)) (node (lf 1581121) (lf 8264898036627138740254) (lf 1581121) (lf 1581121)) (node (lf 1810587) (lf 11141341222) (lf 1810587) (lf 1810587))) (node (node (lf 9887797112474035109892) (lf 3375425) (lf 129757942218856) (lf 9887797112474035109892)) (node (lf 1044936279962468488) (lf 918839888039215168) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 40136939708425) (lf 7527136365566029725736) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925283) (lf 118760544624710) (lf 1925283) (lf 1925283))) (node (node (lf 10182981044251920580612) (lf 3211625) (lf 118761215098928) (lf 10182981044251920580612)) (node (lf 1369129474381430828) (lf 7084261376612771282968) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 130305886822541) (lf 918829986730311726) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040943819) (lf 1153022668803866632) (lf 16040943819) (lf 16040943819))) (node (node (lf 119307280507017) (lf 734173611149213724) (lf 1071975472529522768) (lf 119307280507017)) (node (lf 3825655833) (lf 711654508266242076) (lf 3825655833) (lf 3825655833)) (node (lf 121510599237781) (lf 85221278351368) (lf 121510599237781) (lf 121510599237781)) (node (lf 7986798647) (lf 9076536752677232869390) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 10134560903) (lf 3473693) (lf 13153894448) (lf 10134560903)) (node (lf 127005338443943) (lf 864785697394393132) (lf 127005338443943) (lf 127005338443943)) (node (lf 581699) (lf 7895990176750040891422) (lf 581699) (lf 581699)) (node (lf 6510338135) (lf 2097307) (lf 6510338135) (lf 6510338135))) (node (node (lf 112711552835717) (lf 3293511) (lf 1153012775078117412) (lf 112711552835717)) (node (lf 26941055082509) (lf 918844286085726280) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912455614601) (lf 783720898397323308) (lf 114912455614601) (lf 114912455614601)) (node (lf 16443580645) (lf 1108013062084804712) (lf 16443580645) (lf 16443580645))) (node (node (lf 14295408773) (lf 3408249) (lf 7674737348549831868472) (lf 14295408773)) (node (lf 12685090965) (lf 6420241640352802766872) (lf 12685090965) (lf 12685090965)) (node (lf 100948774286038799349235726) (lf 7822320307239519846454) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1067481769849749676) (lf 1044953869933412360) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1302683) (lf 900827138327379996) (lf 1153051262549065832) (lf 1302683)) (node (lf 499763) (lf 7527046286976412385308) (lf 499763) (lf 499763)) (node (lf 65426781003799) (lf 85221546786828) (lf 65426781003799) (lf 65426781003799)) (node (lf 206716105719864) (lf 108861583835156) (lf 206716105719864) (lf 206716105719864))))) (node (node (node (node (lf 1138823) (lf 3162371) (lf 135249997512726) (lf 1138823)) (node (lf 10551960982613777399822) (lf 878296495940796446) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362575901) (lf 7527136358968959959068) (lf 4362575901) (lf 4362575901)) (node (lf 8191327264458147414166) (lf 118757658837006) (lf 8191327264458147414166) (lf 8191327264458147414166))) (node (node (lf 13490004103) (lf 3326247) (lf 114362363281476) (lf 13490004103)) (node (lf 31339370061861) (lf 864786790463569966) (lf 31339370061861) (lf 31339370061861)) (node (lf 117111747289221) (lf 7822338308443889827870) (lf 117111747289221) (lf 117111747289221)) (node (lf 141302345490641) (lf 1044926383417786406) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 783713206178758790) (lf 3473749) (lf 118758396264486) (lf 783713206178758790)) (node (lf 61026184060971) (lf 116553870327875) (lf 61026184060971) (lf 61026184060971)) (node (lf 5302231115) (lf 8265042159511796252716) (lf 5302231115) (lf 5302231115)) (node (lf 6912794663) (lf 107761266884616) (lf 6912794663) (lf 6912794663))) (node (node (lf 118208171548823) (lf 734172511369134104) (lf 8707800059272789360708) (lf 118208171548823)) (node (lf 93696104730989123407855654) (lf 819738700300075032) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1843409) (lf 954868679756595264) (lf 1843409) (lf 1843409)) (node (lf 15906709713) (lf 7305649320498383061004) (lf 15906709713) (lf 15906709713)))) (node (node (node (lf 2483134469) (lf 3211529) (lf 1044953870872936470) (lf 2483134469)) (node (lf 1351717) (lf 954849988058832926) (lf 1351717) (lf 1351717)) (node (lf 4228309023) (lf 1008892084881047580) (lf 4228309023) (lf 4228309023)) (node (lf 8265118743802991411352) (lf 1071941933398343700) (lf 8265118743802991411352) (lf 8265118743802991411352))) (node (node (lf 13624254603) (lf 3277107) (lf 14497218640) (lf 13624254603)) (node (lf 128104447402149) (lf 918841538581725238) (lf 128104447402149) (lf 128104447402149)) (node (lf 98531217821732469624815622) (lf 7084333443002902364200) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 106994141370981130044981282) (lf 1044936279022436408) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 10134659219) (lf 3408225) (lf 1153049059096592422) (lf 10134659219)) (node (lf 131404458746023) (lf 6715317487938654404632) (lf 131404458746023) (lf 131404458746023)) (node (lf 12249124497688531386380) (lf 7896026214343152943150) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 15638257833) (lf 972868788104249352) (lf 15638257833) (lf 15638257833))) (node (node (lf 7896026205551422750854) (lf 900827138058944536) (lf 9002947965552190685254) (lf 7896026205551422750854)) (node (lf 7010591510958326464662) (lf 954846689524039704) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 64327135158293) (lf 8265096220299510841420) (lf 64327135158293) (lf 64327135158293)) (node (lf 2007157) (lf 108861181181966) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1105927) (lf 3277077) (lf 135250937036836) (lf 1105927)) (node (lf 30239724216359) (lf 107213658636328) (lf 30239724216359) (lf 30239724216359)) (node (lf 1441187619047702584) (lf 7379472335485979164702) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1728715) (lf 13154607172) (lf 1728715) (lf 1728715))) (node (node (lf 11610988683) (lf 3506497) (lf 134156257230956) (lf 11610988683)) (node (lf 3154468875) (lf 105564055650368) (lf 3154468875) (lf 3154468875)) (node (lf 57729796874309) (lf 900812289685913640) (lf 57729796874309) (lf 57729796874309)) (node (lf 1876069) (lf 1098987171132375110) (lf 1876069) (lf 1876069))) (node (node (lf 10537312403) (lf 3195245) (lf 140751447654448) (lf 10537312403)) (node (lf 11289920813158002606098) (lf 7895918115857467949080) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 8707854109071898132620) (lf 954858784151945262) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1941613) (lf 8560172030501967134728) (lf 1941613) (lf 1941613))) (node (node (lf 119309428007061) (lf 774708756574732316) (lf 9003056057440805912656) (lf 119309428007061)) (node (lf 3825541145) (lf 6346436651858344083484) (lf 3825541145) (lf 3825541145)) (node (lf 134705007206597) (lf 936833943771676680) (lf 134705007206597) (lf 134705007206597)) (node (lf 135805995245751) (lf 118756785651726) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 11208351879) (lf 3408159) (lf 15570108464) (lf 11208351879)) (node (lf 127005875298439) (lf 900827139401121836) (lf 127005875298439) (lf 127005875298439)) (node (lf 1630403) (lf 7527091324072197799966) (lf 1630403) (lf 1630403)) (node (lf 6376054815) (lf 882795697320525860) (lf 6376054815) (lf 6376054815))) (node (node (lf 25840603750411) (lf 3391821) (lf 7305739405685070168100) (lf 25840603750411)) (node (lf 90673421238059478307651620) (lf 954873085252239432) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 119311039013061) (lf 7084369473998944649260) (lf 119311039013061) (lf 119311039013061)) (node (lf 15906676933) (lf 1108015261108060268) (lf 15906676933) (lf 15906676933))) (node (node (lf 47830836387863) (lf 3539321) (lf 972891881070002232) (lf 47830836387863)) (node (lf 16443187349) (lf 7527046284777389129752) (lf 16443187349) (lf 16443187349)) (node (lf 44535523156041) (lf 7896125297933001785398) (lf 44535523156041) (lf 44535523156041)) (node (lf 13503516619794991923246) (lf 1153049057083326472) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 33537050976269) (lf 85767142006812) (lf 33537050976269) (lf 33537050976269)) (node (lf 516123) (lf 8264916049926136627228) (lf 516123) (lf 516123)) (node (lf 12618104422856248672278) (lf 936833944040112140) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 25502253116) (lf 7305649324896429572116) (lf 25502253116) (lf 25502253116)))))) (node (node (node (node (node (lf 155653) (lf 17248936127) (lf 1062968269248233492) (lf 155653)) (node (lf 846763051944411276) (lf 963859940924637212) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1548459) (lf 783712102304301084) (lf 1548459) (lf 1548459)) (node (lf 135804250415315) (lf 1098963530625744908) (lf 135804250415315) (lf 135804250415315))) (node (node (lf 1122313) (lf 3178789) (lf 2097200) (lf 1122313)) (node (lf 8486322024707295297670) (lf 107213927071788) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 42336097181701) (lf 7379562407478526738462) (lf 42336097181701) (lf 42336097181701)) (node (lf 1827031) (lf 1062939682415673380) (lf 1827031) (lf 1827031))) (node (node (lf 43433863667727) (lf 3440975) (lf 972886382169604132) (lf 43433863667727)) (node (lf 130303739125901) (lf 112155421147203) (lf 130303739125901) (lf 130303739125901)) (node (lf 128106595131529) (lf 8264961094718503436332) (lf 128106595131529) (lf 128106595131529)) (node (lf 9003074085041038983332) (lf 6051171642093026263048) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 47830836371475) (lf 3416479) (lf 140751985377336) (lf 47830836371475)) (node (lf 1098981675520901284) (lf 6715398552731947221016) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 1513262256791076940) (lf 8265096208204882935862) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 16040911023) (lf 1153056753664835592) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 1335435) (lf 3260675) (lf 7305649325995941199894) (lf 1335435)) (node (lf 999903581552459918) (lf 864777994370547742) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1581245) (lf 7527172387765978988572) (lf 1581245) (lf 1581245)) (node (lf 123709622509781) (lf 698140415546802196) (lf 123709622509781) (lf 123709622509781))) (node (node (lf 92919001325701) (lf 3457325) (lf 134153572876356) (lf 92919001325701)) (node (lf 57727112224777) (lf 918841538044854318) (lf 57727112224777) (lf 57727112224777)) (node (lf 8412634141899923931268) (lf 1008893184392675358) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9445746397716005191888) (lf 101165472088112) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 9530605704) (lf 3473751) (lf 1153022670817132582) (lf 9530605704)) (node (lf 25841409253391) (lf 123151745400899) (lf 25841409253391) (lf 25841409253391)) (node (lf 15772246155) (lf 954857684640317484) (lf 15772246155) (lf 15772246155)) (node (lf 16577847527) (lf 129751499767816) (lf 16577847527) (lf 16577847527))) (node (node (lf 118208171532435) (lf 756694357796782104) (lf 1062968272469459012) (lf 118208171532435)) (node (lf 101717107957911) (lf 864774696573861912) (lf 101717107957911) (lf 101717107957911)) (node (lf 5839151123) (lf 8265105220901695832128) (lf 5839151123) (lf 5839151123)) (node (lf 140753462198480) (lf 1153035863212032012) (lf 140753462198480) (lf 140753462198480)))) (node (node (node (lf 9463472261) (lf 3178765) (lf 91270471270436) (lf 9463472261)) (node (lf 10773348923200854310916) (lf 1008913529518686238) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1581247) (lf 6715371534432717832222) (lf 1581247) (lf 1581247)) (node (lf 778323) (lf 882790749182656534) (lf 778323) (lf 778323))) (node (node (lf 1155085) (lf 3424567) (lf 135253889826896) (lf 1155085)) (node (lf 128105521160357) (lf 954870335600754742) (lf 128105521160357) (lf 128105521160357)) (node (lf 963880284776317062) (lf 7084369471799921393704) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1876131) (lf 118760410406980) (lf 1876131) (lf 1876131))) (node (node (lf 1220629) (lf 3539297) (lf 1071957873766367280) (lf 1220629)) (node (lf 1071961176664260750) (lf 7822122132363240767512) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 112713566560397) (lf 7822284274044454305838) (lf 112713566560397) (lf 112713566560397)) (node (lf 15638012073) (lf 936823494652854280) (lf 15638012073) (lf 15638012073))) (node (node (lf 31337759285257) (lf 954846689523949592) (lf 1071975471858434118) (lf 31337759285257)) (node (lf 9076653868811560468630) (lf 6198817663272125448220) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1531287650685190164) (lf 8265105231896812109908) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 958549) (lf 738668407435853838) (lf 958549) (lf 958549)))) (node (node (node (lf 1543626759) (lf 3277079) (lf 108862791794726) (lf 1543626759)) (node (lf 88858040197222780681601030) (lf 1008913530189774888) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1153027620231151800) (lf 8264916051025648255006) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15101305037) (lf 1769627) (lf 15101305037) (lf 15101305037))) (node (node (lf 11610988677) (lf 3227973) (lf 135256305746036) (lf 11610988677)) (node (lf 11745452171) (lf 963875879145439267) (lf 11745452171) (lf 11745452171)) (node (lf 12101424440460528091144) (lf 963862685006020648) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 7852630117) (lf 1062963871671484496) (lf 7852630117) (lf 7852630117))) (node (node (lf 117108525703317) (lf 3211631) (lf 140753058463792) (lf 117108525703317)) (node (lf 16308953267) (lf 7084306412609045069848) (lf 16308953267) (lf 16308953267)) (node (lf 61028331806791) (lf 7379562420672666271798) (lf 61028331806791) (lf 61028331806791)) (node (lf 7315497005) (lf 8560181037701221892104) (lf 7315497005) (lf 7315497005))) (node (node (lf 7969822186296669536392) (lf 819744752848519196) (lf 1153056758496673872) (lf 7969822186296669536392)) (node (lf 106115288719513) (lf 756690504540028956) (lf 106115288719513) (lf 106115288719513)) (node (lf 9003002018649834406036) (lf 140747891343368) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1112522164304265398) (lf 1044953870336065550) (lf 1112522164304265398) (lf 1112522164304265398))))) (node (node (node (node (lf 155659) (lf 140753998954686) (lf 91269531746326) (lf 155659)) (node (lf 8117414155484147122316) (lf 1008892084880957468) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564827) (lf 7084369465202851627036) (lf 1564827) (lf 1564827)) (node (lf 135804250415255) (lf 10403037198) (lf 135804250415255) (lf 135804250415255))) (node (node (lf 9740205143286557491204) (lf 3309861) (lf 14497022008) (lf 9740205143286557491204)) (node (lf 57727112241189) (lf 963864884029186092) (lf 57727112241189) (lf 57727112241189)) (node (lf 97926681115941660810297348) (lf 7896071241543333707806) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 193520556818512) (lf 140748495478820) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 9961593105864873598982) (lf 3211601) (lf 1044953871812460580) (lf 9961593105864873598982)) (node (lf 1062952877763674276) (lf 954875284275494988) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 128107668906121) (lf 7822284272944942678060) (lf 128107668906121) (lf 128107668906121)) (node (lf 7047274567) (lf 6124994647185017716744) (lf 7047274567) (lf 7047274567))) (node (node (lf 47832447049751) (lf 3539325) (lf 8560181070686570725444) (lf 47832447049751)) (node (lf 1098981675520786580) (lf 783709903281045528) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 14027432137) (lf 7822320312737077985344) (lf 14027432137) (lf 14027432137)) (node (lf 16040960233) (lf 9395634188) (lf 16040960233) (lf 16040960233)))) (node (node (node (lf 7158066364012550996100) (lf 3350935) (lf 7305658333195195957270) (lf 7158066364012550996100)) (node (lf 319523) (lf 918821190502735902) (lf 319523) (lf 319523)) (node (lf 1548445) (lf 8265042150715703230492) (lf 1548445) (lf 1548445)) (node (lf 123709622509721) (lf 85222083657748) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 110512261243017) (lf 3506479) (lf 14497136710) (lf 110512261243017)) (node (lf 57728185999369) (lf 963865988708352046) (lf 57728185999369) (lf 57728185999369)) (node (lf 47834058006599) (lf 6420241649148895789096) (lf 47834058006599) (lf 47834058006599)) (node (lf 1153045214564909264) (lf 14496784432) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 13959807112) (lf 3391835) (lf 8707800042780114944038) (lf 13959807112)) (node (lf 91277957943850287122169894) (lf 1008922877850550356) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 42336231399437) (lf 8265096202707324796972) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577781927) (lf 972867688592605192) (lf 16577781927) (lf 16577781927))) (node (node (lf 118209782210711) (lf 783709901133471768) (lf 1153049061109858372) (lf 118209782210711)) (node (lf 135802102669463) (lf 7527172385566955733016) (lf 135802102669463) (lf 135802102669463)) (node (lf 14295916691) (lf 1008916274136858696) (lf 14295916691) (lf 14295916691)) (node (lf 7986913395) (lf 82472901722126) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 10000375941) (lf 3326221) (lf 108862657576996) (lf 10000375941)) (node (lf 15369314469) (lf 878297596123529256) (lf 15369314469) (lf 15369314469)) (node (lf 12819226783) (lf 756691604051656734) (lf 12819226783) (lf 12819226783)) (node (lf 1827037) (lf 1071941933532561430) (lf 1827037) (lf 1827037))) (node (node (lf 42333143932933) (lf 3506491) (lf 16376332404) (lf 42333143932933)) (node (lf 1044936279962468516) (lf 900825489529700416) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1646665) (lf 7822239234749645635624) (lf 1646665) (lf 1646665)) (node (lf 1892515) (lf 1098986071620747332) (lf 1892515) (lf 1892515))) (node (node (lf 46731190542357) (lf 3309923) (lf 936857579513495600) (lf 46731190542357)) (node (lf 35737416622121) (lf 6346391613663047041048) (lf 35737416622121) (lf 35737416622121)) (node (lf 130306155323533) (lf 900815588220796974) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040960235) (lf 7674674271766769500168) (lf 16040960235) (lf 16040960235))) (node (node (lf 84122774184073) (lf 963853888912908312) (lf 1153049061244076102) (lf 84122774184073)) (node (lf 4362543159) (lf 7084261378811794538524) (lf 4362543159) (lf 4362543159)) (node (lf 117112149942421) (lf 10402988040) (lf 117112149942421) (lf 117112149942421)) (node (lf 2023543) (lf 8560027918612425900046) (lf 2023543) (lf 2023543)))) (node (node (node (lf 4764917767) (lf 3375389) (lf 135251071254566) (lf 4764917767)) (node (lf 88859811120685952352403462) (lf 819749693805658147) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 140750441906360) (lf 7527055295275178770462) (lf 140750441906360) (lf 140750441906360)) (node (lf 14832738461) (lf 16375832692) (lf 14832738461) (lf 14832738461))) (node (node (lf 13758734477) (lf 3162439) (lf 7305658340891777351716) (lf 13758734477)) (node (lf 1417261) (lf 1008911880586788928) (lf 1417261) (lf 1417261)) (node (lf 110514274869385) (lf 7084333445201925619756) (lf 110514274869385) (lf 110514274869385)) (node (lf 7852564517) (lf 130856380489838) (lf 7852564517) (lf 7852564517))) (node (node (lf 10537312389) (lf 3342703) (lf 8560172056890246201400) (lf 10537312389)) (node (lf 12013838485) (lf 7822176175558769311768) (lf 12013838485) (lf 12013838485)) (node (lf 43435743043599) (lf 7896071254737473241142) (lf 43435743043599) (lf 43435743043599)) (node (lf 15906676941) (lf 8560226073697495678984) (lf 15906676941) (lf 15906676941))) (node (node (lf 237595) (lf 864776894858919964) (lf 140753059381352) (lf 237595)) (node (lf 12416524441) (lf 6715389547731715719196) (lf 12416524441) (lf 12416524441)) (node (lf 1761367) (lf 10403020812) (lf 1761367) (lf 1761367)) (node (lf 7852597305) (lf 9932505108) (lf 7852597305) (lf 7852597305))))) (node (node (node (node (lf 1204357) (lf 2105537) (lf 114359276273686) (lf 1204357)) (node (lf 10551816850382935736334) (lf 774706000279396382) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 855787295240175770) (lf 7822239228152575868956) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 135804653068487) (lf 882790748645785614) (lf 135804653068487) (lf 135804653068487))) (node (node (lf 9740205152083657170948) (lf 3227943) (lf 135252279214136) (lf 9740205152083657170948)) (node (lf 31338833174537) (lf 819750800632234030) (lf 31338833174537) (lf 31338833174537)) (node (lf 125908377215173) (lf 7896107270340352737310) (lf 125908377215173) (lf 125908377215173)) (node (lf 23623114832) (lf 891803996086911014) (lf 23623114832) (lf 23623114832))) (node (node (lf 11745222791) (lf 3375445) (lf 1153049058962374692) (lf 11745222791)) (node (lf 1062952877763625100) (lf 1008918477656555596) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8560262142083443769480) (lf 900814488709169196) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7449927719) (lf 91268592222216) (lf 7449927719) (lf 7449927719))) (node (node (lf 118207768879251) (lf 109964249595939) (lf 1153030369411907652) (lf 118207768879251)) (node (lf 65424767508503) (lf 7084369463003828371480) (lf 65424767508503) (lf 65424767508503)) (node (lf 15101206729) (lf 7822338327135587500096) (lf 15101206729) (lf 15101206729)) (node (lf 16040927441) (lf 127552744914956) (lf 16040927441) (lf 16040927441)))) (node (node (node (lf 2483101701) (lf 3514795) (lf 1153029266813255702) (lf 2483101701)) (node (lf 1368227) (lf 86866653634590) (lf 1368227) (lf 1368227)) (node (lf 4362592303) (lf 8265060165114212745244) (lf 4362592303) (lf 4362592303)) (node (lf 119311307448473) (lf 118757658886164) (lf 119311307448473) (lf 119311307448473))) (node (node (lf 5033287691) (lf 3309873) (lf 134153707094086) (lf 5033287691)) (node (lf 89464347826477860678565896) (lf 864791188308672547) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 56630687883271) (lf 7527046293573482151976) (lf 56630687883271) (lf 56630687883271)) (node (lf 827427) (lf 135250333057072) (lf 827427) (lf 827427))) (node (node (lf 5570207763) (lf 3539291) (lf 1098997067475222566) (lf 5570207763)) (node (lf 131403384971431) (lf 6198808653873847435288) (lf 131403384971431) (lf 131403384971431)) (node (lf 59928820162573) (lf 7527091332868290822190) (lf 59928820162573) (lf 59928820162573)) (node (lf 7047028777) (lf 7231871349203642138632) (lf 7047028777) (lf 7047028777))) (node (node (lf 7896026205551489900690) (lf 819738699561877528) (lf 972891882009526342) (lf 7896026205551489900690)) (node (lf 105015642742935) (lf 7822338305145354944536) (lf 105015642742935) (lf 105015642742935)) (node (lf 1744981) (lf 963882476215320652) (lf 1744981) (lf 1744981)) (node (lf 16577880275) (lf 9529851918) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 13221666949) (lf 3326223) (lf 129753378816036) (lf 13221666949)) (node (lf 15369281669) (lf 918826693899681832) (lf 15369281669) (lf 15369281669)) (node (lf 35738356228145) (lf 6420241643651337650206) (lf 35738356228145) (lf 35738356228145)) (node (lf 1827027) (lf 1269808) (lf 1827027) (lf 1827027))) (node (node (lf 9887797121270128132100) (lf 3408193) (lf 130857453863016) (lf 9887797121270128132100)) (node (lf 1044936279962452104) (lf 918839882200670272) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 57729796874311) (lf 864783492666884136) (lf 57729796874311) (lf 57729796874311)) (node (lf 1990851) (lf 1044943975603830854) (lf 1990851) (lf 1990851))) (node (node (lf 86321931657363) (lf 3309929) (lf 1044949469739221040) (lf 86321931657363)) (node (lf 1466419) (lf 7526983234382605828120) (lf 1466419) (lf 1466419)) (node (lf 8707854109071898132676) (lf 7822338317239982850094) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040943787) (lf 7305793433487435923464) (lf 16040943787) (lf 16040943787))) (node (node (lf 119309428007063) (lf 711654507528044572) (lf 1098997070293794896) (lf 119309428007063)) (node (lf 35737953443865) (lf 7822131141761518780444) (lf 35737953443865) (lf 35737953443865)) (node (lf 134704738771141) (lf 828747552714588168) (lf 134704738771141) (lf 134704738771141)) (node (lf 7986667575) (lf 747675606690611214) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 11208302727) (lf 3490077) (lf 13288128560) (lf 11208302727)) (node (lf 100616656707719) (lf 864785690951942188) (lf 100616656707719) (lf 100616656707719)) (node (lf 614467) (lf 8264925058224903012382) (lf 614467) (lf 614467)) (node (lf 6510338127) (lf 747687708499165220) (lf 6510338127) (lf 6510338127))) (node (node (lf 112711552966797) (lf 3342663) (lf 118758262046756) (lf 112711552966797)) (node (lf 59926672416805) (lf 918844288233209928) (lf 59926672416805) (lf 59926672416805)) (node (lf 128107668906183) (lf 7822203208151649861676) (lf 128107668906183) (lf 128107668906183)) (node (lf 15638241477) (lf 140753058881640) (lf 15638241477) (lf 15638241477))) (node (node (lf 7822122132367603810436) (lf 3424633) (lf 972886383511781432) (lf 7822122132367603810436)) (node (lf 16443220153) (lf 6715389545532692463640) (lf 16443220153) (lf 16443220153)) (node (lf 100949364644900102929465358) (lf 7896107283534492270646) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1957999) (lf 1062968268442927112) (lf 1957999) (lf 1957999))) (node (node (lf 1269907) (lf 918820090991370268) (lf 1153056760107286632) (lf 1269907)) (node (lf 499739) (lf 774704903049543708) (lf 499739) (lf 499739)) (node (lf 65426780905495) (lf 828747552983023628) (lf 65426780905495) (lf 65426780905495)) (node (lf 206715971502136) (lf 14496727060) (lf 206715971502136) (lf 206715971502136))))) (node (node (node (node (lf 1204359) (lf 3187075) (lf 17181098006) (lf 1204359)) (node (lf 86441664369572064459407374) (lf 783715955963707422) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 532541) (lf 864776895597117468) (lf 532541) (lf 532541)) (node (lf 9076798002144061571222) (lf 1044920335231418382) (lf 9076798002144061571222) (lf 9076798002144061571222))) (node (node (lf 92919001325703) (lf 3375401) (lf 14497120324) (lf 92919001325703)) (node (lf 26940786647049) (lf 878307492130979886) (lf 26940786647049) (lf 26940786647049)) (node (lf 125907840311429) (lf 7896125284738862252062) (lf 125907840311429) (lf 125907840311429)) (node (lf 123709890961617) (lf 1062940781927301158) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 9597722761) (lf 3539285) (lf 1044926379994775590) (lf 9597722761)) (node (lf 34637904994343) (lf 116561319460942) (lf 34637904994343) (lf 34637904994343)) (node (lf 7181295691) (lf 918828887218683948) (lf 7181295691) (lf 7181295691)) (node (lf 16040927463) (lf 108860778528776) (lf 16040927463) (lf 16040927463))) (node (node (lf 100615582834823) (lf 702645109250031640) (lf 9002947964452679057476) (lf 100615582834823)) (node (lf 93696104730989123407855638) (lf 7822239225953552613400) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728595) (lf 963875879145553984) (lf 1728595) (lf 1728595)) (node (lf 17248919761) (lf 972867688861040652) (lf 17248919761) (lf 17248919761)))) (node (node (node (lf 4630618117) (lf 3227913) (lf 1062968269382451222) (lf 4630618117)) (node (lf 55528357437477) (lf 954870333990141982) (lf 55528357437477) (lf 55528357437477)) (node (lf 4228243487) (lf 8265096193911231774748) (lf 4228243487) (lf 4228243487)) (node (lf 1008925627905638552) (lf 10403102742) (lf 1008925627905638552) (lf 1008925627905638552))) (node (node (lf 11476787339) (lf 3309875) (lf 127557308317776) (lf 11476787339)) (node (lf 101716168335497) (lf 100060793167926) (lf 101716168335497) (lf 101716168335497)) (node (lf 98531217821735768159698950) (lf 7379481348182792060968) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1892581) (lf 1062950677531951160) (lf 1892581) (lf 1892581))) (node (node (lf 14161191059) (lf 3440993) (lf 891813885987192880) (lf 14161191059)) (node (lf 131403384938639) (lf 7084252369413516525592) (lf 131403384938639) (lf 131403384938639)) (node (lf 12249124496039062568972) (lf 8264961095818015064110) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 128108608430249) (lf 8560036922513145774088) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1253401) (lf 918823944382414872) (lf 9076734941847163109446) (lf 1253401)) (node (lf 9076653869361651925158) (lf 963853888912998424) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 64327135043605) (lf 8265105227498765598796) (lf 64327135043605) (lf 64327135043605)) (node (lf 958579) (lf 127552879132686) (lf 958579) (lf 958579)))) (node (node (node (lf 1006706695) (lf 3293461) (lf 17181212708) (lf 1006706695)) (node (lf 56628003282983) (lf 954855490918711336) (lf 56628003282983) (lf 56628003282983)) (node (lf 1441187619047702576) (lf 7527046288075924013086) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1728667) (lf 13288128539) (lf 1728667) (lf 1728667))) (node (node (lf 13758472331) (lf 3522881) (lf 135255768875116) (lf 13758472331)) (node (lf 90068884478223274941366282) (lf 105558351306816) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535120437257) (lf 7822320299542938452008) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315726437) (lf 1107994370387132486) (lf 7315726437) (lf 7315726437))) (node (node (lf 117108525670547) (lf 3244397) (lf 127557845188656) (lf 117108525670547)) (node (lf 1499315) (lf 8264852997332330070040) (lf 1499315) (lf 1499315)) (node (lf 8707854107422429315212) (lf 963865983540903982) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7315742797) (lf 8707745983091911983112) (lf 7315742797) (lf 7315742797))) (node (node (lf 119309428007049) (lf 774704902311346204) (lf 9076843033735778336848) (lf 119309428007049)) (node (lf 12953526455) (lf 6420223628153316507676) (lf 12953526455) (lf 12953526455)) (node (lf 121510330671253) (lf 1044920334828765192) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577781975) (lf 7674674275065304383502) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 13355835527) (lf 3440927) (lf 15838576688) (lf 13355835527)) (node (lf 6715398561535624495238) (lf 918828887084204067) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1663171) (lf 819741998834958366) (lf 1663171) (lf 1663171)) (node (lf 6375989279) (lf 891802890870751259) (lf 6375989279) (lf 6375989279))) (node (node (lf 43432789794827) (lf 3457357) (lf 7305793448880598712356) (lf 43432789794827)) (node (lf 90673421238059478307651596) (lf 963880284506996808) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 128107132035269) (lf 7527091331768779194412) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906676901) (lf 140753327317100) (lf 15906676901) (lf 15906676901))) (node (node (lf 30238247673863) (lf 3187075) (lf 8560226100085774745656) (lf 30238247673863)) (node (lf 12684927125) (lf 774702704026288152) (lf 12684927125) (lf 12684927125)) (node (lf 53331750412365) (lf 8265060179407863906358) (lf 53331750412365) (lf 53331750412365)) (node (lf 1648378493358686254) (lf 8781713103371979554824) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 10478020865789331144716) (lf 107212853329948) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 417835) (lf 6715398554930970476572) (lf 417835) (lf 417835)) (node (lf 12618104419007622332438) (lf 118757658820620) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 208914994790460) (lf 1153029266679037972) (lf 208914994790460) (lf 208914994790460)))))) (node (node (node (node (node (lf 286725) (lf 16577847487) (lf 8707908119275567382548) (lf 286725)) (node (lf 990878240020267148) (lf 963856087936163868) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1548443) (lf 7822203199355556839452) (lf 1548443) (lf 1548443)) (node (lf 122610110881991) (lf 1107970729880502284) (lf 122610110881991) (lf 122610110881991))) (node (node (lf 22541666164743) (lf 3195173) (lf 107764488110136) (lf 22541666164743)) (node (lf 1384489) (lf 954857689941966892) (lf 1384489) (lf 1384489)) (node (lf 46734412128261) (lf 7527136360068471586846) (lf 46734412128261) (lf 46734412128261)) (node (lf 14967038111) (lf 1071946881670430756) (lf 14967038111) (lf 14967038111))) (node (node (lf 9961448981879698046982) (lf 3457359) (lf 8560181053094384680996) (lf 9961448981879698046982)) (node (lf 130304812884133) (lf 112163272900684) (lf 130304812884133) (lf 130304812884133)) (node (lf 128107668971721) (lf 7379562415175108132908) (lf 128107668971721) (lf 128107668971721)) (node (lf 1892455) (lf 6124958618387998687240) (lf 1892455) (lf 1892455))) (node (node (lf 47832446984211) (lf 3441021) (lf 9003074058645175894072) (lf 47832446984211)) (node (lf 1098981675520901268) (lf 7084333434206809341976) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 1513262256791076936) (lf 8265105215404137693238) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 1958063) (lf 6051171644292049518604) (lf 1958063) (lf 1958063)))) (node (node (node (lf 1597579) (lf 3293443) (lf 972867689532129302) (lf 1597579)) (node (lf 8191210140077751713934) (lf 878307491057238046) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953559213) (lf 900805692616146972) (lf 12953559213) (lf 12953559213)) (node (lf 119311441764553) (lf 9932333076) (lf 119311441764553) (lf 119311441764553))) (node (node (lf 11342651529) (lf 3506477) (lf 135253084520516) (lf 11342651529)) (node (lf 31339370061833) (lf 95668451000366) (lf 31339370061833) (lf 31339370061833)) (node (lf 8412670170696942895236) (lf 7896161313535881281566) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1013431976714764496) (lf 107762541953072) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 114358739894408) (lf 3490135) (lf 972885282792177702) (lf 114358739894408)) (node (lf 34637770711055) (lf 123158389325902) (lf 34637770711055) (lf 34637770711055)) (node (lf 1053954476615417994) (lf 963864884029276204) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16040911047) (lf 135249057988616) (lf 16040911047) (lf 16040911047))) (node (node (lf 118209782145171) (lf 774702701744513048) (lf 1071975471724216388) (lf 118209782145171)) (node (lf 105015777091751) (lf 7822284261949826400280) (lf 105015777091751) (lf 105015777091751)) (node (lf 102158438002440724053245970) (lf 918844280381472840) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 140753462165712) (lf 1062968268711362572) (lf 140753462165712) (lf 140753462165712)))) (node (node (node (lf 10000343173) (lf 3195149) (lf 11006246948) (lf 10000343173)) (node (lf 11611218085) (lf 774711505823563816) (lf 11611218085) (lf 11611218085)) (node (lf 12819292335) (lf 7084306415907579953182) (lf 12819292335) (lf 12819292335)) (node (lf 778267) (lf 891797948437413910) (lf 778267) (lf 778267))) (node (node (lf 24740957888523) (lf 3506487) (lf 17181573200) (lf 24740957888523)) (node (lf 128104447385737) (lf 1008906378532012067) (lf 128104447385737) (lf 128104447385737)) (node (lf 1035937878814244998) (lf 7379517376979811090472) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1925351) (lf 1044942876092203076) (lf 1925351) (lf 1925351))) (node (node (lf 15944596496403) (lf 3162467) (lf 140749836845104) (lf 15944596496403)) (node (lf 1071961176664227982) (lf 7895909108658213191704) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 121510062301381) (lf 7896071250339426730030) (lf 121510062301381) (lf 121510062301381)) (node (lf 1049465172316979368) (lf 118756382998536) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1261038683667218452) (lf 954870333587488792) (lf 140751985492038) (lf 1261038683667218452)) (node (lf 1515577) (lf 6346391615862070296604) (lf 1515577) (lf 1515577)) (node (lf 119311307530437) (lf 698134917183275016) (lf 119311307530437) (lf 119311307530437)) (node (lf 16443662549) (lf 6789140487533087719438) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 2617368583) (lf 3408153) (lf 114360350015526) (lf 2617368583)) (node (lf 88859811120685952419553314) (lf 783720896249823267) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1153027620231151800) (lf 6715398556030482104350) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15101304989) (lf 15570526312) (lf 15101304989) (lf 15101304989))) (node (node (lf 13758472325) (lf 3260741) (lf 17181868148) (lf 13758472325)) (node (lf 15772016811) (lf 963875884313002048) (lf 15772016811) (lf 15772016811)) (node (lf 114912455614661) (lf 1008898681950814248) (lf 114912455614661) (lf 114912455614661)) (node (lf 7315693637) (lf 1071971070926241872) (lf 7315693637) (lf 7315693637))) (node (node (lf 10268876933) (lf 3244399) (lf 7305793459875714990136) (lf 10268876933)) (node (lf 12416606373) (lf 7379454317788934766616) (lf 12416606373) (lf 12416606373)) (node (lf 44535523106831) (lf 7527136373262611120182) (lf 44535523106831) (lf 44535523106831)) (node (lf 13429720636300764741676) (lf 8707754990291166740488) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 972878684850667656) (lf 819740898585133084) (lf 1062977069904658536) (lf 972878684850667656)) (node (lf 101717107875993) (lf 7822176177757792567324) (lf 101717107875993) (lf 101717107875993)) (node (lf 9002984002601856041108) (lf 698136016963354636) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7986913385) (lf 1062968268845580302) (lf 7986913385) (lf 7986913385))))) (node (node (node (node (lf 77978150488493595035746308) (lf 140753462083774) (lf 10066722838) (lf 77978150488493595035746308)) (node (lf 1302559) (lf 1008913529384468508) (lf 1302559) (lf 1302559)) (node (lf 1466539) (lf 7379517370382741323804) (lf 1466539) (lf 1466539)) (node (lf 135804116164807) (lf 738675560569667598) (lf 135804116164807) (lf 135804116164807))) (node (node (lf 9740205152082650513412) (lf 3326245) (lf 127555697705016) (lf 9740205152082650513412)) (node (lf 31339370061863) (lf 1008900885470511148) (lf 31339370061863) (lf 31339370061863)) (node (lf 97926681115943859833552900) (lf 8265006123018195828766) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 193520556818512) (lf 91269867372582) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 10671480971) (lf 3244369) (lf 1062968270321975332) (lf 10671480971)) (node (lf 1062944631225090188) (lf 963882476215304259) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8560262142083443769540) (lf 7896071249239915102252) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7047274535) (lf 7305586267904576503816) (lf 7047274535) (lf 7047274535))) (node (node (lf 84023517546404981246148614) (lf 3383707) (lf 8781541999571487998020) (lf 84023517546404981246148614)) (node (lf 1499191) (lf 7822203197156533583896) (lf 1499191) (lf 1499191)) (node (lf 15101206733) (lf 7896107289032050409536) (lf 15101206733) (lf 15101206733)) (node (lf 17248936173) (lf 101164465455116) (lf 17248936173) (lf 17248936173)))) (node (node (node (lf 1089541) (lf 3416479) (lf 1153012774138593302) (lf 1089541)) (node (lf 352291) (lf 918823944785068062) (lf 352291) (lf 352291)) (node (lf 12684992669) (lf 918820091125661724) (lf 12684992669) (lf 12684992669)) (node (lf 119311441666201) (lf 882790749048438804) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 7379454317793297612932) (lf 3178801) (lf 127556637229126) (lf 7379454317793297612932)) (node (lf 89464347826477860678582308) (lf 1008901984982138926) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 43435608825863) (lf 6715389554328785485864) (lf 43435608825863) (lf 43435608825863)) (node (lf 1153045214430691536) (lf 127553751547952) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 13959790728) (lf 3440987) (lf 1153035864956862502) (lf 13959790728)) (node (lf 91277957943850287122169870) (lf 1008923970718318659) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 59928551710733) (lf 8265105209906579554348) (lf 59928551710733) (lf 59928551710733)) (node (lf 15503777959) (lf 8707601867903835865096) (lf 15503777959) (lf 15503777959))) (node (node (lf 118209782145159) (lf 783715955561054232) (lf 1153051260133146692) (lf 118209782145159)) (node (lf 100617327796375) (lf 900803493592891416) (lf 100617327796375) (lf 100617327796375)) (node (lf 16309215443) (lf 8265096218100487585864) (lf 16309215443) (lf 16309215443)) (node (lf 7852679251) (lf 6051207674188580175886) (lf 7852679251) (lf 7852679251)))) (node (node (node (lf 11074117765) (lf 3162383) (lf 114360215797796) (lf 11074117765)) (node (lf 125905424130181) (lf 878301994170105896) (lf 125905424130181) (lf 125905424130181)) (node (lf 1564847) (lf 7822176178857304195102) (lf 1564847) (lf 1564847)) (node (lf 1810643) (lf 1098963531296833558) (lf 1810643) (lf 1810643))) (node (node (lf 42334217805837) (lf 3522875) (lf 16510550134) (lf 42334217805837)) (node (lf 1044928033423917192) (lf 900827140743299136) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 44535120453701) (lf 7896026211044618059816) (lf 44535120453701) (lf 44535120453701)) (node (lf 1990891) (lf 140750642962500) (lf 1990891) (lf 1990891))) (node (node (lf 46730922074117) (lf 3342691) (lf 118760543928368) (lf 46730922074117)) (node (lf 35737416605737) (lf 6420178589958019465240) (lf 35737416605737) (lf 35737416605737)) (node (lf 130306960629957) (lf 7822320302841473335342) (lf 130306960629957) (lf 130306960629957)) (node (lf 15906726091) (lf 972878683709046792) (lf 15906726091) (lf 15906726091))) (node (node (lf 101715094462613) (lf 1008889885857701912) (lf 1044953874765250640) (lf 101715094462613)) (node (lf 31339772715033) (lf 7379409283991684235292) (lf 31339772715033) (lf 31339772715033)) (node (lf 121510599237829) (lf 738675560167014408) (lf 121510599237829) (lf 121510599237829)) (node (lf 7986896951) (lf 8781388847497343172622) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 4765048839) (lf 3391773) (lf 17181229094) (lf 4765048839)) (node (lf 100617059377319) (lf 819749701120606252) (lf 100617059377319) (lf 100617059377319)) (node (lf 1597507) (lf 783713201815928862) (lf 1597507) (lf 1597507)) (node (lf 1008927826794610844) (lf 16509747227) (lf 1008927826794610844) (lf 1008927826794610844))) (node (node (lf 95118293049477) (lf 3211591) (lf 972868789983297572) (lf 95118293049477)) (node (lf 59926672416811) (lf 1008911876090257472) (lf 59926672416811) (lf 59926672416811)) (node (lf 119311039013063) (lf 7379481350381815316524) (lf 119311039013063) (lf 119311039013063)) (node (lf 6778560549) (lf 1062977065811017832) (lf 6778560549) (lf 6778560549))) (node (node (lf 117108525670533) (lf 3482023) (lf 9076680890955053170744) (lf 117108525670533)) (node (lf 16443138213) (lf 7895963151853741735960) (lf 16443138213) (lf 16443138213)) (node (lf 61028197523471) (lf 8265006136212335362102) (lf 61028197523471) (lf 61028197523471)) (node (lf 15906676909) (lf 8707800026287440527368) (lf 15906676909) (lf 15906676909))) (node (node (lf 253979) (lf 878307490923020316) (lf 140753327816812) (lf 253979)) (node (lf 864792845495894168) (lf 7084324429206577840156) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 65426781003847) (lf 738675560435449868) (lf 65426781003847) (lf 65426781003847)) (node (lf 206716105818216) (lf 101165002326036) (lf 206716105818216) (lf 206716105818216))))) (node (node (node (node (lf 1335429) (lf 17248821441) (lf 14496743446) (lf 1335429)) (node (lf 10551960965571011592206) (lf 774708756708950046) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1548349) (lf 8264961085922410414108) (lf 1548349) (lf 1548349)) (node (lf 135804116066455) (lf 891797947900542990) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 10268778631) (lf 3260711) (lf 17181376568) (lf 10268778631)) (node (lf 57728185999399) (lf 864786790262095907) (lf 57728185999399) (lf 57728185999399)) (node (lf 117111478853765) (lf 8265042151815214858270) (lf 117111478853765) (lf 117111478853765)) (node (lf 123710025179345) (lf 936839992360697894) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 11745353871) (lf 3391829) (lf 828753594659766310) (lf 11745353871)) (node (lf 1433647) (lf 1008918473160097859) (lf 1433647) (lf 1433647)) (node (lf 8560262142083443753096) (lf 7822320301741961707564) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7986798663) (lf 9127198728) (lf 7986798663) (lf 7986798663))) (node (node (lf 87421443301511) (lf 112163272884259) (lf 972891881875308612) (lf 87421443301511)) (node (lf 65424633159703) (lf 7379517368183718068248) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101206729) (lf 7896125303430559924288) (lf 15101206729) (lf 15101206729)) (node (lf 17248936145) (lf 129751768203276) (lf 17248936145) (lf 17248936145)))) (node (node (node (lf 4630585349) (lf 3547567) (lf 8707800033984021921814) (lf 4630585349)) (node (lf 1400995) (lf 107212987547678) (lf 1400995) (lf 1400995)) (node (lf 4362592287) (lf 954848888547295260) (lf 4362592287) (lf 4362592287)) (node (lf 123709622395033) (lf 1044920335634071572) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 9597722763) (lf 3326257) (lf 135253218738246) (lf 9597722763)) (node (lf 101716168335525) (lf 864791194952532022) (lf 101716168335525) (lf 101716168335525)) (node (lf 98530627489893313900199942) (lf 774711500119310376) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 876647) (lf 882806692436803640) (lf 876647) (lf 876647))) (node (node (lf 3422740499) (lf 3318163) (lf 140751985229862) (lf 3422740499)) (node (lf 131403384971407) (lf 6346382606463792283672) (lf 131403384971407) (lf 131403384971407)) (node (lf 59928551661581) (lf 819750794927980590) (lf 59928551661581) (lf 59928551661581)) (node (lf 13282128667113555558440) (lf 7305658325498614562824) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 7896026202252887867526) (lf 864774695835664408) (lf 8560226107782356140102) (lf 7896026202252887867526)) (node (lf 135802505322663) (lf 7896125281440327368728) (lf 135802505322663) (lf 135802505322663)) (node (lf 64327135158341) (lf 1008918473160114252) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577880243) (lf 101164599672846) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 13221798021) (lf 3178773) (lf 130852890460196) (lf 13221798021)) (node (lf 8412490009117514285188) (lf 918841537642201128) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 11806208975238779568176) (lf 6715389548831227346974) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1827019) (lf 12349300792) (lf 1827019) (lf 1827019))) (node (node (lf 9887797121271134789636) (lf 3440961) (lf 135255500439656) (lf 9887797121271134789636)) (node (lf 1400875) (lf 918841539252813888) (lf 1400875) (lf 1400875)) (node (lf 44535120453641) (lf 8265006128515753967656) (lf 44535120453641) (lf 44535120453641)) (node (lf 1990819) (lf 1062958374113345606) (lf 1990819) (lf 1990819))) (node (node (lf 10268876947) (lf 3342697) (lf 1098992666072973360) (lf 10268876947)) (node (lf 3691405331) (lf 711652309242986520) (lf 3691405331) (lf 3691405331)) (node (lf 8117504253868195217548) (lf 7896125293534955274286) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15772246187) (lf 7674728314962298044424) (lf 15772246187) (lf 15772246187))) (node (node (lf 101715094446217) (lf 878288799225069596) (lf 140751985573968) (lf 101715094446217)) (node (lf 4362543145) (lf 7895918118056491204636) (lf 4362543145) (lf 4362543145)) (node (lf 119311307415701) (lf 882790748243132424) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577880279) (lf 828740400520232974) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 13355786375) (lf 3522845) (lf 13959299120) (lf 13355786375)) (node (lf 100617059360903) (lf 878307491996762156) (lf 100617059360903) (lf 100617059360903)) (node (lf 680003) (lf 7084369466302363254814) (lf 680003) (lf 680003)) (node (lf 6510338079) (lf 90170355744804) (lf 6510338079) (lf 6510338079))) (node (node (lf 7527046286980775231620) (lf 3457353) (lf 1044925280483147812) (lf 7527046286980775231620)) (node (lf 59926672416781) (lf 109962102161480) (lf 59926672416781) (lf 59926672416781)) (node (lf 119310502125705) (lf 7895990184446622285868) (lf 119310502125705) (lf 119310502125705)) (node (lf 15638241445) (lf 1071986464089030764) (lf 15638241445) (lf 15638241445))) (node (node (lf 1237015) (lf 3449251) (lf 8560181064089500958776) (lf 1237015)) (node (lf 12416491669) (lf 7084324427007554584600) (lf 12416491669) (lf 12416491669)) (node (lf 100949364644899552838074382) (lf 8265042165009354391606) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 61029808201775) (lf 140751984984072) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 1269899) (lf 918841536836894748) (lf 1269899) (lf 1269899)) (node (lf 516147) (lf 7822194192156302082076) (lf 516147) (lf 516147)) (node (lf 12618104422856248672326) (lf 882790748511567884) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 25502318700) (lf 129752305074196) (lf 25502318700) (lf 25502318700))))) (node (node (node (node (lf 1335431) (lf 3195139) (lf 6125057705276382412822) (lf 1335431)) (node (lf 855771350710796430) (lf 878301993499017246) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4094009373) (lf 7822284264148849655836) (lf 4094009373) (lf 4094009373)) (node (lf 9076770979996205891734) (lf 1062934733740933134) (lf 9076770979996205891734) (lf 9076770979996205891734))) (node (node (lf 10268778629) (lf 3457321) (lf 127556503011396) (lf 10268778629)) (node (lf 57727649128485) (lf 900815593925050414) (lf 57727649128485) (lf 57727649128485)) (node (lf 125908377182341) (lf 8265060166213724373022) (lf 125908377182341) (lf 125908377182341)) (node (lf 141302345474265) (lf 1071947981182058534) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 14026924173) (lf 3359063) (lf 140748628820006) (lf 14026924173)) (node (lf 26941189316623) (lf 117658683621454) (lf 26941189316623) (lf 26941189316623)) (node (lf 5302214667) (lf 7822338316140471222316) (lf 5302214667) (lf 5302214667)) (node (lf 16577798375) (lf 114358336749576) (lf 16577798375) (lf 16577798375))) (node (node (lf 118207768879239) (lf 878287699444989976) (lf 9076734940747651481668) (lf 118207768879239)) (node (lf 93696104703966975552176150) (lf 8264961083723387158552) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 5839167571) (lf 1008911876090347584) (lf 5839167571) (lf 5839167571)) (node (lf 17248886993) (lf 118756651433996) (lf 17248886993) (lf 17248886993)))) (node (node (node (lf 2483200005) (lf 3260681) (lf 140751985098774) (lf 2483200005)) (node (lf 10773096719422698307588) (lf 963857187447791646) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 12953575607) (lf 8265105201110486532124) (lf 12953575607) (lf 12953575607)) (node (lf 977398781112287384) (lf 738675561106538518) (lf 977398781112287384) (lf 977398781112287384))) (node (node (lf 13624270987) (lf 3326259) (lf 129756331606096) (lf 13624270987)) (node (lf 128105521160359) (lf 107214598160438) (lf 128105521160359) (lf 128105521160359)) (node (lf 118210990497927) (lf 7527055300772736909352) (lf 118210990497927) (lf 118210990497927)) (node (lf 1925349) (lf 1071957876786708536) (lf 1925349) (lf 1925349))) (node (node (lf 12013723795) (lf 3473761) (lf 936849882931986480) (lf 12013723795)) (node (lf 855780147877691534) (lf 7379400274593406222360) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12249124497688531337228) (lf 7379562416274619760686) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 15638241481) (lf 8707610875103090622472) (lf 15638241481) (lf 15638241481))) (node (node (lf 13745439023113) (lf 918841536568459288) (lf 1153035867104346182) (lf 13745439023113)) (node (lf 9076653869361651925142) (lf 1008889885857792024) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1531287650685304900) (lf 963886874261880910) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 7852679253) (lf 130851414065166) (lf 7852679253) (lf 7852679253)))) (node (node (node (lf 1543577607) (lf 3326229) (lf 11140464678) (lf 1543577607)) (node (lf 56627600613383) (lf 1008898681950502947) (lf 56627600613383) (lf 56627600613383)) (node (lf 1441187619047669808) (lf 774706002561171486) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1663131) (lf 13288824902) (lf 1663131) (lf 1663131))) (node (node (lf 95118293049483) (lf 3547567) (lf 17181802604) (lf 95118293049483)) (node (lf 11745468587) (lf 107215269249088) (lf 11745468587) (lf 11745468587)) (node (lf 57729259970569) (lf 7896107275837910876200) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852597349) (lf 140750777180230) (lf 7852597349) (lf 7852597349))) (node (node (lf 14295408787) (lf 3309933) (lf 129756868476976) (lf 14295408787)) (node (lf 1466515) (lf 6346436649659320827928) (lf 1466515) (lf 1466515)) (node (lf 8707854109071898083468) (lf 1008901980485697582) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7315742765) (lf 1153029265873731592) (lf 7315742765) (lf 7315742765))) (node (node (lf 828746454143238280) (lf 878296495806578716) (lf 1153049061915164752) (lf 828746454143238280)) (node (lf 12416639145) (lf 6715371533333206204444) (lf 12416639145) (lf 12416639145)) (node (lf 134704470204565) (lf 1062934733338279944) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577781943) (lf 972878684111699982) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 11208417415) (lf 3473695) (lf 15972810800) (lf 11208417415)) (node (lf 8486322024707362447522) (lf 918828892922937388) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1728707) (lf 7822239229252087496734) (lf 1728707) (lf 1728707)) (node (lf 15101321431) (lf 891802896575283236) (lf 15101321431) (lf 15101321431))) (node (node (lf 43433863536651) (lf 3490125) (lf 972885282657959972) (lf 43433863536651)) (node (lf 90673421238057828838834188) (lf 1008916280780783688) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 114912455598217) (lf 819749695416352812) (lf 114912455598217) (lf 114912455598217)) (node (lf 16443547845) (lf 1099009161364930670) (lf 16443547845) (lf 16443547845))) (node (node (lf 47830433718279) (lf 3219847) (lf 1153035866164822072) (lf 47830433718279)) (node (lf 16443220133) (lf 7822194189957278826520) (lf 16443220133) (lf 16443220133)) (node (lf 53331750412361) (lf 954863182198456374) (lf 53331750412361) (lf 53331750412361)) (node (lf 1958123) (lf 9003074032256896827400) (lf 1958123) (lf 1958123))) (node (node (lf 1279055281468424212) (lf 954852741669879836) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 11584834534455200006170) (lf 7084333436405832597532) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 12618104422856248573974) (lf 1044920335097200652) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 17249001711) (lf 1153030366190682132) (lf 17249001711) (lf 17249001711)))))))
set_option maxRecDepth 524288 in
private def p41271 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc7c1345377862e046a9b4c8f326d209a29bac04d25ad4dce4a88736a6e311449b7c68904454db600880210dfe17542534957908623444ab8736a6d749744775369926e22629b3d2e712a14d961908268a5b71b3c3e5462188f613b496d461f8c3e1954310528381064a0a9b1c62926c316a430e535f8dfe175497a521188f248429a7c397269d4d760488841926e21029adc1d300e602ba1e1c72b00ee13221e0c3c108120f0a9acc6f30e8d4b6611592d8a69f08b49a75357912a214e4b88852a6ab182c2645353802a00440d85351802206ca9a7c70f00d609aa261c47b09854d36116813103820e4c135818f112e4d2e4b48864a69301f4263438d849605cc1c4c38d08060e229a3c663268b19fc353525b8106496a9a1c19b0d0e18729a0c1650cd6179299fc60909854cf63268ff5889620320dcd08d038a3fd20dac1b9003a06d2789cf13267a414c150908ea67b0a9415690489e273c8c78c82a31e254cee21b867725914ce633186310d4d4cde0709216a66b0bf4999c989114b25bc452533185b20cba2e6c5cd0cc10a16224844d05094cbe22383baa65b04ec0d9532b90261ab2994c8d112ad0906115803b05f20902993c171070d4c963a68772a6472054234522b83e648ac330531f82ba4c7a990c72d05091abe23c86630cca12a2356c6af0c9a1ab2467c3ff11be233a462c97711894c7e3358460841707c410551578b561ee28aad15722a94c7611b82e100594bf603192fca637007c36c53198e3612e623984b8a62f11cc03784baa62b0d7420a531380aa05d2988c2350e521b62987c26b261b237441c530b857a1ca403a8280a613023c443c887260f25fc41d48b392e222ca2e3c5c70cc14c1639b8269260723744a8530192fa22ba97fd2e712154bf623984b925f7023c476c8ed12fa20e297cc5bf25ef261c48cc977123145663f39082a2af455c3f39158a5eb11e428192db8096129a920c42725b64902979c3d307b23592978c3d32129260e21a8458905f260c41792ef92761a42976c43508b54bae20d845a92eb261c3f88831906225d2245c47109154ba644292e792fa23b2972d2e525ce41a41449052a5cf0a7c1499044a5cb411c83d828d20bd4b8e329865f0aad4b861158240a5bf11c437084db0915035e06b92dd9092222296dc37906154b66371803f04854b5e09d8174a5ab1a24228880ea427112490952c9a5921a42969c6850fc22032968c1ef087605e410c52cf83de10f4082821aa56310d495852cd88421d943fd52cb8d264b2622e92c79282250c46d422383e6088a962c681102e4b0e222880e88db17ec069d25310f9001600680050a66034a235c46d080211aa410c0550945207e0078821103d4b063a9852689970204265486992ee21a2265c47b0c2e1cac26552bf889e204295ec6f509414aee11a83a9057e0a0a95cc6e30481223e23d888e90bb112c4054829905221722edc6090991172e2e585db0cc14ade3d883ad0fc94ad6334855aa5670d741de52b1883a1172957c0230365131623d84c4a55b11e4119805700594aae2d48660a55313ac92a52a78df6153c25452a585be0c2a42cc97f10b1258e4be8962a547388433052a18e06015c25248e9926e23a294fc97f110d4a763d887e4898b182c27784c4a53713c492ac721252d223e30584ef099120b6416888e90bf20b442f40c383ee030a43cd25510f14a6623d84c4a52f11ec26352958e4e4a4e3978340a50711ec9415291880a0d12947c6770cfa34a2946c023037549e693c8878a51715cc944c83310fd4a1e1428729250b1cb440852838e5e131a940c72d050549fe11a8284a4fb04ec0d8527b8cea15cc480c693120249e64c78938a4ef05bc0ae802ca4eb05640b4802ca4e70b7c1a242098cd60822938c6690bc549be23d84caa4db11ec39784caa4a307c4928526b846a1cbc1425269885211a2933c5a90bd14996472884992e22122927c1f1249d498e4c7890091cf239c42dc96910b525764b8895ca4c31ec43e5525f8cca155a92ec97f11c5496e39782828017002c00086e70ece122c4ae897111c9247e4c7891e920f21bc49d48339066241a451c98511454966905893aa4af247c92ac98f1301249e4a18926a4a720c449148c7924e250c46352518cda493e214820aa49b23a449b888ca497109c91c48758cda21d2924c8e312fe254a923c2df0681491641a898aa48703143ad9238a483109c231523f87d6480291ec0f1041548ee11b8239082948e616f8310a46f1f9c8645235a436116a919c8d510df26144375231a4361162917c247245b10ac185522b8282088a914c47d08fe1982913c59f0b8548962cf85faa4470f448465221828a1eec2f2521f86ba487616f842b082907fe0f681fea437482c46a5219885a058c2305217885a082a699c435086634ca90ac16b03d1484e0f981990445484637f84a6928f221446ec97d112120de41b88dc903b20744a386ba915725bc45548a9931e22a2907c13b005908960f98224a41b16a42f2520b930a260a904c8d3240f263c43c488192862202902c0c50621480e1f49201884a118a8ffc42b061921d60f880f5085e082a41ac83510e908260f88165041147f636786c703e6088c0cd81990fc911860f8820888bf11841f8845ea3f707b420d81fea3f307bc33b8437043147de3ac84130cc1) (q (ReplayFast.packedGroup 6 0x4bfc2c3523d80e6413c94c923d20a24d6c4a1c2c1050e413c7d8904d208e04ac82280690ace0c7c38d93c704d2133c44a904b27724e4482a894320ae1e4c82e53f3851e411a9e3c28705824e9291ec07325324f1c82881d324794f7629992dea47b3ec4826856724794f1e03993bda5324d5a880c4d5099e44029d2cfb1209a4114823806926f31c6c18f889b91364c629b4c6fb094948f67d89053209a01a4386923ca6af414c26a904ca61f03640165305a7f61c6c18f889aa5731a0c1124fcf8ace15947e7528782164d5c134489b91ea226c13452418e520a0287fd105099e43fa91ec4b911e2243c90bc5870d1619024c7c85b001d261639784c892ff1c84264497d80e24a5a086c067021925c614a930e92df1104920496983e2485a4a7c70f2609253636e93dc92971c4c9b449438e264ef24a0c235250d24de23c93f2926b01749e3493380c24de235ac06b0d6924c603793a4925f08ac95c421583de085210dc1ef0435237e336923c848b08ac122423f845608fa121c22b048508060f6820083fb07b40fe448988e21222247c471091d08760f7821c843307bc10c421783de085a132c22d04c912ee23984ba84d308b41344267845a099a25bc473096d12f623984bc9107237c441487791be21da435c8df10d5232e4a188ca91ff250c4a048d1928623fa450c8d1114120ae468882a916f234445b484d91a22132421c8d11085209e49b882691e724dc479484b926e212a47ec96f11f923de4b788f6913f25bc44f48bf930a22fa45dc985117523ee4c288fa919b263c46648c1931e230245ec969117920964b48824921f25c448748b992fe22e216ec97f05b9211e4bf8846903725f440d46bb929e1aea496c94d0d7524ae4a586ba8c9724d43254913925e192a488c9310c952336495864a919724cc32548bf925a192a2d3c9130b4d22f648885a687ff23341ff48bb91960ffa1adc8bd06b522e645c835a914322fc1ad482591760d6a16ec8a105b9003e412800e9047208c007481b9036003a413c827001d20ae415800ea7f71c6c03785670971081e0f88206a7f31c9c26153a780d24e9a9a3c625268d4e060379380878711ec1e1534988f64d22142c23505094c2e11a930a84831ba4120531980de4c62960c47d25814b3e33e92cea5b30a8c96c482188f22082262c08109894a9e23c92a6a57b11e495e488f8102223a0a1c1f502850bae11b82ea850308d4140427f846a09fa293c47d0a4d08160f88204841b07c410642578466095a13ec23504f9128e23c84a2895311e425444c988f613222d9c47f0b6508860f98220844f07cc113421f83e6087a9fbc4230ff1129623c84a4894311e4250528180fe4a024b3c72b12cd4aee03f92baa5a7112c969526b810649aa950c47925414fd6034806f1f854fce2a584a4a7e3103c20583bca7df00b43658280a7db16a430c53eb832200b218ac10f00590c3e187840506294fa62769296a7cf01dc937433b8c960ffc19d8932a60b0a4c98253e580ee4f8e3939296a7231bec9c853e18d06190290fc447243d0cee4a188cc85070af403a823526161ca419a833b05054f7e03a82bd2711226e468889aa7bb0aa439b53db8a46156a141c28307470e8c20a5305845a0c8498253d9a6061cda9ebc04b0a064d6a491c64b124617ea940c23507724a029ead3670e6d4f4e11a83ab0e5a09fa99bc66d266d4e2611a9388a67f1cac99f4917930a245a9e8d23308ad4f3e39683ab25394f36040926c8bbb020c93645cd8bba1732246c471091909ae116826aa7971b8439b5369845a4e9c1949368a64301fc11a83b926414f2637c9260a4b708d492d5365845a4d924bbc64b1247248c4bb892ea4b70ea492d53c78e1e4de29e2c07d24dd4f0e37093c18e121cda9c4c72d27114efe248863ca6534ca4421535583ae4ec230ad30d0115183e30a860ea69b226c35d88d1129d25b6040935492cf11ec040861709912156035934c898f19a42f2426d8e4211ec03b84c6821b0c7c38d822d08e615bc9de896712da25c446888f1112a215425e826d031a04329dec56f27771d243bd495b92fe256a427c97d109d4ee64b88966a76f0bdc3738537272d22464488350a76b008c08d53b383b24ec602380aea75f1dec44d88d112d9232637a88c8a75b204c34086aaa6f70bdc29b80d49193175c9bd4865931e23241ff483f90ca25a441f5323888a4c8a9d5c42b07154de6116829126f14ea62de8152a74f1c4c2b784b8a74b0e4c9c053a388f61c8427c84c68bd708d492d45e78bce193c2f544a788f2129a9d0c4b92603042c42988f0840f19ac1034891a60222429cfc81508d54e7639182c1271714149c5486192fa218235ac6b50d620e4c135539188f201449c8539b875a0fba9ccc37306d210529cbc7490ecd4e56098818ea6ab1c8423d84f526a94e4e36586cd00594e462a984a48aa315442a286608c1f183c33045db88f61c7c27a85da876f1a1440743b187620edc20a494992fe252435d538f846a0a0a9c6c72109d64e2e37a8746812b113c20a40938126000404a538987560a0a9c3c471006e12329bdc47926f54e16437887aa60f0b9c20a48e3a60e238a9c1c22d0e320e5c135537b80aa4dea9c0c22d0e3609aa95dc72325754dfe3c9937d88a21a24406537b8a02129a987c22d03860e4c9878092a6f3) (ReplayFast.packedGroup 6 0x4904a0553c18dc64f02a28c031289f0174047544d856e496aa25c60b09d22612a24c057094d511e0188709288b255c04754438c0e180c330488b9116090aa20c529091550fe2738936a87b175c41046b18e121594358543b8dea13f449b543980ae4c0a2efc0550bbd24de0288936a86f1234245859f0a7623f44885435809e4c0e15d9302a6cb1c549b2543381064aa2a18c08124a950be377848a89e31c84278542d8dda090a192c6ef064950ae38980310aca4bf2a14c5210eb1509e1ae83be9117222c0a9485b90b6225aa12c6f50a021d1aa11c72109d64d62a10c08f283f4c3413444f189e24d22a0ec72109ea1d1aa0dc7230e8d50663978280a82b1c4c03180310aca505425c541780ba4e9ca0ac8ed0119504e03a80aea823135439b540f908a035266cc53319b1502e01d82f325c150260208242a6b7143402482c726b54ff6035839304d54fee1ae8447077d4fce35e9296a7c31af412b53dd885648e29eac0ed0ab14f1e0ca8142a77b0a4c18f8cbca74b01cc0e880aea7170b1c024807526054de637b8256a6d71cbc9f4535791d620b41215305a48224ba981c7230dee4c069c78281243e095a97fc40b062149963818256a4931b8c920d29f12a61cda91ed29f0485485e03b93a29117216c445521182c6442621691078cda1182649c70f1925157e387829904d115662ac86510abd226e38d806f0642159444d50ed867a1ca493f431582760c549965059867a49027d8d24919bd00160028fb0860b0c143a880b8a0af10fc23241fb807a14cc0fd50538d2222fc49d41fb8b062434485925d25ce07ea828c069274e0c8c980502986ba0e0a805c72d05013fae1b291568efb0b9c36c4005a0520014827900b0efa43b42b38069099a4f7c82d8717097223bc92e90530fce414482c850303ba412c37093c70d1618f42da85d9091a01047f5477da01601a4827856720520014876904900ea1334829870d0fd6414425c905b20ba140c47892e70e5a1ffc82593b912a2415c37087370efa0a1c18b8280a2034dac9d340b981720baa822c44308d140a67d89045000a40a4876c50d20a140a600284cd2016413c8238faf0526414a813cf8719bd409637380b1007a0bdc06a92650915402e8058004a04314c496f500ba0a213dc8264ffb889610527e9c86f23f53f46202820a874b0e940db4fcd91ca243c2c14fcb8e4e49ba7d7c0672609324e98194008d634f5425c456988a2041e3448224800b3ec42b4807521da4404827800521da041c2b48c9300ea2614358904c9b57057c0a14cdf807a4f72649d02900ea2614812870d00d2159c25c88f1121e485c81345699f6215a48768005020e402c358d04f0ace1ac45d74b678dd612322b4c569109e4132358cdab030205ec6b886b1192515a62b48fb09287175c2534569a09e00140838da716ce43b466f92e50ad21ac44a14cdf9b4e041c827940f050e4e925b3d0250ace40824a1cb6719be05ec624456996ce337c0c08cc687870c7c1344107a1da413c2b483c31f8601d44c2810727fa012c16080ae878700142b48faf20a243b4827806b0786213c7e581070e361bd48158529128643ec320938b1fa61a2c38e85f51f9e12f497f858487874ff47e693fb07864d7c7e987e71fa115a687685691ff601d4880c2c1015e01140954ffb8ad201d4827898526ad208e411810a8ad343b44a185691b4e4144002904f0c821a2c8808ffb208a04ac8279023208e4e2c9c8871d20aa043482b502b8096407e37a84a49ff7159c7fd901f00961bd49c5871b094a1c74294902b0b0a0ca448589630ef944066d3904c9287369c4a18568a1ff195c35550fb8e3e1d1a876cfb120a207740ec8da721da43ec053904d21fe1c8c9ac8388a1ff413c2b39049208a4fcc9d250fb83ba413c8268567014e412466d90fb20a543f6221821ea1f70aa48235021a03e019c812902920420a4c9bc50eda09e43b487d81d920a143ee82881dd26be0e22876cda720474134267904a9ff7409426790229047214c4114fc98bc63f1e32d85569f371a241104f87921e239273ec131007202c440f45df8bbe48426d3c0772531213e03b897e8d63112410f4569a09e4ef403b93568677148c06143279cfe1982192c533091507ee24586b109710016002941100e648f400a81b7036611240fd80450096413c7d885671b4d0016002807312fe41320fdc073000a25fc91e804b002a413c87f81d3036606dc22493e10449041e7e584cf1f91001691e8045009600bc00a8073209e502c8809409282206cc0db9413000a4a041d481071f9a3f2c7c38fc91f8e1c349ee925d1f8a254c15493ca820f159c88391090fd643ea002c20f008e0114025802f209e3ec42b385610ad2441c73e8f9b21fa3fec87680b108e24f74116806711c2239440d884f109204d40998005020e07ec19283270675504ea088073247a00540db81b30892413c02580452202369e82782250c9a195c2ab8da7209614cc7c55411813e48f2a07c567209944060399100a81b254c9e5540b814248f2a04c0732531492692493caa6074c0c9e55101a532440488384db21f9161e38685670b0d501e9e586e10082254c92e848ca77b4ef48275405880a1182a01c70d09715006033831f0e1e09a29ffc72709914ff67e684d51f954fee7e684db1f914f1e38685878972))) (q (ReplayFast.packedGroup 6 0x95c15b82bb1d7a3bbc3f58efd0ffe3beaae2c4791d9200f41798a810a663b94ae095c38f2a3bbaadec4791d921bbc179803d08f63b5c52482c11bbe134cade55c188f63b5c23c8ec909a20a7c4978a7b1492223405588411bbe56fe031808eab77194c32f84790aba11ecad782f50dd22a04add8df71bf2010cadf8dff0e1a1344982c29f260956fe329865f08f2157417a8a812b7637dc29887951bf556ee23c85370a6a56ec76155bd80c651faaddc4790f2e3b3aad7c6c308f611e4add82f7150214dc29a8ec31cf63b0412b82b90576375c76384d92b5d56ee0fa81f11bee37e46f786e704ae0a1c15b82b9057637d46e38dff006e137c031870d0e6e254c4aa925d1082123404885b5037a07140ba8de8ab63101c20983111c021ccc6f98e030f4656c4adcce031c021b742038413062237cc0fa840d03ee37c41a083212b6e0bd46f78233255a00b46fb847b1bf201bc268894eab6f07d40fb8a6b14d200b2ad8c6dd03ea07dc11a802d08f237dcad995b12b6b0bd46f755b3846a07d40fb95b3050e0aac6e38049005a1b0c12b55b383ee07d49568df70e1208d4a03802d08f61b0c6fc825709a20ae439b8dc712aa00dc0318841011d501e0fb81f5255a37dc02480531b8e37a426f94070e6e16f44aa8e051082024c0e283791be956c623d8df909a256be2cc8a7aab5b05ec10b54678e5e020ca3355ab819e0802ad4c745059e08cc016824f0db1569e3c29296ab4b1da43b686d8ab4711fc23d861aab431bec37c85e0ab3f48d43fd559d8ea61982acdc237046a0cfaaccc1a5035600b2acbc61f0c4616a4321559585ca0d123e7c47908fa15523dfc7cf0f7e1fc2ac9c4490d0e06b411155918a2e1444390926eab1f11240cc821eab1b1a1c0cd8220ab171a1c0cd8222ab1311240d4821eab0f241c34840f18dfe177c25380f10419559610d91b7a4f21a428ccc6292ac93db68cc8f6d09a646daac2c26f0685560e3b987a2ab030264096557188320d2cab850f19e5e444c14c90f0aaff029c097557d80fa188aabdc5930ab155e613882caaaef0f9c13a82ca868f15f46c54343868e102c1a1557582ca081aaa4c42d2a91531ea6392ccaae70d24ab8c2d905f955be0f7867d0a3623342dc853caadb167c466556b84de0f02ab4c8132acf1e1cab0554d8fc25532ab2c1650bc5558e9f88340aac3113c407555f8cce4862aaec11f0689556e22288172aa55566454832aaaaf1cb413f55558b62050aaa9c42507d6119aaa8c07b04f9553e06782fcaa9b06841df554b8d0a4b0aaa4c1630409535e0a294d6aa8f110491f5545884a119aaa1c97527ed54fea9f832eaa8301fc13e553f910222b2a9ec25b065554ee2149322aa73163c33293acaa6f111440a880ca93f198ca4f553584de0d02a99c4050802100c13783410ffe0ef2928c0eb24a154c63b287fcaa5f029c1f681e8aa5b1f143f8552b8cce546aa94c6450b85549e331951aaa4b09dc9975523904e24b2a90c7d90fbe547e3b7876b0db1547604f812eaa37166c9d655198f764fdaa8bc98d295d25e647f8978aa2b091c1af8382aa271114231550f81ca543aa88c2470705543e06d802caa1b091c165550b86ba0e1aa84c6570ab5541e48c85190b7e12042ab55058df6129a465c8cb131548c691887f8aa0709d41dd55018f8a5392a7fc45929fb486c3fd54fb8cb6156aa7cc0ed025d53de462887ca9eb1bfc25254f38e5209faa78c787089e0d04a77c07b0689538e21794e2a9db16b40a154eb85164472a74c83712f5539e2cd932aa9cb482c3fc54e38cce523aa70c67d020a0872a6fc42708d15376211875b0ff5536e1238384a9b316a430d54d78f760e1a1cdc25b073553560748204a9a7166c35654d1812e046aa67c51b0ae953360b58386a99701c408d54c9884e4c8aa63c98b11fe1a32a4cc12b025e0c2c03882c3293153163b880ed06214a269448574a9871a0c90954c18e56130aa5fc427296552f63ad8310a97719f40c684ad25160872a5cc6450b7d52de1c594b5881e0c32a59c445102e11a2a58c7c50ff152be3e293f6a95b05c423054ab923216faa54c44108d1529e2e48660a94b12b42ff54a383020e72a4fc67f293d528631986630d51527e31286a8a93b1c8c13f549b9062261aa4cc049015d525e468898aa92b261c41887f4a927149c33054918eca4b34067898911fa14eaa47c0e904154da64378866a40301549b4502d887e0f749004f3784de0cfa787c66704153c36040929880db40b4787806f00da3c32787d02d1e6e01ac787502d80be0184031902ca91b1bbca05548b839a4cb2a44c6f7290f012412b484f89f2213aa42c05d0115520e0e29409110e024a907c079241d520638d8268a8ff4c24a0550ed80f643b29dac079276a06eaa3ec0352612517aa3dc687044551e638794778dc61cdaa3ac681101951ce03e93e2a8e3013c0974b678b7a2d9a488c84112aa504228fc061045a00dc40f851f0aea20cc488505980f64162a34c6e3006a51a2a37c04f04ad51263819448a8db0a74376946b811651a64438242a8cf1c0c02b9300a8cb01fc1d4938ea8c724842fb546180a2128a4a1c4e91285517e371940aa8bb1c0c02b84a8a58310fc91f40bb81764b02a2dc8d508b5516638684d9006a515e3719444a8ab00dc04854538e1a1cda920c6e30e12) (q (ReplayFast.packedGroup 6 0x382629b80a11969374e02582871c1239ec29b8cf10642374c73a4e09850e012c14f82891c1214dc7638aa11d2538263748749005e1d9c4b0882d0489380629b8cb49bbf051c41344c5898a39aa550c72305011316329865f03ee07d4956855d1206014c024802f080e104c188874904962a846fb8dc71bd21b9c2628df105021c1c3918dff0556501a262c29109892a860fb81f305ee2a8429b8cf11ba6046c77c4dd38cb21034942828095430bdc6eb8aa11d260a0439787231d823b1c03184d90dba0aaca234aa186420a4465644c583ee07cc190871500c209a444a8899277221043bd8dfd0236379c2b794850ad637e40df8dfb098a37aa481c40708260c4432f81f5081a194c0fb89031ba608cc11d92ad143656ec016855d08f638246ef82f72b5e380c6fb8df91be256e41a083211bfe0b1c3a28dc709a62a826efc47b0ca6197c2ae841303e210347008ef71d923b5c6ef83411d3a0c8455280cf13c5377e389803d050e0ae415d8ddf1dde134c0318e85811e4ca49e54e099cd2101c20983110ca6197c0fb81f51ba64ab42ae8233005a56ec11d8903081a56bc1a0929a9ba7240c2038413062207d420681f71ba63af4ada8a7f2b6e0d141a08235005a11e4742959b1dca56c46ff879f1c113b9623c85371cb53a16ada81f113be11e47008e851d92033429995c11dca3bbc09095bd053a377aadbd5b503ea07dcadb95c325363bdc742832100763a7411a802d0d9657041408eef050e56f294dd5b703ee07cc08d81f503ee3be411a802d08f24a6aae1d5b703ee07cc70195bf8646046c6f355b5ab7e56d47004ebd9ba6240c20384130622197c0fa840d0ca607dc2ae8479005a08d41a08eb11df256dcadf8ebd1c0156fe17982f71d093be677c8323063e3a7a77cc65f0cb2194c32e8e1106424a8a758c1f703e6046a6e9c903080e104c188865f03ea103432981f703e63ac46f98eb31cee374c17c855d08f200b411a83411d1e56dc194811b1c25240e20384130622197c0fa865303ee07cc4818eb11be656ec73b82f91ba6156c2ae8479005a08d43668a171d1e56fc1438ef904823aa4442871b00de2374134831702362a0c0828e12ab7f08d47478a47051a1e547574dd39cee0be40fa81f714fe14d429b8eab1d4e11e401682350d8a3a3c25284ff09fa374c167828b148d56ee6f98eb1080e104c188865f03ea194c0fb8233255a286c016855d1d4e0a1c23d85370dce00f475495bb15ea122c05588eb1ba6210cadf55bb89a2134c75782c71ba53bf6749831f1c293af66f88de71bde0c7c17a95b6943707d40fb8a1a92130a1c6f88289052637bc9bc8dfe9207240c203841306223af432f81f50ca607dc48482f505ee37bc11992ad005a15746fb847b0d8637e412b82871dfa566c6fd84cf15ea508605587450a253bf617b847b1bf207dc0fa82f51bde4ab46fb86530cbe15746f88413081a3bf419f8de7063e1d945524efd80de1c6c0908dc7006e134c542c1f703e6046c18b942094d74c3404749099206101c20983111d7a197c0fa865303ee29ac2ae8efd14fe566c4848121050e374450dc25704661b0c0164909880e104c1888ebd120629ac329865f0aba3bf453f959b0af203e43ba81f5081a07dc0f993772b7608cc0168a851436292433e851b240615d453b8909086e220c10d55bb83ea07dcae1802d2b762922ae1ca472b771e5416755a9886e116a53fc1f503ee29fc540802cab37566c29a85311bed566e6fd85371d854dde0fa81f702423becacd802d150a2a049bb8a7aab372a0c53f8a7926ef15ec7304efd882607d420681f703e60cfcadb929b005a2a0c50b8efd14fd4a6e0f98a851502286c77ec1051c2a14dc6f34efb83ea07dc77d802d0156292277dc0ab148d29ae203841306223af40fa81f708f24ab40168a6b1c72291c0558a470da61b3436b81f503ee56a271cce230a0a374671c8289053a374271cce750522373a711ce23053e0a4c73a4e239d060a2474d4a6b880e104c18881f703ea11e401686c51d7a197c32984a50ab6388c535829f05121e5474d4e2383ee07d49568e5094d707dc0fa8479005a291c0f98a1715064ab42068795059e0484acd95b70f2e04147114903880e104c1888ebd0cbe07d432981f71c023a74481802d04661b143668e8505e60a245238e391d923be476b8efb094a156c5358893253e517cae14efb8da61b3436b81f503ee02acad44ef9a52e13b427582ce9c73101c20983111d3a08cc74282891c020bcc52386cd0cbe194c240948d0aba221453f88dd0a663b945358ed7252e4a6c70fc0ab059d29ae0fb81f30e3601bc5354903880e104c1888ebd1d3a38043ba81f703e611e423d8ec91dae00f438d806f12063a1417986ef05124b8470f888492073a7423d8ed700de1c6c23c8ec9007a1b0c0fb81f304ae0a1c4818eef058e377c269808f1072387e46e8a6b878609a49bb8e1e92070a1c74e847b1dae01bc38d84791d9200f420981eb03e2103426886e11c723be447488f3091a122c66f84b9097614b42cf8679117e240c2ba80f9063e0cfc4f180cf14d53be638d889912aa5004a088e1f02423b9271cc4791d9211ec76b84d10e660a1c74e806f007a377c169837706f2023c71c8ef9107649745b34ebd8cbe07d432981f7046a00b423c86c30aba56ec70095c51d0a) (ReplayFast.packedGroup 6 0x9a4542889309a64a7c763824100ae3a0a4abc0630dba0aac26c84c58e1a5112068c06308e60bdc01780b112ae1314763805700aa3a0c71b822b053a09044428889111a206c424884101a2051c04544c589a613124abc6dd05561364386895728a137460178dd105ee3b541558dd31076224c4588351062e375402a8e311d62385ca0094851d2a06fc0e2872924fe391c1d48eb89bab197c329855d1d8214dc26f85991a25374e36e865f03ea1964329865d03ee497494f8241064e4ab4760853709be122a6e8c7270b324a5a3d5c085025d0d4e0058903005e101c208835304761ba414e87ab1ba2374c031947f09a6135c76180550715374e042802f1ba6133409494730f263b7a6e9c29d0dd2502c44688411112212417b947f28a2002406a85352b36386476884eb28e537463ca800a8f570a74374940b1112212417b802f0f560354004947f0f2a1334042812928e61e4c77484d71dbd1eae14e86e9005e14d46e887ab099a13f4275947f00c63b423d5c5350a524af42ea87951dc10d4e005890306a6092c3d54dcb891622de471808e86a70d4c00587ab05ee002c481840708260c4432f81f50ca619740fb92ad00a6157445b8dcb06f217a46e982911d2638ac75085370b7a347a6e9ccb51ba31e54acd4dcb85ee3a4475b82911c0122de17b82a7196a1e4c29b8ece8f571e4c746435380160d4c2dcc1f703e60cf408d435386a6002a262c53720490d4e04287950251002e48180170032104c32f8659081a194c208865d23ee13141a0800b050e16e414e82ab054e22dc1a98e871de21eac75f48b7882219746f78dff1bea1eae37b8723271237421a9c6530cbe240c32c865d23ee104c20684c50682002c14385b9053a0aac15388b70aba0d1401780170032101c18887ab1cce0d4c29b959b09e23b021a9c6590cba0d4c73d8eb71d821bdca26938924da507430e435385ee07cc62e81f117e607ac37393b712be0d4c4b047ab8f563b1c37393b70a6e134c53ec95f11d2122a3d5c71308e60bdc3a487231b9639e475b86f70dce4edc29b86d912b229f43d5881c9b971c8c208865d25764e246e586f71ba31b641bc87b89b971964255865d0c4639ec71f8e8b0a6e17d469048b7802e0064208865d00ae01546f78e831cf238a439186f52712176c36c87b926b2508c26684fd1cfe505482745b980160a1c209840d098a0d0432986590cbe19748fb8903002e00642038311082239ac6e88dc705ee16e42408de1053e0a6c6ee8dd50e461bd495d93890db2372c6f187b926b2508c27e85011bb2186c6ed85f50aca349a2dccdd11b8e0bdc20384130622240c20684c5068a39ac017865f03d607c432981f30aba375c37393b70a6e257c4b08bf318ba0d4e42588e9116e123c07c831701aa0d4c68e80b3086e106c33e821b10f621bc45f85b903fd374620384130622240c20684c5068a39ac32f8653009601242ae95b501460484acd8d1d0f46495473085651cbd002e20984c5062e240c2038311001600bc6e88e091b8e012c0248df72b6a37bc3738dd29d3b4a7c4584e0985ee0d44458895b253e4edc1208de19bc2015c0258dce9bc3375c0248e7a9ba3197c3298e031bc20bdc025855d1c123b2a005c413081a13141a08345062e240c017800b2b6a37443748dd3a5c222d644488b306a1002e209840d098a0d041a28903080e0c4432f81f50ca607dc956855d00a607dc0fa92ad062e00bc0f9800b1ba63a7476b82f706a222c445a895b10824edc0458e2f037a06fc0e28e451d6e3b961d493529daf37dc2698ed69d3b07dc0fa92ad011e20ec41e925d11660d4417b8df71bd21b9c5b3848b1bfa3814acd95b31bfe0aec391850726b1374e7018ecb05ee14dc1258cb4801707dc0fa92ad0012374c74e8093107620f492e88471166002c701937b1d95002e02f806300160d4417b8df71bf21b9c397848b1bfa223cacd4e9d80be018c0fb81f5255a07cc0de8e9d001606cc0d88ee5075238c40e28eb89dcb017c005944d1dca182c0e28e3480171d246f5800b1c893b963a48df51d6e002e17b853700153a7602f80631c763b6472681c5289a3afa6e9c063099a3b5c74e8dd31db13b5e2668dd31bf13a7617b83511162256c9db8ec11ba71cbc9a44dd1805e197c32c86530cba56d46f78e871ba20d4445888b512b621049db8e7b00aa38a42ed8093011613340318dd28bb707d40f981bd038a06fc73c8e3f075206c2262c4c50bb63942703c6772ac9374e9a483269ba31c1c39787231cfe3a0c03186dd09b25112388d329011d176e6e984c50bb60a1c6e8829d053e0a043918ddc8bb7176c2628e6b2b6a090444488b31d7a07dc0f9811b1c19176e6e98903098a39acada86530cb2197c32e91f7005e37bc6e386e9053a4b8444288dd1d3a176c6f8806126c9176e3a48def0dd200bc14e92e1253e254c44288610456005c00c8ed71bfe1c8c15f8ee51bee11c42ed881d0f561d0436c45db8e221c4c7038df90bb637f2772c407082201541c14ed78e121cdc26684df09b237dc6fc8dfd00aa512c4c2926b1bd237ac2f6838f1d93017c0df93949d3b101c209831103ee07ccadf8cac9ba737b4329865f1206012c2ae840708260c442628e6b0e9256d46e98e9d0dd20904444895d11664edc3b3959b1d7a048470a4ebd86460d4274ec04b1cf6)))) (q (q (ReplayFast.packedGroup 6 0x28c0508cbc953f1034209833f12124b747308dc71caa37e46f88de71bde0a2418f847b03ea07dc53c8ddd005a4a5c0558a4a94f3197c329804b0aae028c0508cc1197a15ec65f4909a5ba39846e38e55082607d420681f712123bec19f8a791be2379c6f782890ace0c7c6608aa714ff02840164a79881a104c77d833f0cbe242420392dd061639846e38e550016194c5548a790aae4ddc2998a7f153e0bcc0518d12953f39d49fa8e0f0e36159c058831f274129fe0fa81f7005a29fc71c8b0294f31034209833f155207d40fb804b005a2a7c77c878d1c463f3c0558a791c722bdaa29c5671c193f3e5238a591c730bcc2b38e0e953f2a7c0558e3914952aa60fa81f7099e4ddc025802d15521e3477c8a69154e0bcc7e753779cf6385474982f30ace0c7c6794efb9212101c20992dd061639846e38e550016197c3298ded14ae3a349bb855719b213542678ec699b3388c77d80a30142336472d4efb9c4607d40fb8efb00594dde71181f503ee012c0168aa91df74ddc72882f31df54dde53c8dd985e63942554c4070822133426a95051dd617542eb838a94af104c2068dd89213101c20992dd0616398472a800b0cb2103432984790032295c6fb8df11bde2424267806f0e36010c44d8e030f1a1e3c6ff93cb12a6254492e929f11ba4b9c96f892f04d24c641a5857d08d21aac5784a579552101c20992dd0616002c32f865308f2155c00c8e611b8e39542068eb106821e34711937714ae4d4e1798e7a94af14cc2678af50156295a554c41325ba002c32f865308f2155c7308e55081a0cfc9a98aa91df21e3471194531d363a4c38684d51f61514e38d831f1c2a133c70e82931f612aa65528aa90a66159c70a53539be2379c2b3831f15514b7673081f703ea4ab432f86530aae08cc6e38049005a3ba472a8ded03ee07d41198049005a4ab472d8533099e2bd40558a571ca60a4c733850d1cc93ba623d8e5e949307d40fb8a47149200b276ec78f1dd1240e481823e83f73b746fc4009899e00f42c181fb121a002442380d4a4830fb41654edd8aca380a75dc5650b05371e6e3812e9d3b023c98693649d1b1e34005461580c218549b24dd39d2e3a4c73a853305e6344a6e3cdc71ba6399a6fec2a71d75376e38f88109bb30d047584dd78e264bf26e7d2dd01a937264a393649b8f002c6fe87911b8d0d4e26693e31b92137c26c83529b9337642688dd69b8f002c6fe874d1d1a133472a841303ea101c0fb8e1b0df64ab41858e9d1b8e373c6ed82f300760a7ca2f84d51112376442494731b92034429487729d3b3a346fe84cd09c2136476894730251386e70d84df09c23b0a70dcddb09b6375a6fec12f1d1a133472a800b28a64d4c26f84d91c3637f46f78df71bf200d437d8549240212849498de90baa379c702805d28da06f40df92409c373b6c73592930556516476e8e811d3a386aa2cce7b1d3a385276ec40708221bec27d854900aa12842ea838a9d3b0bcca2f8e9d1d793b6e01882ab0cbe1964329865d064e3b0476c8ed305e6517c37d84fb0a9201542508889111a38c42ea88b310823b6c1a8833d0fce0c5c1908e471dba4c8474a5353a6a6002aa29ce8d00164d4c0fb81f5255a002c26f879d1d9d4a4e209840d03ee07cc08d92932691514641d808a9c43388471d8e4d126a04c40df8e9f031e0e3c93f54479dda4f0c762488f80ba017c70d888f1c150d4e76283531d81508e97d8ef6a82b3b5c72253cf87520b529c9cec1280e39ea746ce8d025d4dee3678772a4833b5c6f54e8da6f64e4c005879d0f223954155865f0cb2194c32e93cf282a3a3419392411db13a3615594071d1950566f78df9280f018ca2c53cf80161e4472a82ab03ea07dc95693cf1bee380c6fc80372786018c38853cf83ee07d495682ab280e3b2c76c870d279d501e0fb81f5255a0aac3848e5b279f00c49e5895510824e5604780631cbd4e4e72a937b05561ccc732800b0f22395427781f3082610340fb92971bba1cbc1a0811b1df232f412582cea6f7002c09793538f3a379294dc06f129d4a1605890518ade4142936c069274147de14f945ea04b18249e74ef780c612ea777c74d26213b861468e769dbf1bec7004ed783ea07cc30581b29d2309441854e8b80c6018402f8ea91d1e496c7214e09855a0a9475283771ced13ee37d84fb1c0315242524de389b63ec26f0c659081a1e643c6880e9bbb07d40fb93929bab1b1c3b94dd38f36002a65ac6f50a02506a481c8870115002e72a800b1cd10d4e27793e2867b017c0df808a8017002c73240d181620352005c40708260c44481800b01a2373419e804b1cb6194c32f804b0aba011c02482f70dce14dc1a98e291ba638cc05080a3196a344c14484cf1c5638c439495a70501374e29b86530cbe157428493e31a2638c426887951c6d374672f84d11ccd0d4e05080a306a6344c02481f117e600bc65a809f16f6053424788eb105a1cd41228e8286a7012402383530e3a4d640238049080e10446e8433d805e101c2088dc7009601240238df72b6a37bc19e8dff0e3a0d4c6fe850d26b23746164838286a7101c208838a867b1b9c14f892f111a4a7c4748953204237ec6fe850927c637e4268945281a337b40058903005e101c209831106a61eac6e8806301a2255c70e8eb1062e0cf474d82910e36) (q (ReplayFast.packedGroup 6 0x2c03d807f1d52384c47a856f0ace3acc41ec7911d551ae635c8eaf054a39da35cc2ab053a3a0a002c0051b99042e3a68de1050e104432e8d130e52371ca3288f505560a7476a8e1d1c963a0c23980630dfa286c0058dff0042004401880b12622095c1bb837905da38dc3dc81bf02624f4c18b810b10a2214c423881f11e220f406886b91f6202342948ec7099a4a8247acde11b8e0a1c6f68e431d523abc74582a50e1a39dc25c8a1b11ea37cc4218031011a38240df8e2c9b8f371c15682ab1d49371e6fe8eae9437013c50d4a7f882610349e994ef2711049e08d812694931f841e24a1b8dfa0c2412b400594fe394c03a8005050e39540058a1b149129fe0028e57051e3952002c00503ba39924bec11d001500161438413081a194c32e800512fa01c403a807700e60cfc7208e431c16391c1498289063e392c71f878d29120ddc1bc8e4d24b6389472785e90ade39142de8d5a92fb001414381f503e6002c02280af1bba286c53f8e3d036606c41d6897c94ff0a1c71194651c7e390c14f8e4a94370c2450d497d8cb2197427c850d0c3100160028045050e25f20fdc1f503ee29fa002d2491b8e05dc1438407081a10440fd807100ea01dc71186f11bce001428690fb078a1e6423483ee800b05dc32c865d0c363a6414480049bcf1e34378807700ea01c46f3809b21f507ee9248dc702ee0a1c32c865d015e07ec08e8eb51c4613e4286861b1d3200141448eac9d6b37740bb8287082607d432c840d0cba07dc11a9389050200b41a2847b0c46001472a829f0f1a399a6f3c65902ee1974311840d08260cfc7558e131d523a3c7598eb51bce0ca4770c5f51ab9388e7118eaf1dc23a3a924cdc7050e1bf49248256a4b714143b8902aa4930c24005809b0826101ca4c4dc78246002c03a879b1b8d222e376888aa04f0b14a0e426585220c7c0e18393290a4c341324fcf928e4b827d8c4d309713bf60fa81f7046a020c0164efb8dde010c774d30925c13b7637b941c9da70a2c0474ec586521c542b592869d7718dc31684c29d630a2c270870f28ad3a366ee92969d0b01f47584e798022046a728cf870915336603d811a94f3386c7428ec292fb25f466c8a789c73108c3fd4e019d5615947544df7a59e37be904845a94f3002c038812f08261034005807b068201c46e6807d0f36344c6f78599197a29e472a4def8016004473384df09b23b0427d8ed29bdb3abc26c8ea892fb25f40954cdb89be3b12624ccdb197a04146244de78ad6159c76c4dd9810650626e9c40d0cb2203a6e8c14d1ab5161e26a85869b8f395473382931ca5344e6898e8f05563a6a689c29105323aba66cc78f1ce532fe45a91f6929b4ca44a64891864222449b2498f931e054a656c0430dde32b4a464a7f8d861b14016400b801607ec4bec79d1ce5242637d804b09fe3802416cdd11cb507ee41681fb1dba002a416cdc7121208d465f8e5503ea07dc6f6897d050e0b0415c882d08f629fa416c82d1d8e3a0c76a8533007a0bcc37792e1099e32b6926848a905b197c32c86530cba295c6568cdf1f6223ac386882d23ee0c9a656cec11cf61c34554d24923ed295e26a84db1d8125f648481fb20b204aa0fdc65f1b8e24243298235197e155c0fd840708260ae4185800b014232b20fdce611caa371c484897d155208d465f81f503ee07ec024802d08f6295a0fdce551b8e24244be8aa90cbe194c11a8cbf0aae002c2098407061632b40fd872f01464a5a0fdc65f0ca6155c0fd8d1d196e33642998def053e37fa66ccec7053e39ea0fdc1fb198214cc0518d13099e136c76a4cc19d8215947654cad83ea07dc01686c30da21dca554c2ed14362aa46604a1b8092286a554c235197e32b455484db1bfe0bcc7414aa9846a32fc65681f50cb219740fb8aa9153e11ec397802d005e33641798e831d0e1c247d882a91cf2496c9c4926f252e13dc30e4cd99bde37fc70186ef053e4f0c91e8952955332fc65681f503ee12ac5548def1bfe07ec14f8a5b19b6028c0164aa985e614cc7418e87204e3aea4becdc712123954160897d05da52245544cc19bf60bcc8274cada6a637da4bec413081a24243918dc705820a041a28235197e25f452bce611bda397c7358e5b0013159429980089493394414d8e5692fb13e44be49099492242452b4aa99bb237b2484ca491212371c5548e5f160713b4a394aa99caa371c73092dd080e104c18589091d1a197c32985571dd237b472d8e6709b6336254fc65f0cb2194c32e8df905e60c9a53cce53064239aa524c909080e104c96e830b1cc2371c72a800b153e29e477c878d1c462a8c01d82f3155247dc444888d109223a45248cdf1df9292637d804b149202ac252852901a2385c0258ddd27d12aa670e831f1d352a8e73a831f1c1d29e672a8a9f081a104c19f8909080e4b741858dc703e229e43668a6913c20bcc0678e7f15464fa49714a799cc2395454f840d08260cfc484840725ba0c2c6e381f503ee32fc5548ee9099a00b453c8e2316060bcc73d84db1d052c0e0508cac94f3197c32c86530cba29e492a8b02997f07d40fb8479009600b2554ce55153e1034209833f1212101c96e830b1b8e197c0fa86590ca619740fb85571dd200b45548e23197e13e4581cb031d2932fe711865f0cb2194c32e92551ba62c0e14483269553) (ReplayFast.packedGroup 6 0x13c37085db0e5e020c047805d0d6216e4359d3c30cb91ac602e888f1c31197632f86590ca61974951811f1dcd147e0f58187000a1acc28f801100a2013402786b110a616e447a86e10bb64f0c9e58e871c761c2ca418f011d7e4d5c9e18b671dfe4094a2345db8022254c4aa929f1082023c049805f037a176c7128ed71c69176e12185da91eb07cc73d8e2f0dc63b2c384873712a6255494f884125b2024c19e8eb7037a3b9472248538af21eae042812c8d63147c00886b303d60014358808f0126018402f81bd1c823b5c74c46b1830e147c027804d00a2005c35981eb000a21044aa86b10f56018475847ab9082255441d925d08f600147348e9314fe38ac3a6872716ce4f2c750870b0df23a8c3d886d88d6339ec73a86e10e1e1cda28fc6b303d611ec0c380051cd207d40fb8efd0a3e14a42a9885311ea023c41d883924ba237435892df1cf63a4c1198935005a01f43d548f583ea07dc02d8061005a08cc73a4853830e1acc28f81eb08f63bf400288531cd2154c29480051076210492e895525be51e4749451f83d611ec77e86b3030e00140f881f701ee0bb428f892f111a2104429c08f00c2394a28fce6903ee07c407b830908f63bf40028e771cea0184387808f1072210446e8955126a157c9e5851e8d6707ac23d8187010a39a40f881f7005e00dc01a80331dfa0c9c2a9939101ee13a41848e808a3f1eac18b8e84864f39ec7178a1b06ee0b4a0f5c187010a39a428f81eb005e00dc01a8033064e15e435985531cb51ace0f881f701ee0c2473d8e290df64e4425485d70a290c9e73481f103ee252c07b8309209e39ec27d8e8083d707ac35980051cd20c9c031808f1076497442985291c46252a429c00500c6023c41d929f1cd207c40fb80f705da0c244978791209d0c9e0028e6903e207dc768854d023e03dc70b82ed0612017473f808f110e24ba0f5c6b3000a07ac41d939483d703140028e690cbe07c432c86530cba07dc92e929f10a6396c96f852901ee0bb4184892f03d60c9a429c579010a0014734865f03e21964329865d03ee1bec2a99391095203dc28a85d505da0c2449783271d12018c38686df1222023a359c04f009a0144062800503e61acc41d808f0126018c030805f037a3b047188e7f1d2a391c37094831dca3ae2359c00527264a7c92e80050dc207ac1218e7e83d700140f580630e1a023c97e883910824b9c4aa8deb09751ac6294854d0aa63aac96f8ea68a3f061c00281f503e207cc28f82350d661ac44298ed90e1223d49e186e112a6255492e8841091a023c04985b500b6017c0de8e4703620ea475c81c526ea38c247ac0051cd207d40fb8ec108f2014401688f500b6515a429c0c5000a39a40f581f103ee018c38692fd011e20ec41c884124ba4a7c9738955097637a46f68deb1d96214c2a9892f05da03da6f5c6790e1a1b84a088deb091537b633c870d018a00140f58051009e3b2c74386e1285e50446f5c51b286d37a60028e690ade15949e194071bd2014402793929bd3252c0f881f70f5603dc08f8cc18612413a4a5c54d0aa63b0a358c235000a39a40fa81f103ee00040178003006e00d4019885311ea41443d5807b005a11e49c98e2f06120e0407b8ecd0a9a1b7c3588ec291eb197c0f886590ca619740fb832711ea3b02429c1f103ee3b2c47a8e868f5707c40fb8e1511ea383a359c51f030e001473481f103ee3aa4759870d0d6638240178cc08d673aa411a807b0d66214c97e46b383ea07dc0178037005a11e4753451f830e001473481f103ee147c030870f0d663aa4759894b1c261eac42992fd198300dc01a8ea71cee23d62a9830901ed214e08f8e008f570184008802f15091ace28f81871cd61c3c03080051cd207c40fb832126ca253c448889511321acc37082ed277221043bd808f005e03dc2a6855319823b0a28fc187010a001473481f103ee3a5474f8063280e39d450d8309009e0b4c07b83790a9a3a8474b86df0d61061e0028e690016004402d88f510a601ec3d58ded030e37c474a8e9f006250ac0478e971082255453f84fb1d31061e002800b10a601ec3d58e6911ea37b46ff807900b61c3c0c38031006637cc6fc8deb1c0637a494d89710dbe37d41bd8e04830f1c3c005805b00220014734808f1072210446e89550abe061c1908ea925fa380475684fb27963a9a0c3c00b00b60014387808f1072237413592e7107601e407c8011010a39a40f58ed91c9a3bb423992fd097619e42f88187025e15e427d851f1d9537fe005805b1d5e37fc74d8ef100623a726f6c00b002237b47168e0b1da938b626c8e2c8f5739a43c887aa9c5b138476884cd09be1ae47604e238dc2122a70ec71b126537b600580111bda387426c8e0b9c16135c7714e1d899a3b546fc84e109be3b443c88eda9c1713642698eeb09f63b1a704cded1d52384c7578eb30e1215bc97e4dfd8f2239a26f3c7e10c4537762738ede9b8f3abc26f8ea69a270ca47094a7f9d363a7c9e18e9291eb002c03e8853810a049235cc5492541042e74b831f1c31001673482871bc2001468986b91436002c04182871bc2001435c8a1b0016371c689807b00fe104c32c840d0cba214c1558ed51c96387447a810b14fe0d1477886231de60c8c77048f59daa15bc2b38ef10f223b8a429cde1000a344c14386b91436))) (q (ReplayFast.packedGroup 6 0x86a735c25907891e263c494289ccf112420a4e53848e24cc1c14e4f82ee0722726c2e30eb137fe2168dfe9c970634724c67b0431391e215824712660e2a722c65b0aa9390e215817101ea0832720c16b0bcd38fe12682d49c7b1dd419648d186ba3842189c40f06251f063e08948914f23444534e3b885a118271bc0ad1c6b091c16a47858856094c16f830c8f031e043c286d89c6710eca5d4e31853a51fa717c03f28d9185614886149c5b019c762426580c20992715c41d2b3d38a614f947c9c4b1c34a084c9389b6324a4b8c06112e125be16f896e81e31bfc0784e218ce6489270dc44b2a99386604e95769c2f16a48cc4e15822a5602709c67b2b590cf6019833c9c2310aca6d43a5854a501a192c03b064904fe09f83a48787019c1e148bd88ee22f22d3c4770b4d0d6e118835a914308c445048258462209245cc23111710b7611782dc9c1f107cad54e0d88460802705c043285d3826037948096cf01045b34e0580e6522a701c4212a613806217948e9bff19aca56494380aa250a6fec081289537ee14994009bf311ec99f4df588864ae26f9c56f0e260c8c9dd48df83e2237a6f8c47b1df937b602b92649bd70b1ca444de98a0a40aa4c2c083130937869e895aa8d531a0c31986a89bbb116c91995aa9baf118410580b724ed3736211886f241607fca6b93f69b8f0534689c42303fd336e137932e998315542ac8c498cb603142f4814503f92bde3408ff4954719942c786a481e3128433680f0953f03a4aa44a85902a4b0a53fc0eb2ae929e60f8921e94d719cc348446d88da086252dc40b08020c3252cc42d0411263e0588039131d295e33d817b0431293640c86aa92fb111c79b494b8a36192a49ac19908920eea499c40f0806091c1864911885652d41c248f5883a52c2447c1b52029153e336820a8a87113c3c3880a87ef19f4406880908621dd4944821a8743150c2a78660873f0e841fb839e850b0a14111455f80c2157a430c6fd060e095a429c4ff009602ba136c50504d920f602186ef09190736039813b039a06da385cf0705123c12358cfc51faa0a2c784451f83ea07dc28f465d80224a5a206d36d252d09a69ec8268821701e408d4005800a3992017c6ef00861972002c70b000a01dc27b883d1d1900160178dcd10a6042c734883d0d6200140059391081a397c73088610ace25f4706486183ea07dc57b8af90059103652b8ed109a23b0a002c6b1107a214c08580051cd2104c203840d082207cc03a8071067e223c47a8e951da2385ca00831f112a21844598a5706a21bec9af92f527220bb454f85d704ae0b0c1c348f580e23834002810b10a61ac4447840d00ea104c038833f00e6016c0f9886108e6001473484d109aa3b0c74b8e490df64bd49c8822d2802175c6fd88931cfa38ca447c40d00ea104c038833f03e63aa47558e1309aa218604c8c488d63214c08586b11cd2104c20689090246002c03a8071067e223c4308e54911f01c4706486180ea20b472980992779214e3588e66907b0044022800a8cbb4d5c5b3410b805e373441e84cd0d62001428185090cba042c76a8ea91d2a3b0408e8c931c2d197604d800a8217001420981f5081a07dc02280ab023a026c19f865d0216514c52c8a5b0059042e0858eaa907b00140fa81f7046a1c2c03a85090016011401680ab12fa296c73094531cbd1c2e0178dcc8d67010c37792e08d633784734465d83ea07dc5258a4d0059176e15d8a1a8b73008498d402f9cd23784017454d830e07149ae888c86a715946eb41eb8dde520a0c3c6ef281100be04280051cd2061c0f584cd2722371c73384d909c2137c70d8cdb12963b042a68011005e013402783531c5e39ec94986e31c2a0174a3581bd037e50522a6c47b000a39a40f881f71dfa03dc749811f05da0c243878e151cf624cc01a8947125d147e119804f005907ae0f58e66864f4974a2080f683d7061c0428e6903e207dc0f5847b0a3e15340178037006a00cc77e894b064e03dc3598cc08a9b147c0f581871cd215342dc85db0e1639a423d8efd00a21e4476145db830e07ac2a6847b000a176c77e8051009a013c47a45db830e07ac28f854d0b72001473481f503ee176c95686b3209e3b9c7558e970dc61ac22edce930bb6018432e808e8d671beca1f465d9d4e3be435945b99cd2252c00281f103ee004402d808300fa03dc41e83091bba39eca34808e8a9b147c0f58187000a39a40f881f7090216e432e801100b601f441e854d0f2203dc1768309011e3bec73b8aa30d6520f6755883d1d2d19762dc851f1cd21974385c7911d2e018438580050e1e37f4542883d9c3229ac49a470b907a39a232ec5b90dc2120428f81eb08f6061c0428005082610341a0865d1d1e3aac75980610e16013c1678ead09de4a4c6898cbc8e1739a42a6800503ea07c40fb802d01ee08cc1768efb1ced19762ed8ef90cba017404786b39072210446e89550abe29fa32ece110cba1ac6030894e8bb7021407c865d023e1c2474b806114f116e600281eb08f63bf40c3804d009e1b842ed80830a3e0214385883b10724a7c46e88610d6216e46fe812c8d6311ec77e804f0dc201340428413081a1acc1a28dd924d60b541d486b1048639da358c72f0d62020c24093c3288e3b9c71084ef0bda2612359c0f90d651c2e23d8efd009a) (q (ReplayFast.packedGroup 6 0x11a2938c49b02e649c2af7c3ad1d0d57b6334855d0cb617a296fc4ad21590cee96f833aa977012c2ac546f885a51baa4bc3bd00920e0aa37c16328de552296fd2df297514fe29f949725990cee96f8d6e81c30b94070833aabd71bdc3798388abd337b42ac55e7830205e465555e58d9e1b1c3f255e38c4e16a42489270a29b12b48a6557784aa0e22ab0d56110161a1439687e4866b1ffc19a552584ee549403c8342a9ef1a144085333aaee33441e98b70873353dc1cc43bd8706573c12b42ffa6660bfa19ac335077957862d486270cd212442f041a98352068c01655ddabba01fc19f55df809a013c1c455dd868a0cfc394938ea55719a495555db884a4c8a9ddc451035a4eeaa51c7d529455166216816d28b1576620c845ca66f09641dd4e3d84b238f2772c869038d237e21681f10cda237c99b8ee51c75575e0a29226abab2c5458c802caba707c4914866d163151beae7946f070557464c094b0ab9f0e0c3808386ab9b10b40b68389009e0812a45c4492915572e1ae92489ccf0d7473355c9870a1bf477f5523884252c276fc2cd05aa01d493f48739dbe1052131c87305f9098613182612a45571e03c81b0ab8b19e4931891f0aea19242fd55c3888a48faae0d21b08b956fe90d93f6a9130d74a4455bd8a62382aaddc7e51d0d15563348554ab730534a7755b78d0e06b411355b58faa167c0c685faab670d7470d555790ee555a805d57520160efa3b4c77f0ed156c640a8466ab5f0f644e854eb8d1248a26edc71d1bb54da6919845aa1ef1f542cf846d8cf611b2875d36903953cae79590f729d63d22795cf2b05320a9487543d587aa55dc66b55ad883656ae0a681feab4f0674a92436f881e0dbc186559f86060e128acd15919ae0f6c5d5559b9e96447c14590f8aaa310ac1b395509e573cac1468f30a96b10ac12894b4ab0300640158174aaef0f441ed8b9ea743096c1e893a0a2470a9c155829122453d862688f60aaeb0d741dd557187be2502aacc869039151fe211947ea803108ca005557931a1ff2aa8c303082955361118079044954fe215816d01de08127dad05f1f6a0ca483f487990f21fdaa98c7cb0709545e207830a9c8719ac72155098e5a01ec14055038e3e202aa79c145070553be21181ff10ee545a812c199126a0efc3969024a9b705140f25479a8f2535e03981b6a9770f4c5d554b5808a0c2aa56c25312215266a7995571015523e03a938ea91706a4a8147858ede1e12a44c1ad077d3a163358e84a90714d43fd548188660f2c22d547f83fe4fdc0a28ee6a8fb0cac1fe839887ab51f41ea83cb19a151f65cf83c916e125063448451128151e61af813b070551b6207838aa8d710743fc54298fc220423b4c769285151a60b58388862710ac1898382a8cb091c187478b8f164afaa2fc771061d51661258382a8af113c3c583410e5a3a1aa29c77f1d25512e07c832aa88f059c1c154418eea1f34743543f92ca1de2a1bc7350fe550be038807903c150ae0ea8222a83312b48a75415833e12fc30f5411895a41d2a04c16b06be4f4aa03c2391de550063fd92451c194fae3269508a7cf0b8c20a4eed832e4faa766c41d1d9a117207ac0f51dd9041e22880f9020d4a1e33d9286a7b31eec70853d3832253b29bbc8c11152096c1e49376a68318a42d49340a7a3031495a53bf83ea0d7c90e539588464e540ff53bd84a2059c1c453bb8fc20efa812c9350332409414053a19f6e55448305395a48a4fda9c9d57110e722944395389899614529bbc39b07fa0caa9bac7bb0ff14d7603f8280a6af1a249095353886a4ac416c955911a54cfe3378660a64f1f2c1c3531b82b605b401653118f960e2271bc7451c6d4c2633e92d0a5bf0f641e68b9ea5bb0f5c1e68cd0a587103c1a052a3a4661172949c43707b237bc52b5287a3321172932c4910ab1496e1c48ded0bcd49262169326a333482410d515987ae0f645b850e78b3e252a828c435086e31d2815c42b081e0db4185502580f63e6a4a0c94100f6041a80ac0c51c193fd61e68c829fab103c20284130ef93f165e1818d16b93ec6207840507093cde12680ad05a93c260ab802c9e0f088c91581b69b0f2e7c6c3817b19053c163e290e69e030d843dc4eff870a0e1c02982569dfb2a3c54986d89df319f45934ef386be00b2722c669092239142f04ef1a59e10f4a9f4eed8cda0832775ca1b07153b9e3dd838a9d071f7c7414ee582b600b2771d15920f53b861a08ec706893b7e290852305d53b6e28993bf0a293b6622787df0fb21df691d877d08293b5e21b843319053b5602793789d7f10d475f4ed182ee09641cf4ecd91aa3b2e90588f49d8f01ec9c74ec5a466117a761c3ef1d83091c1674ebf886634f275cc36108293ade0c68214892b12543e487049d6b1b0435e87e49d670c4c1c54eb192ba2222757c41524760b8c36c4e8b88563a2a756c07f12813aae129830e9d5337bc9684ea7a412115a751c05109513a8601181b69d3f1f2c8734e9d84b63c5c74c905e9d37145c9f3850e9d3301d413e4e9787fa0cb274ac4910aa93a4e05e82ea9d1f09441874e8d892218d42f34e8b861a3a261b384149d0f1a2422888109d0b05c41064e838fb21b626ebc66b1bad3a0621992349cff20dc22d4e7da7ee05143dd85e69cf71e1c3a287a29cef19ec10d4e75886e) (ReplayFast.packedGroup 6 0x184148808e8c0325dc30053178e364c5a53ec537007a29f49db52a3a54647eab7bc6630bc15bd633485e0abef01d4140542d803a57da926d42d249a123ab79c1790876599a906c6630c4a4832759c42b048e3acab78c68d24b24fdab77c93b10de482c7068e392c070314b0156ed9a264e1410c54cd86ba0f84a6656eb92ea51aa295c7c50b3e19cc34689391276245c90585bf0ff21fdc1fa852b11995ba622d92c70d295b9e39084c2a513041494456e580f62a82adac67b2b69161e034858699270a4c6494eb788763adaa29c3e728a54f4e0ac93d28f130b9c3c446a98cc61aa2b71c03f28595b862139044880f104c002875b080e0c42b6fc035209d0c5603c83149bc3107c6f056dd885a4c6ca03838aad9b106cb664f3d9e5a3cf2a56c6f329595afe30596beadb73d6426d8f72adb30e142ef8382adaf10843fc56d5883e0802b69d2cd17dd5b4600d801101ed4fbe11a93eead9f383c67d56cda6d208029e3c157278d3d167a2828b22314ef637a93bcad971f1450156c98baa0e1ab63d24525995b1621b8a56ad8721bc70680c508560c442078dcca40b3734706840f24094bae21b92eaad8358ec1df56bf8102132293cd2790d255af602884a49d47154c75142e985d21d627a4cf4909455a6eb4c937b9eb25a6c7b94f3ba6f63dcc1498f3aad77196c32885e4ad73107c0ff56b7881210041c256b582c607a2b59d2c708bd04f609e8174ad630a2414e8f38ad3b08ccb4e56af8c6a1452b56d45d0a255aae93582d29d0b10b474256a98a6e2bd26d5c5ad1b555a9e78b907b0532417ab3bc3612ced5a9626f91969ccf07cc7334ddd883e3772b51c0510bcd5a8698d84609e67373449d4f319e663cc29dec051094d0dbe2158251277a0dbc1c1569f88360802b4cd6992346134c8e0569d846e0c32b4dc4d11ec55a6626c84df23155a5ea248558ac7f10b498d94072c7d4f1e2d893c6ad2b4a8425088210dfe0e22b49cf45052a4462b48c73b24fd4b6e37c92db0ee55a3e37986f707094dee14882ab2261448e37a84a69ea34824aec4f4980ae3d221b7c42b06dd3cf687a911b05163d1a799d1231e7a0a4c1548f329e7b448c79e828f1ea11b06360937aad1b10b4a038387070a08cc98d4f2dad1a3cec1448f2cad1b0a7414890eead171074ad4568982ee599a142c72d26420a12b38c2332ce101661258058ad0f57e407b568598b2383c5e6568381ce00b2b40c35d0777112c1dd4dab86be36aab3fc6fd290d4f1e1af93c69bab1af46ea567d886e1172b2ac3772ca959ee3e48384acf30a6483056778f8e455aad0d5a10ee550be0b5942ea94f1744a5349679d0e11444b38222aceb0e241c3842b04ad3abe2158eae9e130134784567391ea3552b38c235059559be07b812ea6a70d2c9a94a2fa36a473c26c8f6a945328a42c08a2e9e570d3479554b7885652dab36c6fb09413a8e37d8ea2acd71024200838aacd30d7c1c55643ac860f5c1e68c44a4f349e410c56678cee46dc10c5199886e4662b32ce8310213a261b88e889ff70d747fd56639d6a4982b30c1e106ee079a8a1cb63079a2d9288ec60d04453d26215805100aa3aca189c3ef06253d0e207840507153cc67a19117223a0ab47984f43a2863d2414b8f42a2870a6414a9142acbf1b242d9565d86be59728eac7c523a959760ab8142acb751741c55659833618bc30d565780f201ecaba5557819e1f14aab5655a5420de42f35653885a07c4779d23b1de61052b28c077025941ae191831f20d5593e36486bd0f9554c611982392a61570620e95c128d5490612392408a9f03ac2a755318dae1b14a98564d91ea107491a4f9f9f3e0be487a564b8cee10dcb24c69324f2086ab23c42d03e21b3c7498eb8ac8b10f47035643988e0f4463b5641879a315a1cdc439073558fe106802d0c9e050a621d63f18860d2c620563f869a0d3c62a563d8cee559621b9564ac770e1c3d89327ab9e4c9ab1cc8ff0d2958de39987a2ac6b10cc3b28e2a8bef19cc2fb5633884233b2750c01b1d4158c636a86cb0fc958be92b8e20ac5b19ac700562b9c1e48ccaec561b814e04b21fec21d02ee0ff2af3c42310de482c70687fb018a586a7e2c3d7228d361e7e28d86aa8b1114aa24e178cd6385a2a6c0370a99221e048888725c13f16af38fc4ac5303bc0b0c1610409589e37b90d8814b0fb412580a505953a5e12d83d11d2e0e6aa29c19328a5589690d8982ac47167c465554587d2551207ac42f01e9588629a87fca69b1a1c9b04267845a4d34133561f883a1feab0ec08503914cde3ea87f087fb0ff41aa93370655586e3ad830eac331f849b15617a4862352b0ac75b0f761ff2b09c249014a0b52b08c233046a0b32b07c363077d58363c38340ac170bc443255b78e8a1ea2a14c44b285155ae3a284910c6a145a961c4492b6d0cd6137897d0686103c19a4ee59dca25f210bc21702ee55ac66d87ff25853b962078cda90e33b94438545386c6336a19bc33728a5118e1a0840508c5582613b833eac0f1264af656058dee0c3ab01c75b0ab149962c59264ac031c8c76355ff91aa57f6219845aa487108c437920b2485392e21d8e4aa487383492187faabf7110423255578846555c70655f9809e01341c142fd88320bf2afbc01102e957d61c38053070957ce02382caa88f092ca2355f1889a))))) (q (q (q (ReplayFast.packedGroup 6 0x243c5224afd887240b45654aa58ca62a92540cafb11aa21ec21186d10d961b0c36a92cd1dfa2a040f9890f15e22a96ad7970708b62b2c21a921f15652a064e88b310056008423c8a4503665b140bd9035102a2bc2527c679164d270e36186d50b6a1f2c23c87c5214925ee315862f0c4e2744adc8b2c8fdf143c3f7857d15f624ec73e862f0c4e2c74adc89c28fdf143c4bd893b12e61fbc527497b8a1e482ca578a4f1272251490388370af211e44378e0d018a482c71c875b0ab2143ca578b0d0c4e2c4431a89bf27ee108c23d8b0712f615ac2b3918f232a1e4c3ff918d0fce464a4bdc75b018a11e47098a3312f62a9408b93dd1fb20bdc540497b921e2b5c1ec92ec921f114440a8469884a11a22f7c06d0a1e28ac2bc897b14261f3c52789391276482c71c93f70dd611e44378e0d018a1d6c2ac971511ca2574586862715fa2c443de8d130c6a26fc0a38997121e21244708041127a20c4434891f08de160c78293970bdd3c16063875f103620740bf84b30fa217fa2f7c57908f221bc70680c5241638e43ad855924c607b423d8a8101aa02c405996c30aee23341e385ef0be21fcc0e48733010a144a527c6911cfa19d43138b1c9427143c2bc863114262c323e7cb2d163219a43e7497b945601b4529893b12e61fbe2da86c30daa1f2c435850f0af2108c23c94b12b72262c41a8e0d018a25ec97187ef0c5e2744348867513851fbea7781450f8a15e423d8021003211e473e8a4f1662144c39987f50fde0f1c3e687d507122b2c981844b256539f657e869092f700ac0108019004e57544df8a6b0c5e2c42435c50f0af218dc50995b9137d143e28785790d5a204c287c57908f211ec287874510d625ec4b988670e6614440428a65149e2cb450fca1f07b639f40a281ca9cfb11e42f387bb0fe9293eadc8a1f81522742509c6650f9d25ee2bc847912f521ae2bc847910d61a4449d897b90de482c53d8afb1c1a4fdc71c80c50eb615643e28b0c90d715e423c847b0a1e1ccc288847f0ce219dc33a8afd2b4618640bb87cd0e8a1f84435965903a2284c9118a1e90d702144e1886b07b60f4c527486b839221ac4bd87f295fb19d43398b2295f7108c57cc86f2416520c7064a7b90de482c73e8d1280db29ec0368afa937726ec2f04a2b8a6614c4a004563a48a38e2036c06d08f611e484e90ad0ac624ec437920b010e383471c86692d51158e5158aff0d2a1a442b18af894f728ac57f806d03f211e42da909d1cca294c49d86950d2215e433897430cde48a2529c86f2416344c2de93f6945701b43d78afb0f8a01b43d786c30daa1f2c86647af88f211fc33187af1377178c4cac7bb028a4e523d7c47908fe5bda036c7af15f601b436186d510261f2c78247afaa4e01b212fc6812451021e23c847f10de482c68993f7028a1eec2f4406d810e17b45158af52e8226540f6847b08de00ac0108019004e2bfc348893b10de482c6898e0d1c1e4fdc71c81450072031429780c914f61eec3ad88bf0b3e169432081bd02a63accb6193dd10ae4fbc0ee81d500da206a043ca2b15ea5d044ca81ed08de00ac010801908f2009c57e96ef15fe1a4449d886f2416344c7068e0f27ee38e40a28039018a14bc0648a7b0f761d6c29b87610eba22fc2dd87af026a22f457d892b001e18a44dd8eb327ba294c9f780af010e097c79a5741ae8a2bf4b779740ae8b19e457c56ef8c5a18944dd95b915f539ce3518e732e8d28aeb7797432e8a28ac0f997472e815d1633e8af8ae871f3c332974195fe19d457c56efadde15e4ba097452e8e2bfc34896f12e8624ec334886f15f616f468957478d2e1a7491457458af2194cba18aff0d4639caba1c47908fe1a44b78893b0f7621bc68981450b7a17a457d5741ae825bbe23c87cf0cca2bfcb778690ae835d0c57f86a32e815d0e2bc84790d2a5bc449d87bb10de482c6898e0d1c720514062875b2bda1f1457d47cf88fa11e43e785570eb60314a00574188f242a2b9fc65b0aa95cf62de848e910f1ba4443573b8f360c3a1d1c3a707455ce61e186b70ecd4d5603a9354ae6f0174270808eae6b017cb9a4ee980c600d47745735806a070c1508090995b14cc65657158dce5c52b99d0c92176135485657318dd2519ab97d2a101da37b2353c6630d4d5cb6371829f1c4925c638d84d712e1519e17a829b25c137c602b8df128cd48d621192351c714ca614c870f26515cae0ee80ae84d30a640308268ae530c842af541f85220184a0f96f8ae4f01a42b39402ae2b00f4b8a57258b3e19e4b91c51b12455c860318033038a0242b64c037204123b62eb96c8896f23b425b571f8dc2137c9c3571d8fce4372994c73726525be2b8dd2f3172e0f345d057198baa13a4a2457178062023ab8ac5370915515626f9454ae27182c786426786421d241334e518a621b9c7288588ae231c6c14483c3128e1acab87c2f525c13e7617a8f9cae1b1bfc90644b9899e14c437384b90002122ab85c7210e8d3f1e3348fc70bd109a6387826890e3053443895aaae1310dc33b92caaccb111cb325707879a57f2b82c14d1a26241c53557038d06110c11146ed806e1b9c2464245807e1bb4122488785ea0a7444356ffadfe471ab80c3c301a2212444a56fdadfa471ab7fcf7709a646a2b7ed1a9099e475ab7dc0eb0ab13b4e01a8ed2adf3) (q (ReplayFast.packedGroup 6 0x1f2c736406d88f608aa01ec47b00da00f4115c22b08de399472f84cf0f5d11be237822b08fa11fc247855d0d321a7c330455d88f626ec4b79732891f11f423f869b0d421982237c8c30f5e4342115c4792152396c4bd909c807b01b4266847b08f217bc4b7803d2132426c84f84d91e364274247855d0d2a24ec437920b1a264fdc71c87bb045607743f6908684571d6c01c8145018a11e423d909908de008400c80af024241cc7dc82f700d202c44a3822b104e051c75989aa845708b411588e48abb123c01e847908f6426403685ef12de427c84e84d91e36426c266846f004200644cc812120e63ee403480b1105a02bc4e889470aba3fc401c8dde8abb0064010806d099a11e401e847b213217bc4b7909f09b23c6c84e9073105a02bc24780c503f256042ec855c928f22644468dfb23ee239683182b9209520b623c81dd014e421c1548a64891f00f423c847b213201b42f7896f213e136478d909b02463e4201ec06d0bde25bc41684d309a242f4791812300da17bc4b7882d09a23e5486c90bd20f600f417b8946807b01b441684d10bde25bc2698f23217a04847de90d91f2a270c01e802b0042006401380d110922394247893b0d2a164caea448fa416294c9fb86eb091d270e29b89478f3a434a416c06d0bde25bc266847b0042006485590af09be1b8478e90ad105a42240ee80af0246048414382c3057a41d47c98fbb209a41946fd8947281520b6036847b0bde25bc85790b9215a11e441686c308fa1b544e187cb294e1fac40090b6938701b423d85ef12de42bc3f690b492df11ec4b790ab0f3e42e24b7c96f099a134c50990c71e521b0c36590850e8e1e6c14382c9058e0b043ca90df212e417483790e30dce270a509c96f09a6133436586c30e8e1e4c143879f0f32430478f9077217e0b2416382c10dce422c82790671387010c0378dc928cd25be23c90a90f3e426a2f7c06d099a1b2c361896f0bde1d1a4ddc4cf215917be036896f118611ec23c87930f3226ec26e8a2b099e42c478e907521661b9c16482c72112408c02182f50bde519a4ddc28712de11ec23c909920e6428c85084d70aca1c4c3a48f1b0582418c4cbc06f06424ebc9b2496f88f611e44b7909909aa427a4b7c4cf09b642ba461c47b08f242a426790b88bdf3ac49cb45bd89be3d822aec6d10d961b0c015802100321b54013855d2baa16f44c588351a26383c0a28efd0856091ca36922e8b7b1b4436586c30daa38e4966875b28ca3bf22aec47d08f211fc33485e90aba05143ad85638ac6344a2aac35d08565442287d6c71c1d021e1178231117501b604380b30aaa2cb42f7850f00da53bc59686c30daa16f43e590c280db166403645558a1e15543d7ce731cc225ec86345558a1e01b42cb90ba810f01b404386310f5d021e059806d084600ac01088c30c6a189c4e88b310aaa19343448087148a06cc43d8e4b2526295c5658af108620f7421284651002509a2aac0210aaa262c41a8e0d018a002c03688c30c6a15544c588351c1a03144cb8d13028a189c23e9229294e25ba4cbc47d08f219a42c685568aab01b423e84791c721d6c4cb858d0aa9265e9fb87bb00da143c2cc89971cc248a24cbc06d118618d431385d312df17bc00c802b004e008405995d5132e23544e88b310a1e01b421186d10d961b0c36a896f137621dc4c692cd13863bf452281b3154a16640bd8af1102a40e24ddc5ef003200ac0138021016657544cb88d508461b4436586c30daa383c77e8aa52a6e2bc24b7c65316622744b18896f156626ec52284230da21b2c36186d506ba270c4c588351c1e3bf42158aa5070e0f7457849c38da21b2c36186d5259a3bf4552890f15e126ee211929315e210f452b887b084a25ce1ae83dd1b9925be36886cb0d861b544b9898b106a383c4b749738da21b2c36186d5259a25be90f8efc9187270c059806d084611ec23c847f14f621ec46188d5137619344b98b310c32568c3f08177159625bc522843b043126ee23c847f137525ce2f6847914f625cc43380b300da1b2c010859910d63a6cac88a650e66021450f49c3938602cc03686270c62284a4e1c0b300da108c23c87af14f6230c46a89c31427293c59849c38ce225bc77c8a4492df568c0bb847f08f618643e69659035a2744565845107a60e7cb838af10ad2045c559825b24062992059c50f0d2a25bc059806d08f224ec437920b1c1a38e4062875b0b1615624b7c5ef12de24ec4cbc86f2416383429b8e3892df143c34a40b38a1e1a544cb85ef0a1e01b42378479127224ec931891f10de482c5298d131c1a4fdc71c8b0d00825c543758a7b11c2239431a862712ba21243de89bf1622051c3398b071e0a035405880b3272e15d2435c47b08f250823f7c7c52de11f3e0a28d128bdf01b42cc850f08f2426a287c06d0bde143c3e7886b14251f3e3f7850f0af2270c3e7450f8fde143c23c89c312de2cb48548e5b12f71a7c34c922892df143c3f78afb12f6235443d84230da21b2c36186d508f211fc31a863116622744540898b106a344c7068e0f028a031477e8b270bd225bc57895af2e0e116cb628acb086210d4522835d156607cc90e496f93a22cc457e896f15652c9e21589d1166211e43298aa515e22bf4559921f05be11045659631245e0c2c74487d5266645ba57ecafd14ae) (ReplayFast.packedGroup 6 0x5b524b7c7d51c4124062688f7a9187107c17b8200905b045c2b446d5883a4b22368d6c5241256a2361c41d2e111a6e1ae83bc88ff13647ab447dab560534875447992721a3209cc8fd127d00f62568570803300f423e8019007a07c409c8479146653ac3358b0d11ea262c47f86d488f3006433b84790cd62c3423dc82f11e911e620e81f124521a145889293243226fa09cc139003200f40f8847929d619ac58e841d11ea262c4c688ff106e29acb838b232b262afa23cc019146e19dc21b8691083a24ec4a2920b106e23d4a35970708b62c743dd8abf078e572a237c2df07ff113c4dd4139807a11bc0f894eb0272006216ec34f2bb104e633a857d0d2624ec905851b08f211fc20e88f528d61fec96687bb0f7a1d7409c8a3d02e217a209cc6750d26251441b97071272481c47f81ef086e592cb848219259e56a446680fd07ae04e41a888b111720b741ff446f807a11bc335857d0cea006434989391276481c905847b11ea1a6c4e3882d147911ee00c86750afa1a4c49d920b153e1a6a237c03d0cd6146c2be8675003207c4349893b128a482c41b846f08f61a6e47a92cd151511ee20e88f52e0e271c56283d9243e116c21a8aaa88df15a407c84510c9a088c33a921308de1dd4480857484bf4b1c22d403d807a097c00c847b141229ac49d8945241620dc20e88f528d65c1c50187bb13d205aca6686c308561a6c4fb447b84be006423d89e908f21074b8388d52416230a23dc68508f611fc36848c391ea51ac50187bb0c523902435c6750f5f15f434946d18342379a12fc03d0032267c20e83d90f5e097c33a8691128a20dcad486d103e653aa3d7c01913fa194c4cf83d9083a19d4348893b128a482c41b88f52e0e116c50189e9086a19a44f189f7243e15f4a6389de8dab1a4433a8b068033576c00c46d1807a275a00cc6d1144e07cca7587af08a21a2456f867500321b54571886b13de11f456b85690446146c29580f915d61a3430689391d0e498c3ba857490d7006456f86d515c619d43f746d583e61b54a7546d195be006433a868d1272481c36881f108fa2b5ca638a77153e26e4b7992cf1572487c54e46d58cd61b4601e89ee8d8711e423f86690bd1009e225868904464df41d6846a80330064368847d0d862afc01389e88d87006423e902d0d8627ba368c03d00321b4423e89ef121e5bcc4eb46d18032576c4dc921113dd1b0e0138ade8167060443840278afe02ca00cc5790d161b442228815004e2c1c2bf8af5003226fc8168abb121e1b0c51940278da2205422285810afa49a405989fc803349a400c80270152537cb3746d191862b5a361d6f3004112162228414805719a40b585e8804300f450780211bfe2cb2010caa515e2008453283d7083a25bc3e294b1130e263448c8837244e5c1cad48b311596564c5224021954a00f45078a13004205c44358aff0c861212010c0190056009c010803d141e11f4aea8a530d861b546ff86d11659284e507816314252ace16c8557820a3bc223ec47d08f219b42c980eb0aad2a9601e953b141d2a4e0758e8493771e1c1a2496f9376051436186d515021934335866d2ba62cb421686d18f961f1436886c3040a03a44b7877321b52a060a28e3a94f70f7482b4a53885a26ea4cbc425132d293e228958a943f1a243304a1395e244245098acb08660f3458c86d10d861b5454f8dff152625bc3b98b2d0f961f144d59187069e0fb45324a138daa0f841ae842d1bfe4c9a435c59910d527ce8448f1909b2423a4e8c4d31e45270e3e289aa937700f450749ab883a48c2499c9331c2126668d085371f49265e1ae83dd070d25ee20e948092df1d9454949658afa531a4a3c9070d2923961c581db070920b632992d1259e2b1490f8aaa8f5f539c5788485159e1ebc4f7866b0cda2b5c2cc882d118715f456f482d95c61b0c36a87cb23a91ebea738af1090a02ca365c59526551a6e96689de8d330a7c14491308abb1ba4b8744858aba11ec23c86cb050e230c242869b058220b43d791272dfa465c34d87930f321a648d285650e9225ba3d7c8c3090a133c85d44858f5e1b2c2ae8485058e4444461896500de23943d786cb090a251c1438479235247bc3bd888511ba4d943ca91f092cb1ebc2ae86cb090a0b0489b48e5a2c21ebe3cf84848ef70bd43594485928e230c36582870aba11e43d7897b23463f948f386e711ca1e5c8f4915d0e261d242b783231be625bc3bd89652262121494f82bd05724604a33910c92f7230c268847921391ebe090855c8ef7479c3a4828712de1dec89889650572256c3d7939692df1c4c4cb49478f361e74472d1ed1186134423c91a8866b112c19a48c388f642b2365c47b0d9642b2416d153099e4522365c4cd0d961b0c3a384792192134484e47afa21a0bd48f346a185e63e9a34dc69b232e13448e7469b89aa133c8d14699a3a6133c8d34659a292134c8a745efa2560aec882455d88f211ec2f7855d2d321e7cb7f45ef8aba17bc3cf847b08f24dea2f7c47b08f25bfa2aec47b08f215747ac8f63099e3daa2aec47b08f2157426b84dd2315157623d8479232e134c8da448f8cee10ec93c446f8d961b540cd95ba84bf00f44fe422b889a0892036c03d0d861b54409806d0cc6199cb658e9e80db00f4036825f03e227cc2ca81f10cb21b0c36a93392d96))) (q (ReplayFast.packedGroup 6 0x488ca9389fe93c31a04ab449db9006266c1ec841d1416276c502929314d6274c4a2883708b610d488689e093b7200c505899b07b2107411a823913b62794524844b0fc2274c1e2843702ee3fba4edc8031336282c4bd88db11fe1a4433a89f8926b19f44fc48039006279421983cd23d2276c40189e5046605ac1c487bb1269276e40189e5083a1b3436b8a33140a1f943ea970711a6481c45488c11c96274c34491d308a23a1c3ba880313ca10cc1f6842b13b2276c1a78e9721f22782911c7c52dd5420640986a89467107440189e508660f3451981770336274c7f78a0b039e0f34219841d2e0e47a446a920d24164dd27f7c6771bdd28ce40189e5126a1eec3e289ff02d618a43668a330bce2c8c0f04935883a51ac4c688372e0d200e4018a05034208d411c823307c255d4200838302d654c2401c2350472200c4e983e11269200e1f088029fdb539446a4aa390262a8a57ed46b24b229aa401c67b083a0eec0bb84371bde0f5c89889d886e7488c842908107da0f7c1e38235046e007c82f8fed1caa0dcc9cc8fef13ca200c8e9908315fa0e5c8074fef88be3fbc46a5223a1020f7c1e38239046605141c584172442411c22f88d510de482c9118e0d1c720be45378a8f08664b2433a8a82a447282c4f2843313f219d496452219026421290ec62b0d59420689890852c2208cc1c49081119241e2840d6110f3e1e6411983890052009400b801f1db205d42da8287208e420483e907320ee1ba402185312499424682a8f8b1f2d4126119907120920bd4b0890970f3242427c5d1051f160bd47c6521bab7e116a8e9c1f323a543de0c690f69f77106c7dd4aaf951e0d2c5574a49889208d411c81ad1491483e33a86909bc30d2c6f051f18cfe189435251ef8cee1a428f4d64d13fd4756348867515b5443611a8237089a44328e9c4512475469e3068640a3274dfc743518f8f0e0d0a8c3c45b22df53a43f951498eea1e9274ac58b1d29443608b833ea1df43bc149910c937708d411989ba85fb26244c688a5106e0bf41fc8458a263029cb38512babce57fa54ac433086a2a52825d04b08bd449e8cc845ea0ab441482a82f320f9441617c82f7208d0eee11a823907752176732885ca1f31e1c40850f384de4aca664ccc90afa2dac62696f3199533265b48c4b2de6332272dc3451cb60cfa6f7cdef043143ae15c948ea1c70d741f08386a1b71a0c77c50d3886a0d2cb154fd39fa621b2866c17b2ccd430e2268117043d43063b29022a167482496750a58696260a851c6f324c140d608780189e1f10a43338f0f206a1182835c2252a9a375a834c5b1034a1872831c023003a3b6282bc7dd0fae1b62826c4ad09c9412e9638690a06b5c0c7b08df4a0471074a7e845c9fe31a0440b844510193fbe4378d129fcb1d6c8ff48098d0a20227ecc3d9083a1b427eac86f2416344c91087f89fa7481c9674fcfa5124b3a7dec41b07b23eee9b495aa9f7337b41bc82d29f4b00d414580611f9e09aa183c303060e10527d1c03509ae508a7d0c71f0f6e1b627cac29126c93e4e01b84dd00c2372a7c8c2f701a93d8605b804d00313d66200820a9eaf2b14b034f55871237b4af64f45807e48f2588c1bf16213cd603e9298917337ec986948481170174018808a90c704dc1c888b910c6063a784c21b131f344c4c78e0c9e0b1074a58921b12f53bf633f93ec9df319942c886aa9de7064c0ce8ac49de319dc93c4eef9ff61f9200cc019241d3bb600c96649dd30064b504ed980325a32769c0192db93abe00c8eae9d630064a034ea7803258fa74fc0191de53a6e00c96529d0700647844e7d80324c6a0d4c019035139ce00c8eec91bf006446f477d80321df2736c0191fa9399600c8e829cc30064a904e5f80323b626ebc0191bad396e00c8eee9c830064a8f478180321e0271dc0192b31388600c92749bcf0064ad24ddf803249da6e4c0192a1d0c5600c8314997f006498e46d980321b62016c01900592cc626e95bc965b48f44494b27a52e1b1c2934b2380ee4fa258ec05326052c6602584a2962300d402f8090961b01d416093b291c71c8c160948e864b0c944719716960f01847694aff857a5caa57ec3df24f92bd6386947695e3135c7744aeb8dce010c17a930495c70a741a945e18b5218942f04adf8032111c16f835d243e4efc0fb84072bf200b4b2b960895af103c2028382959f4f746f64acb853e0bcc65f4ac580320374b414abf8032038c987451fa0223c640df8fee8017006428f800a800749b400192fc957700549a84ab995722aec7d185311f412aee29a8537232d2ae68e88fa70a664692555d6a715563c8c148906895570aac1498f14954b0f849fd4a9d88365c1a545c35d2d020aec1c24a7d822e563a53dcfd3127529de08b844d24e5299620e933a94a71a1c1154a45815e04ba51ec68110111536150854c946f112c4074a338d0a5362513c0f9144d27f621f89fc865341b487083291f81289e8358fb4942703a41854a0f82f2123a504c14503fd280e20f95aa93fb0f74a1349f7888a202a4f7c6e714f927a626a84e11ea9278e82796b11e8901b680a812a804325dc9124019803201b401049df9d4e5b124ebc12b01f2381a4e3c425208926fe2128a7a937743e488a829321e524067af89011ed108ae08b822a93730314095499f90de) (q (ReplayFast.packedGroup 6 0xf0c85386ef006a003485b828904d63f0427890c50a9a3e4c870853111c11f061e190a70dde00d426f93288e374374870855f8f2243121e1c03500c2003485b82890786435c371870f0abe4d946fd90e11f8251cc26693288abf00d444988dd253e436c8fb855d099a3e649c890dc8787433c00690b709d61bd439080350512250cb5f8ff920360cf40df883b0c2a4a7c80690e084d70c7c144826b0aba43741e190d70f1a1e6c87090c509ba15321e1c2890e1e137c2af88dd21b509ae0308885111a237442093651bf6513c87090d709ba1e54862400d851201bc5548e1d001a3c9c26b84d3218a429ca1d8f9905e61e5444890e0801b387400690a7099e1f02006ce1d099a2aa438d806f0512012c6f486f5094e14a42da90cf26be23248728ff9007e5b8c442888911ba21241e1826b1f8204740388f9905e60354006888b037a02bc16492f09f5f1e548704e1d9c3a3c9c7d787c09c3b2aa403790f3218a38747cc8a870dd2153486e878d21c143ce01a8aa90512226c8708b0710764a7c8064e1d806a2aa41448e1d110a157486ac79b21b9387638d88dd078643ca554d0d70dc643545548f27006a4ca2554d0d721aa1c6c7d790c51552387286ad0d709b2135479387c18f82431270ed0d71c3a13643e08f269c3b3e6438d828921aa3c9c86d88dd1c3a43ce08f8fc0a1b71b8c9b950d58dc61c6c144937320c7237408e8dfb1f813ebe38d82891f5e3f0483190d7155241a608e8f98a0c70a2444d9035a1c21e4c874500d8aba23863c690dc8f831c6c144812302423e647e082f300760f0cb809711112614a4853929f1bd224bc86b454d960e4c3478444b98e1213841a99445216e017c80d93cd0c16433a244c7ed2129001e29887490e12136c37084710aca153425c90211c16122447780070082416c3e08ff90ef30e04872454d8aca1d2447089630ef10c96192854d1f323d847fc4dcb8a0214348538f270a621b9c01b80631b953fbe00892988a7f1d9429f4fbf8d02198c3a386310b2a204c3524f598442087c3268f588a8f129425385470a82171a7dac015002206da7d6c04928252aa614f8aa883eb07d46e4840699cb19d43398ce49f43106c96441a18d0a06827cac5932df52bce21c8af29d2b19a474a4f49887643da551c0412e7916f626d85bc83430684b0c47438e862a8a79bc66323e13c260308f949e0f08e47d04efd8c4a3bf2774c68720d13a5e22790f89cff005483145e18cc61782586c50d161939b615e93549c631354b934dcf881639b2279c4f327c909861168260998355347834b1f8cd23302584c44f2ac12bce1a6937686df059c1b74ac1acda3d2255bc42d1dd12ab61e994a295470fb479b4a87807638c20f5c2a103d5259e344896695071bc4a564a6f87da511a524c68520ae20321b2c3650f7128e69b790350ad1097e12f8690944f0d8c0c9932e941703b4a2f44858f2620420d8c1b11416109cb4e875b000a08dc11c8484941706c411b823323fe06c4513875b046e08cc4d4880314165002519c3c71cfd289e3ad81b1144e0314a0080e913d5289e0d8823704660c2c21581b0942708dc1198e0d141703149164a05abce516a4d4c42f142506c6aed8a730362291c1a689a88363281411a81b1212e5844830879321260c844d4c58f14d106c60d883df14dd06c61f689a9140a576c5398235003e00a4012838f0866163c5348a0b142e06c40bc900d063e046c7d64a0b802e08dc00f802508a2474c74d84171506116c0c588db151e23fc9074a05878e281489889a8940b0f64aed8a7293ff00ec6e792e093f3289c7da8fbf06423eca4f2c06b26ca43849a790d4937708d44dd89e5223e0a348b249e585120a7c89d49cb8cea4b2a2c7c235046e163a4dec41b254526ce55b84391531264e3c88342932307541f7458f889e58321ddc42b0705062e40183bb0316539c31289a1078e1b1436b87cb0052005c0ba89db0c56129c2c7964d0f8a10dcb7587cd1325163e4c8858f136648d4b0196cc936710dc21989e52b262b024d0c6c5002e00a436b823302ea4c424c9c3bb100624d44f249919612143c54346af8836486a1ddc18b036718b4a73418b831606cc4014229abce21ea0d9c8130d9a1b1400b801f0b36539ca8d9539218e18dc35784c9215242e42678a2b15e5062e401818b23a606cc21589a9102627844d790d321b626f20d9c80303160f6422886cd0dae204c9be87e526de0eb484b418b8d02204c4f0818b07b2062c20d81ed0d9a08d4114801f0dae08e411980250366264c50e84352436116cb6692350f761ef446988d510de344c0a28039028e0e2c4ed8401142e203417882f9018e49bc08d87e510ca442c9fa8827071e0d6a0d9c41b0da256a455688d3240e4b3c58f418b8052007c0d9841b045226444e589a1086e19ec1dd95a92c9a37bc46988d5030a062c903886f1e110eee1e383cd077626ca4f2ca392b7226824edc23904664eaa4e9c3df21e5266e1c28995070524d6409937c900727e450289351492279421981f313b61a04401899b07b21b4c01291e90c4a198c2d486610a4e1a04551493593f228144ed86811006266c1ec841d13a610dc8f486250b5224d4ad488d3240e10dc6f792d102ee27943f0861c93f3200c4cd841d13f24a4c4e949f993b61a04401899b07b21144409880d0f9a) (ReplayFast.packedGroup 6 0x215484a40938006416c0008fc100b6435c7fc8e711e4e00cc0498323216e12e426684e128924a8486290cf0b9e1504a218f34897341b479390d709d612e4273872721c113ae793906d21ae4ca436f86dd21ca43747dc8309025d0c8e793809320da016c86b82ab1ff200cc26c84eb218a226c99490e10dba0c8c86e44eb80b6435c26c809320da3fe401984e721c21e444ab90dc89cf1c3c190941e856f047c7cc409380b6435c7fc80330126437415b8957216d0ade02d90d7056e4384384809321ba1b74155800320b600047e08ff90e5e13fc25c8737218a2554420803e856f024c86e805b21ae000c82d80011f823fe482c82b7212a139c85b84fd28e5139e15584d90e1a2534b9044b989ce4d22049c093074f4384191c78f21d1024e02d90d705563fe4019800320b61c24191884112aa024c86284e106a61cdc85b86df21ca5c64867409380ae024a191c05b21ae000c82d80571ff200fc862809389f6433a01fc2ab006613841a9833d012642dc80d81c5289a4252001c0011f82016c86b8ff9007e0034371829f20da000c793854721ba1bec1918953253e47dc4978f9905da154c08f9325218a12e487043239e4e435c14f832309d642da191c00d20da435c14f823b0e5e13fc191872f00f608d482c90ed0e9a0b541d3926f0f1e29222a3cf27001a41b486b829f007e08ec2ae888d253e21044a984eb216e1cbc27f947716221c2480d90e120b24f3c87644ff899a4d22275c4d915e9000e006906d21ae000c94f895309d642dcb96888489d701ec9b54003a3ee41a2000c05b21ae000482d86e3053e000c2758f2709da13fc85b90c51c624d9c71244eb80061334000905b00b6435c14f8ff9007e0174a278e290a8e20ec4208f9921ba4a7c4aa86fb0aa624bc176932506474f0487040038002416c006906d00b6435c7fc803f00060c5c19190e109d643742a485471e4d152602d90d72616153484a454780b6435c000905b053e3fe401f855d111a2104006906d067a0e9480d90b71bfa433a275c00120b60034836805b21ae3fe401f8003064643843948317053e1b8c37d93911f3202c48fb82f313fe22342948841094a0044025828124fe3c9c16a833d0752406a001cacb00063e62136d283216d000e14f939121ba157417a88b4800303e402d90d71ff21c0c0018001007200cc7cc8f2709d641b418f8dfb113223cc13690b71c62431427f893689d71c0c02b80f91ce20ae403a8df114364c0485b90dd0e5243842b78df30a8e25ac26688f32805000e381805701f2016c86b8e7100063c9c27582b900ea37c498090b70e5201a4870856f0a8e1334a01928511e23e649dc8a1b1be643722a3c2b925425cbc2c9812a89d7000c793870301f2016c86b906d063e37ec4498899108e23cc13690b71c62431427f8909254224dc86e85291f3202c47c8426d8e06015c3108b2309da1c9c950834304da13ac86784ed2e2513ae84a906d00b6435c7fc901b078207041c987ed170a43949af81e284db01dc16193a504ae36ac65f83712989000e381805700b6435c7fc8e71055609b40e281bf212a406c867800320da37ec44c88412e6e5be486284cd09b2151c85b86071e19000e1d482b7289a01fc13e938f216e0c5c383872909b2000c2b790e084db09b427590b709fb13a486744eb84da1334155948510724b9c4ab94171c621c6a136c2ab290a20e497388b920da4a8494190b712ae38c486e85492189016e7fc908300b642dc275826d1e4e00cca19906d001a0a4482d92a9289202042da901b037e04c419e883b10b2054a02dd08300b63f047fc8615218a50ec27e8f9900721ae483688452542238482d4845a8763e6405885290a92211486e46b9a8763e6405884fd001a416c35c92a121ba14a4422cf91108a258c3ca8df321c1185630a8501219d185602d85790c2a1bd442d82c12835216e2bc812c8c2b420c836800d20b604b409582c70a0a5cba02dcff90c2a01e4038807d00f6406c79390b720da212482d9083006604c40df805b0522433c28094490b6a222c84a82c5284a1c74870815310b64d92445c03312e22aa486246159ff239c444a905b287241b48418891058e0b1479390950066222c30a90349553222c30a8fae9123225482d8057219e14048418e71287241b495490b700de4de41768af121c22244147829115512bc638e942495533c9c481d72b212922567fc884920da420c44a90c5287613c47cc90b711c3433c179803f273a3c9c14e8063196a0afc84a888b12052256424906d219e15e48418501273a3c9c097829d272250cc86e90b70dd20bd4578488b838a433c4648ff890930034841454da19e4d7c3f690e484d713b43148f34801b003485b826b1e4e1534853826d21ae21247e08b0321c20c8408e8acb1f3121261358f27001a42dc2a690a704da435c2768289063e37ec56588951f3222cc9c8835105ea43722a6c26b1e4e15347e08849110b048486248498a9a3f041358f270512212465690689093003485b826b1e4e01dc26684db24aa435a2a6c26b1e4e003485b80770a9a431464993a321ad15361358f270a9a1f060918f988a9b019c377826b1e4e003485b828905e65234058888513fe23742999365218a0f0e27990e084d7003485b80350786429c3e090d70a9a137486284f104d63f022a6c7c121ae)))) (q (q (ReplayFast.packedGroup 6 0x122c9c3851b0b6e008202dc001214e00dc004906d09a6137485b90cf218a25b4278805b20350116004906d052a018400090a7006e22dc02290b7011a406c4b690ce811b011485b800920da0a5400090a7006e4ff435a8715091643843c690dd0a624314278805ba10609947e04045801241b414a80610002429c01b92fb001241b414a9381071e382418b893120364c5c98c85ed008a43743c683291d0e4ed2022c6790002429c01b8e6f0dce1bb4245859f2e4500d62cf8922805f016c004c001214e002414382c105760afc793905b212a00dc01784d309ba42dc86790c512da13c480d8fc1038609b4a42402f805e3fe400090a700120aec82d86ef05823c9c01b82bf212a420c1438235006a42dc0318a871f32023441d929f2e62011486e90c50f1a0d4c870408d8002429c01b944f2e6a09aa022c001214e002415d905b21060b047938037057e4254b9890d4806b0004853800905823c9c01b82bf212a420c15d905b006a20ec94f9731091100d60178ff90002429c00482c11e4e00dc15f909521060aec82d8287046a513cb9a8fc1203613c47b090c5195a3e62017c001214e00241608f27006e0afc84a82bb20b60a1c0e2802f111a2104a428fc1006a42dc27890c509ba07aa01ac4d32e4100be1508186801300bc0048f270002429c01a8ff90082420c0498fc100ba01144758843290a023414e84d320b642dc76e90ce808b420c02290d500123c9c0498fc100ba011401780351ff21c8c00090a71ce21b9c867850726b243945518b671c5e14dc269905b1f3242dc02780832605024e022802f00123c9c00090a7006a3fe40208e7100f6416427890e1216e134c031809321ba221c4f7905b286a3e62049c79b008b00247938001214e00d47fc8e71218a1374022909503d6416c049807b28e24c0a049c009025901160048f272576406c02f8001214e137401780351ff20104391808d107649745b390e526b20de482d8b3121ba433c3c684f52106438457190b680870de482d402f80123c9c01a8ff9038a06fc84a92bb2035002601a8ff90e4639c49c5905b005e3e640048fc10256142c3cd90dd05f20004853853700820344425888d26b209148724009805e3e6400090a71ce24e2c82d86ef00ea1c8c01a8ff920b2420c8708009218a142c3cd90dd0a6e4edc4af88e926b22a8c872400985e600048538009012500be091804500ea4314021802f01274e8c85b402f80ea433c2868aff015e39c49c5905b006a3fe4391909503c600bc286935921c9010e03a804303a6433a021c045015e1434867402f8002429c267802f0536420a01ac0350406431400090a7006e1374021901b00be024c82d83770702425487281c30dd6023441d925d091614c429990dd0bb63e62049c09304064314021901b00be000485384dd006e12dc0474043808617b4391807f056e49bc85b42b79ce201fc58e905b257642541d28001214e080c86284dd046a018c19282b71f8109b641d929f04d9010e101804284db0004853879b2106437414e877a84071e7c87440438002429c136837720b6010cb728aa11bb201d485b8f2709a6024c1614043808600d601a8f268087431400090a704da0ddc82d86ef00864aec80d87231ce2017c26e82b71f823b1c199908307460a74543808f1df63e6441d82ed016e0134101832689cf03e409644b98a623f34ade42b781f21eaa136c035097204b425c8fc1056e00d47939095074a09b400090a709a600dca27883925ce4e9c7d744b9856e00d479390950002429c738807b20b22c7484190e1074a416c25c90c509e21e6c85b90dd09a6018c389877b25d212ea25cd05921c20004853803709ba0d4c13642b7856e42dc27a90ce896f20ec92e8b31091343743cc90e8856f00d47938063099a425400090a71ce20e94244807b20b22c7484190e120b61c4c3778fa3150e0adc8624489a12a00d479383a5099a0b0c28390ce85873f0479380630002429c01b90c50ace12dc0474035961a433a000c001006a0b0a02bc2c7054500d601a80571e4e140c86743a5854e420a02bc00100ae0b0e86b88c9219d024e14e908280af024c02b83a5216d0a8e424905a852f2c1c82d40938126416a135d01b1ec23f02049c00106ee42543f6877880af13f401ac0010bbe43943f68001006a416ca2485d7219d00d684a80570002177c87286df00aa024c135884920da0af48418f27006a433c2eb88212a0a14a486e855d05ea222494f895d12a61d9c35b873684d7024c02d82bd052e3c9a049c0931e4e2124836826b052f1364136426b80ae00042ef90e5219e175c3e28cdc81270004736805b909241b202bc00100ae42541bb905b054a0a347938e6d20d9015e1438001055a0a8c14b8f2720b641b47d6816b28910006000908280074a0c836400184d642dc04980011f82016c86b8121218a135402d90d70006416c02b809300023f0403890cf0a060c8c9af90e50dbe09ac85b870d05861cda191c2870552240a161c00320b61c0c04990cf25ea16d428180011f8201c402b8ff912a6216416180af27ae06f408e901b1f3204c401c81528587016c86b8093219e4d7c872800320b60b0c244426b8126000c82d80011f82016c86b8ff916461cbc8368293219e1c0c591872f20da1884276870700e2015c1358f35015e17b430582c32036) (q (ReplayFast.packedGroup 6 0x8cc01682e5197e4f8414040078262019440d400380ca02c44114001a106001c00490d70002429c00184df1e4e134485b8077219e133404840078012435c00090a70006137c79384db218a134485b84f321c2420c003889312b643a43ce90dd276e1f02003c00921ae0004853800309be3c9c26d90c509a242dc003905b210601242798077219e1334006860b20362794836872f057243ac6ec8aa5015d003600490d70002429c00184df1e4e134485b84cd1b4d001e0018001214e002486b84db218a137c79381231f32420c00490d70002429c00184df1e4e136c86284d1216e13cc87084cd0dc2502c00682f3111241b4459872f1d7a4d247e04003804241b4003802f1e4e0004853803700862554420944f1f8201ec0018009008a144c28b872f007d01162cc80028087010c86e80070012435c00090a727860e9a021d0cf004241b4003800921ae000485393c321c21ca40178f27006e000c37087370e1a42dc2778083218a5b244758843007f023c02f926f0c16406a010c02f1e4e018400090a7006e001c388800921ae001c010402f8006002486b802f0e1a010a017c00700060004853800921ae1b8439b895125ce00fc8628de31f32433c27b90b71c6200ba01fc03f0005001e02280071e4d011600490d70556420a003c00921ae034400390dd00ae41b403a804521c20a1c00490d71ce2286c37e80492cfe420c7cc930110c20c0c154872f212a42dcaa883a3250a3a6419c8fc080af002402b90d6808b420c143800921ae39c41558293053e0aa4793906d20b6425402488610505001e00490d721060aac149829f05523c9c836905b212a000c7388371050643840038043a16e13dc86740078006001c862803f8a12433a003c00921ae000400390a680070114793803f21ca000c00490d7055a0a9402190948007018c85b80030002429c00490d70dc21cdc4aa8841011a497401f90e5008a3c9c01b971f0b6a513c7e0964f269100fe01f800921ae01147938001214e023492e971f0b6a1fb45b390cf212a43a47fc86a303b6190a001c0090006435a01fc03f21d1000e3878002807f01147938001214e002486b8037011a497471190c50a663e6481090dd0126018c85b85290dc2043487087090e6e25444aa88dd10825cdc7e0807d016e061c82d8233009e0c2407b90831cfa5ca47fc803f20d9061e94f8001214e002486b86e10485024e00490d7050e024a086c001214e01147938037011a497400490d7218a40843c790dc80c7420c00490d70e1a000485380451e4e023492e971f0b6a0aac86793cb0e1a018c4a8895525ce210477b94550bda06f431f4093854a286c82d408da106254c477883b0002429c0228f27006e002486b86e105564f0ca2790e11f8251cc85b80630e1a389486784bb28aa43142f681bd0c821a8c87440458002429c00490d70dc201148368075011a42dc3868093219e04340c388ef12a638949e190c521c21ca482c90e9271e0a047e086a300d212ec2f6864103ba074c9fd41878002429c867804520da01d408693b31ff20104049800921ae1b8492e929f091a2d9c2da90e5030e42541bc8f4520b5061e03a800921ae39c496c905b00921c04b279300821b0114836808d216e024c841800921ae1c3400090a70572416c57590dd057a42543f690e5281a497494f8e0b107a1acc29485b505da4b6a049c00921ae024c068d05b053e420a049c04520da01d400490d70092420c19190ce81230a7c191804920b50236022800280b70d8caaa40458012435c02280578526420a022c001214e002486b86e1008a43748418057216e4a6c870855f0012435c3878001214e1b8471289511bc6418c7cc4057a106002486b870f0002429c0468fc100ae016a046c001214e002486b86e11926019c862894f0785016e7cc8de31109015e00490d70002429c091811d218a420c6498fc0808b0004853800921ae1c3c370873712a64974b8a8f9912a2418c841402f823a3f02010c70f00024f2c8534009801241b4151802f008a00847938001214e1bdc0249217216e433c286805b1ff2015c0ee8379015e1d1c87280710e3a2d9c7e0910121c1015e0108f27219e4d6c80d850d005e0114004805720d9016e0108f27219e4d6c80d850d005e0114004906d06ee015e84a83c107260234663402f808a00bc867404580423c9c004805720d900be266802f20b61bdc022970b216d0116004906d008a42540108f27005e416c00090a7099e43143ca812121c23f042b7805b011b0a3c841405b80120084793906d212a4d6c80d83930782332a022c00920da0a8c0108f27099a0b240ee800920da000485386f700924d6ca0e8747015e406c85b871d00e2420c26790e11f82431408690d4804300248368001214e008484a804509a642dc8679083001a416c37b9026808b002483682a300b6406c0109095001241b40308001214e00dc1bb8ff9037e420c148809110764974022405b80424254867800920da25b485b805b005e416c37b82c521060a4478490e10e3a1e343a3879521ba372c862405b801241b444c8841052e224c92e8021212a000485383771ff201165b3837921c90086004906d00c2000485380371cde0a54017905b00b60114449889924ba21044798091219e07140e18ff9203625b41c090b721ca4c5c98c86eb0cf2) (ReplayFast.packedGroup 6 0xab634082ad093e204c04184ef147515261ae83e11c35151e2778b0a8a130f34b26448d875e24842fc42ad8a8e0ab42cb848d0d06152499c970302ee07b423b84731636205c7f8921d0f9a2ca42fe86790a11151e3e282ad08e211dc2a34507961e380c546448d855a07b42a4849f0b2e1a0440b9339243a28ec51f848d0cf228d2156c49f0a9211c423a82ad13aa199ca71924f24a2286406284f194624b343b2898911fa14f2156c54908e211dc15685970a0e1f142df8919130e5b5c27896e113b9152624f847108ee28942cb868326722b842a489ed29c629d421087c525f252c22a4c597093e289434193390a162b822a3d2f9295d142e2388477295e1f1497c4509875e2482283c2ad0d064ce4500450388e611d433e928b043513fe1ec968a891707bc23b84750cf622fc490848a89fb0f64b26449f893e1b2a27dc8cd2ba113e605481e089e702a40f244f1902e27b2277c47108ee13b63e292f911e913ae20e946b0fd256a224fc1ef0c5618c431b849f139a271425dc67b091912e6286812c893f18ac318849f122e12e433d81ef075d12e62388477165212de3e285be893f18c4315849f0cfa19ec590449f924207bc2458b29091b11c423b84750f8a52ac489448b88ee11cc0bd85f889130e5c7d244318d3243ba1e1c7c700d50ed61da91ad09a647321dac4df09b246521d7c47508ee22fa1d3c42f01d248e21d2d087211e134484443a3883a3a04a35439380fa25fa1b9d6b72ae90d4e1518fd101850ce60aa82a286531a0c0d48222864f251c6e342959e960a5488f4325889e491a191c11706850ae615c8fac83eb1be43a7806a802f005c0fa431d802e292218ac01714710c2600b8f6085e7005c42e42c3802e3bca160c01720ad0af600b8f56856f005c83542ad802e3c3a154c01715bd0a8e00b8abe8543005c5624019802e006214ec0171dd90a6e00b8ab6852f005c7694283802e3a9a136c0171d0509ae00b8e7c8353005c0d44241802e39ca11cc01711bd08de00b8e64846b005c7304233802e375a101c0171c81076e00b8780838b005c71d41b1802e38820c5c0171bcd035e00b8dde8127005c6e44091802e0c52035c0170db100b600b802c80c701ac9c1401f972a2dd41a58b84802f024c00f8017050e018c366879904661b143a384cd0f261e7c823809120ee41f483f850509f241cc06b907480c7576c03140d78aca12e2049c017046a08cc9724091802e08d4119904720be0a2c78b408d8e160a4414e8fc2803f576c00f8063802e06c41a783490b1e2a62030c5950d5900a62bf914c803f005c11a82332b3626ec14386cd0d8a1d1c2869160802f005c00f8028804b1d1470f401f885a474a00bc0292a5608dc014823313521b4c362801f004a005c3b9858f01d6164c0494017840600a4aed8063046e08cc4d48235002e15e4046809100c2062a046ca73151e1b0c50b4017840600a4031907d20ee035c046801681af018c83e8233208e00a40fc8f8d012200ec120853501ad0236aed8237046626a406280eb038a163c3a28a290cee023421b86d48317048c1674063840600a4031818b0f3601863cf8060831708dc11989a90da61b1411a82cf0246164c3b981b1012308cc84840638052018c00bc237046626a436986c5003e00942c780170f52046c09580eb0ee5005e11b823313521b4c3628017003e00942168e9b0a9e2014ac140638472080c0148091059237fc0314093823604aa048c01f004a04b42c7811a811f163409740618466437c842905d05ea06c2014d5db0126018410180910472106c0148233011e117446a95e7083600a4047845d11aa482ca8c8372811f106c0d882ed0696163c55789af07b2097c33a8aa680c308e44f58237046601840478a1310ee26347f28e3880c300a457689eb0466282c5398061220a38e44c588ff23a901864f5802915da3834437893b23a900a60c586c5002e00a436b951b2a72198c047817500c1023e36986c5002e009453980f7011e1dcc0ed8f968473080c1f691308123080c11c809084cb546ca7382458cc618fa048c0912bb6163c54a89b28123576c3668235003e08cc048858f153210f4511959315ce49bc56d83df059a1d1456684ad20ca0c7483a4091848a163c0484245886a1a24909858f14d226bc1ec83df209108e617684310d9a1b1436b8239036239547574203abb62944122823704664434525843504ca27644d48a470406576446a920b259a061c52a4265abb62944122910d149610d4aed8a51048a08cc1358a4704065764823902311aa0be44cf4245942209145308265086e09ac5238a650696163c525426b883a08cc17681b1204611743ad88d52d3a579c21789d8848b0914132d5db14a109165088245134a062c21b83d92c9a37fc52e4245aabe062a101ca4714a20d2c8868a4a83f743c40fd913905163de20fdc2a5051a3cfa0f5c84d12c1076e3b28ad2838b2a3c3b28b14830f10b42a7410da1664ac2068c0cf2726383a049c80313d5024621a84371439023e53989eb019e2b4a046ca9914e62b4c16c84210eca4cd496640838cc6165431886a480c71b1400b801f0dae00943e58ed9134101863e589da80bf0f5c4e1405788563fea022cded00a6179a021c5cd093e07ea01fc7a70e9a1ea2017c62b268900861288eb0801b0ed41d784148013))) (q (ReplayFast.packedGroup 6 0x4e40f6848c8c031f543738a430cf6063430046e7855a4dc459281770cf2180609c81ed08ee11cc23a86008c970ab43428b250c96220c373464b827211d423b81ed0c960ab433e890f14851b9e15688152ace243c5928ab1259e290a370c42f01d2083236ec687038a089a18ac4510629185e33b8675146916de33985b68b83166409743e582c64f1caa482a3033e025c0f04239885e535209cc3e5027208e2283c2ad078e0f341ec8ac92b66273a25bc6850b5211440e28e87044e4d3415bc6230c4e51ca11cc2ad0b822cbc30b8ae9088a153c51f8689056e553459484b70f8a24644c382392992141a30bc2ad165e13bc59486172c5a2c8454686b58cea25922e0c5c10a9e170435a86d9a6e206ac0d285690daf0a8c35c816d82da10b410246b5aa76289420e84ef14761ad45188a350cea15f4a63962d14311ad653f8a35134619d41ec86b48da711443f094888d8b1b1456446cd8fc23a5a362c7e10d891706156953b0b8237fc59546c59d2e2ac230bc187161d16de33a8b208aef4b341a5962487cb0ab450683e513aa153e33b854e87cb27ec1568a0d0cea1a4409c8a0708a20ab4506958b133a19d41f289ed08e611d449c894524c620dc30b87750aee03e496185b68c2f1a14a1485b792f6279a238c41d2e0d0f9609c8a0708e64dc41cac81526fa183430b91c6827304e4238839513da0f944ea849f888648fa1f2c471072a27b422281ef055a28343398139093e05dc0c689e707ca1b141d7449f88e20ab4506867309190e5623882ad141a19cc1ca85b713ce112c21b847708e6599c348849f02ee24e41e3891f0bee1b163e69426872b11c44ea8471055a2834228867308ee11cc24f8691078e24e448f85f70bf21f340bb8395284e279a0cec193033a0a8a29ed3d30d72090410f447182721b1429e84708d971ae47ac44f18d7215a2238d549018a038c06c80e90d6e11c423a84f1143114f636281390cf607bc156847108ee11d4aa48a9f018a233447c854f152214f458b46c5a42204e235cc113021e00b22dbc47708e616da35bc24126e104e609c82ad139e19cc23b84730d6e1f342fb9253127a0ab434889ce8d6f17b436589b50d7205dc0da84510d6d1ae615689cf0ce611dc23986c50bf2063435c46cb855a273c339844b0d6e151c2a789a28d8b11dc23a8921117e07bc35cd37113451ade15689cf0ce611dc23984750bf2123449281ef1066268c3448e87044a1dd407c857713810d4e35984490cd6087c11281a30cae0a8c1a984288d67044cac4454f88ee11d40f7905282731adc0bd81390a8e275224fc41d0d6904e635b817b093e19cc2a785ed02721ae4238847708ea107482986b50d66396473181c10bae389a35cc17726e2289235ac47708ea097c1fd9052827305ec339847108ea49442a38a3b146219ac92780c50d6a1a4409c85388a7b1d9429e46b7893e11cc23b86730bf2494c49e8690893f153c1568a0d1656127c2458a42893f0ab434482b715de15a49b8807902ee127c56481a30546043c214c0d7040d0ade2148443056d1ace156847108e6398c72e86b31cb11ad61568a430afa28d234cc1452211153e24582ad0d32153c52146b389d218ea34cc69926fa11cc9b884cb21711a6640a85c10a9f19cc2a786908b830ab42778aee8a9f153c49d454782ee4dc225dc25b073d0ab615684ba8a171f341d74503888a11a225dc5470b8226dc25d81ed2abe27b225dc5470a062ba425d8a2526e205dc35a848c8977142c281854709762ba22e0c5470a062ba434c89ed03da142c0a6847108ee170448a84750d6a233234cc6b30a16140c2a38ae908e211dc2398699144a4dc40bb85c1122a247c2fc86b58cf22b72359c66715011a66281854709162ba2285c547055a549c57042ad855a205c33186810b361aaa1d7c47708e60eba156d55b055a140c31f94e68a07539c28186b329ce18942858a3b29ce189431689c50a0611cc7f8881725a618343048ac302f2404a285c50b0d311aceb81860d1fe11a66281867f0d321acc2bc85030cfe1ad43338a4c8d6b1acc15689f10af627ea359d4e70c4a0ab4238847308ea1acc35a8a0113e212dc48d88f711fa139429c859b010a031409746b5aa76140a359c5030cfe1a6634c86670b36293234cc5030cfe27d440c8ef88a9f245c25bc47108ee12da281c54729ce1894570847708e21f142df8919130e247443b85030c5a26dc2a78ad51c0629d4a7189ed029a108cb1081fc8a9f151ca73862515c211dc23887c50b7e24644c3854f0a1627b22a7c54f082e52c2281c54715ba151c2818a250c43539c9b8860d1269140e2a3850313c22a6a281c43d0a05154e290806a891b11dc239848c8a8f54e42a9951b0cc6151a30ac8d52e0d177e2b4947312cd176ea2085708b9f06c4016849b0bc516de0c68e4b01a617e22cbc4c325321af400884a48b1f12942f045538aa6539a2b7c61b0abf1cac9a4455d8946128400893f28aa7157c31988130aba14a415685528abf0ab42ae95270c7d0ebe1d79462893f11dc23987d512f6127c2fe455d8c4a18b4277859b055a27142ae881325a62b0c219841b07b214a491a921b0a1e5b343dd8a89018a14d456089988abb54ac500455388e211cc85c90a90a9b3fbc2514503820a140a24fc92711b50ab61569371102624d426584732171) (q (ReplayFast.packedGroup 6 0x1dfc4f549fb8efe01aa4facf71207206fc80149f38cea533a4f8ccbf061527be3a0806a93db1f9c8f149eb888a0c724f3c1b103d1279659a94af16d9277637896048b87103c0a18cbe8397188c2ce864f041a05142e181cb0fda1fa48ee49db8d0a50a24eccf1f20ee0a4483345af8b5e0e824ead0ed05a527461238ad7245d273e039807729b10d962d7836492a34c8430d44f589ea13dcb55405b834e016a3edd261071110c639082d286cb1f6c1b2428d886243d488d828d22b90a3e4a89693054e0a3a4e6d4310c3106e60dc8f20938b091c7d8922e851f0a3c79c49c1851e3d0211fd29f047d26ee18886fd0615037e01680df01850fde28d810507ed26de0828930936b1a44483c9071b8d26ce3429566935f05acaf1430d8fba1f5c101842b048e1d14186849505c60b024d4c67509d526961718768934710ac72949a187ae097a4cfc7c9116d26762d4861901024d824cdc54918f5266647a8ca0931f10cc21a8d3692e307149b8496d91ea30da4b5c6750a3615f42b9464b8c9652ba4b3d5e1132a578a4b1c6851d2d1b3634286cc8adf15bc2b440f3893603cc2ac492f8fc224ba4b0d449061d15be0cd86870ade4d0a496c6091259257e306937092bb1d043d1495792ae257426889d092bb42bc26f8f1c92af426484f84d91e350e964f9804b074925561f68e3692a70f34b45409585be02524a8cf4d22420a4489f494d8f3e3cc24a4c745128f1ea43ff87a2926f0c441878053197d0c4e1289465062524c633b9648925f187c496ce8728e63e6a3a9c753017e149a495c8f518e1248e12391fe923b19dc64c491b883a116a489c41d121319d42db4903a0b21f8a480c311061e0b84129825100d6071465f86dd0b5e55f247ccfb1061523ce228876b0ede0b0418e88f18f1e3a1a477ccbf062123ae1e98cc491d30f5c1a6845e91c3238470b47598eb201aa470d4f52681237e3a28ec08fc70d741e245b98fc61f6c2dc48b98f8a170a23fcf6d0b7a11fc8c443b5876a240245bc4992de91ee62d787b89123008c2d89492813b0fb4123809d2af103be0cf889081bf037c07748b5833e186c03b81e09167102caa68cbe913718bca0a439b87a20e6a44ac86b191122460ca802c911b12fc288488b9d8a56b2077c0ef0059063e0c7934b001d1ed63e6839e8b671ed40a085b2911318f48b04887888e54d2353c6330d4d124e24985588ef310d43bc4885885e58a242ec8152acd1c3633b870c90b7209c42148598cea3672213c4272a2521564379204909b10842db4849abce2352423c143005904e611b937c800f04e400340038272000a422c139131d099e09c826684c304e4130400f8272003a415c1391055206e09c881a908704e4496483d8272252235dc1390d7520ee09c892a903b04e440e48278272209a40fc139103d20e621a8cf6904710dc21a8c72900b481c9678db4900712042e247c1827217142d0814f104d1e063b892648ef70b7c22681f30d123a5c3c39457082a491c3db83b10fc91de62198d3a8e9b37fc6dc47379c6a55c47604539818a120429c472f8cea2ef238dc4910e271904b5d47119d723bba387c3cb1d511c3633a8ca2866b18f483c421784de0cd407c82168e171f14a4a94ae8653112419480b725711bb612d83c9069a445a373c42b048e0d744cd46c5932a0e12325d6391315185e1ec825e8b6f20bca58407f80fe06da2a7c42506ba0f7479944ef92721a42275c3cd04bd11de21b834b1ea24b3a23ac86d1302230c71c4473918222a4219834d04b651f20b0c2a302c10e5633482a109363f220d5c72b09d504e609c81ab03da11dc23a905308e60e5409c81ab0cea153c56e842309de2c6c2db8abd2e0e0f3421988d511b638ac1d196cd10de482c47f875b0f7603146898695028a15e4a418b052bda4ad424c849b0a42148c300c2c1096d16deac984728a9f16dc0d5450b90da24e44c08e0d29061a4a239c1ab027211dc23a81ed0c2e414a1cac1ab027211dc23a81ed20a619d42858a35035604e423b847503da414c33a84450ce619c42398b21072a088a285c54f035513ce31a84f28a0f1cfc3d444eba4de132c246c07d1f35122e2c994f8875f106c0c6867b1bdd0af622587d910210ab62d78f0083570ab42468b2f0272122c57783af08a2562c4e795b9165616a428384230a16116c90d96cd246a23543dd80c50eb621bc689814509d63a1c78087830efe01ac15b81a503560af458b850f1d562a4215bce870b521a247cd82b70c3913ae1568601156204e42458aef075e11442468b2f2b16273c28384230a16116c46a886f1a26051491a875b2d9a031490d87bb09d62304adc8b2b0fc22b249b887cd0b5204e415681770c1a0e7c263825b162e298c2878eb315211806156848b15de12345978507075e13ac46086891d2e045c3c387cd0fc23e6c1a18ed11591142e156848d165e0ebc344848b15de10d421986c489d704e421182ad10da234c4c0969f08b6117c3fd80c5086a0bdc3ad84eb156112361568b25091a0ebe1568a43164a19f41d744eba7ba2a421d7c13908ea11dc0f688cd1302234c156848b15de108cad484eb0a0e0ebc597448b855a192c597850b139e122c5218b25091b19e42a3848c8a170ab43258b2f0a161804564450b855a192c5979357148619ec09c81ed091a05dc28589fc891b) (ReplayFast.packedGroup 6 0xadcadc8d5a9087106c1ec845b10572bec46a47bf87b2106c57d843528b51b4e2be8b8d168610d420e8afb11aa11c422d8b9b078e1b4a3bbc3cb0eed0a0e0368283068f0d1c6c9857f1b110d1e2c083468f5b4b345bb428380da1eb43df882b0af215f46448d4323de10f47039667127603e40bb920b259a342c21680e91d0a04a46cd80a301361f1414187f705c252f23dfc7bf105735046438d93087a1f060828e068f7f15f46448c1d23de108c57c893a8f5b1b643d6435986b209823d6c06d0ae21eb46a08d93183619d421195b90d22365449c893b115221bc90581ff1c1a4fdc3fd814b028e1f0c3de82b70d86359c684843905b2031c17b875f04c21ee6196856b06551eb62be8c1d0a1e56e46858d9b0d87241c300468f814607122b8cba30afa2e92189d3f70f5a072e7068e39019a03243ae876110b501b603681cb062615c433b8693128a20dc49d920b17161074a6387f916e61eecb4583c7083a5c1c1eb8b8511a22d82189c06d03960c4c2b8c6770d2613fe4a2883709fd0c4e03681cb0bda10dc33b86931272481c10c8945106e24ec905964b020207bc361841d0ff25a2c18c88cf0f7a218a0e5c06d0626072c5aa8a2518d9072e036831303962d3c20e8685143a1a5421989391276319c931920b25a650a43f0892b259a1fe43c987750f061dfc3c78c6f0b520d7462a87bb0cea146c3dc857100d612ac12987050c32175ca5b45a18cea31ba0e5c06d0626289424381cb1699121e21a8a30839717b45ab885f140e2cccb168b58834f20dc4f9410385c20b8c293406d8d0a0c4c0368d41170e31a40f786770d26531c49c893b19da481c93192d11a6250a43f087751a86146c46685710b3a12ac3118177035e069c778868f01260fc45ff8e850b6e351207fd2cd19f501b63428313147628fc3498939240e03fc96994290fc2112c036843d1262086407c81770f2e509c3f1930b025901b63ba8a3f0d2624f4434893b122e21bc49c92630d0a321c64494c70a3615d462c857101f212ac3cb878f0f2610ac03680e91d0a51940948c8b188e02141ed8e4f039501b60368bcc81ff0c4c51f8693127a20c449c9263240e24ec51d8a4325a2321c64494c70a36316452487750aea040c07f8a212416245c52383d3179a03a47428c8b296254b43e287bf07ea1f4c3fb88bf0ec21d742d086bb108620ac24387c094931a14905842b07a6291c5e680e91d0a322ca9687c50f9a1fdc408875b25fd291e21595e714721c62521cc77259e35a251fc6750cee322251dcba516a626de21e89b69473091c1f749cb9746531c5bb4327ad9e3032189c3270626272c5c58d530cea1a4c49d8945241620dc4bd8d35056e59ca4e5c327062628e4512843516f62ecc20c834b139528e61938313144a241c21a8bb30cea1074965834d141a28d61238b68864f0c4c36c832694630d2c8604891a59a2faa42ac42b0e310c9e193885514522244679850f1809224633a87af127224ec4a2926310de20dc4488a231c1e25ec6754a2996e6246e2878b3890ab107421a8a1d086a10742f689710cea4b2c1a5885f166d0c9e4838855123630145c683270c02356a48dc91b144b10d420e8a1d87b25ba248dcb43120e192c3008bba90ab19d43d7893924c622444a28837127621bc2f6891b143a288c483860110a9288e4bd8bfc943b217c59c491b8cea1ebc4a28837143a10d41ec891a943b19d43d78945106e23cc49d920b120e23a4300946513c927ce21a89f293ff2dcc7078b3893e70d2caec49719686434c5be48ef88325c1a42aca9d2b5a34e23bbc41b2bf90c4e36c83128d1f482c71c875b2bce024c215825111dd0c4e189868f1b26307428795b90d2a342c42a8d9a8d1f0c4c33a868f1a82306c56886932b7224e449d8d952de222a4437920b0f861ef47068d131c7203140a58147056e359c21c86011a120b6406382f70ebe0984195832d02061ddc42d468f8cea1a3c5ff864b0a4a1ebc6a28855927621bc70680c50c011a3e18985ed10aa146c33a868f127224ec931886f24165b4c0f684231c1e56ac10081ff14e2033406481470ff6414c3fc875d0ec21ef445e883b001e1ddc08189f290ab146c33a868f1272498c44889070c022152483c0e501b625c2300c42b11e62834188825104a60b84171860091231a1ca1492c30eea27fa42ac68b0cde10ac347893b10de23cc1898891183e38340628855120351941f7489188561a3c49e88311276482c47984510d0e07cc4838c0d0f8a0f4c3fc87f107ea1f3445f8e870b3a1e0c3bf8661112202ec4804907920e1a3a189cba306262e9433a94c714222dda42fc1ed0a3619d432587af127224ec466886f2416383468985a7a7ee033409a81530f7a217c2d34313974a2cf433a8ba30d0e564c228856926e2553408781a5038a192ca638ba716ee024c4798173062528660e28222942f10648524a13879a15da508d371034a1a1c228954d054610bc10288f3126d2836479830e8aef10742bb4a0791ea49644354a01812648ba4ffc0f913e514966a18ced1a8219d4a6342e98a4a0ba2127c24f0e0a012c16742b7835a1f8415b49c192761c669058718851f253414740498092011c56b94b4854f458489b828922210a5614a9147224a0a447a94295852a0a9c4e049fd809612a238cd4dd10a9122638c848893d7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b245668903070a0e0c56587bb028a579c9138c1e9207091c4814acd8ce61a4449d83df12062b2caf38c1d183e15f42954acb8856399c170844b06ba07cc9f38acb07161f1c3e48eaf046e1e0c7434acb82e6057c0d486b91f35240e2158e6705c2112c1ae81f327ce094c128823703523a1c4818f9a959319cc348893d10d224ec49c835d08562b146e683c70be52b165ff816f179917ce0f6920b10de0d74215844b1c723834af3875b0a5e031412988cd080e0c449f382e1046e00042f981c9010a049408d8cd900f21f8a561cc211a8e367433a87af127224ec90392cf191a112c215835d03e64f9c6ce86751b9a26d4af38da104a60de411b8abe958359140828d9c957f3a1c8ab8abd8f0627ea55bc7250e2129761728a5c8a7319ac10685390bd12ac6074842f2a7e0814359815b197e399a557c0e907be091c9178ad705c209ac04c82752a192aa633984350c2d0a6e326829a954f103c2028386954b340c3bb8bf895474b3467b4aa199ee143c6044a9ba98e315254cc1810faa17ea507cc8d141e35b2428c81f10a1073611081cd024925a62248225043e19344b44a95822e57748614a918afa30124b4c6b303460a8c4b44a8da59a342a00cc4490d660894111810f0032068c0238937025e1e742cc863b21a1290e2be8d9c941b1664320416f887a4332036c06d02de28345218ba30d9a294c5cc8b55151e0f3420e867704bd2a2e46984752bb1247633a891c949b0b94202866b041a293408a80d6948701b4529816f1516290c0368685151e0f6474b87870f9a10745464a8f886610dc63d4a8d943a461c2bc87330f461d6c7154a8b80da294c506816f190e28340b78a4315135bcc6b341c1883619dc21b869104be0704b334a7597ea2a7467f478584960b520b7c16f0d0e08ac03643f9815604a2131c4192c560fe413145718b320c9e055812e82df0c9c2b8806d141a2d4c3668b51079a10cc3c28e2b0eca2d320aec16f02ba29324e5c115149515c603686cd10ba19dc1938785139615f45be92cd131a20dc2b88471173515c6036885d0ae1272e34989cb128a20dca63847116e929762239314864f0c9c0368a5d148629d454486851d2e1f5c3ee83a70d2a15f41ec8c7d2c6a317a544ca7514862974193806d128a20dc3428e970fae1f741d38a8792f62a0662b86b518f929d60368a0d064e297453a8a7b947e1a4253ac93b24161a1474b87d70fba0e9c9668c5894e705bc0aec15d14d3044408a802c94c70454138834294bb160c52e4a618eb6452252ec677064e283403686851d2e1b343eb87dd23de24e449d920724164b4407f83a784060e9a526c4470686565413b80d6949709dc1a14a3ba59a2fb2193ca43141a1e141938a55127629344378a3a864f19dc3c28a43141a47bc49c893b240e21bc968832707b2292a3c2ca4300da0b7c342844f0f0e3a5c1ff83410fba1e147634a5590d629465e9850f18bd293649d894510de20dcb42841d2bfa2f2c7078c56949719dcb7986911276251443788372d160c9a3c2c2df0f0a248c3b58a498d0a0b0474b4a438d9a01b251dc3d92d0928c620c8bc69423531c62c450b8846142a506c06d10bb1a1442e49eb9bfe326a131ce0f019e098a4e9c0a1059d263e1e784ba92bb19d44264951a59a33fcb798b7c80db576c036492f8ede3aaa394c72926b924b63e481732aed1d5e3ab82ea921b4b3462a48d198be383c5e9461992a21862467d11d21a107060e08a7a8d63241c50640df997e037a239c3c908e50ebe21d83ae82c300540b0404180824ea2046c08d0d61218e40a89ea8f6b1dbc4ae47158c1624b20d6c1ad125d1bb621595148dd7111c4e946d38dd62a8a361c41b22550bf620c82fc8a6b10dc6f744eb87be2a2a133c71504cd0c361e99336855310ac1544283886a10cc69a417d886a10dc636406d861a01b45d982831aa610d40be86ed193105f6186806d17660a0c1ec8d53086a1074b268e2b08b636cc46988d5056e22a4460886f241635e4a3586e50f7a1b643618c2f1a3a5b3468982d906961d7c06380cb028e09849a9832d01f21dd47cd8e8702ee1ed2036c283061a05f4036857f1a9610d442f8bac861b0a0c036858102fa15f46a68435175e0f6420e84871c56185c68a85350cee5b342758a11184d05f6186817d05061b4c6a98bb3193210d4376c67710b51b4e186817d050619d4369843710b619d45c591b7259d1b4e5aa8c6d0c3b10d442d461b886e1332186c06d050605f418684eb0b0719dc27fc4ff0d2113ae2be8c6f086a121c1ec8c5f1c56593429a8ca12d9a58b45e944cd883a097a186c28302fa01b42be8b8d16ae121c5be841d0cee13bc2db9207177647e40bb86270b522e34342861d0c361f84186926b17362dac1f786ec82fb1b4c266828300da13ac6a98bb316020f6421a841d2c9a38ac22d8db311a6235415b88c110de482c6bc946b0f7a1f0c36c8c2f2d9a47ec0a581470d86160c68e890d018e1d7c41e881f04c21f4c0be839e89d71b4c141867509d619d442f83f1086a10cc69a85b7056e355242fc67510b7107430b44eb971610d420e85b7176a0adc2758b989087106c12f46d380da1a1c2bc86d308a24dc42b4954d034a0a8c35c80a3025d1b4e03682830da615f44218c05090e0f6421a8bf52c9a241c3008c36908715f44218435131e) (q (ReplayFast.packedGroup 6 0x317417b846c875305ecb628e131a1203e417b958519a60d0c1ed90710752403a0beca6b1272481c33984b1190e05f430b44b1ad8a05bc6a041c19b2e30cc20e81c1193a36d433a8617086a0c8c6ab446d87b2412a1fdc3fb004f205401343fb80da00641fd83dd06ba1094535893b1b9a2f4440a95fb02de300a1fdcc331b6a19d42a78690874b10ec3ea846c86a7482450b43079a0e383c60c428f84d60832119d4a908d610141d58340839b045c4b4416d8d660d4c08782330852035c20180e3054606a4a76415b885e03a4558816d040a38040ad864d0d720732134c3df2ae90066147806d003209a434483070456121c35a8d5c84d309a4183c673105d09a620c870d0c2e10dc35a8ca280330064134828f00da0c1c1d286730bb61a2420e85b7045637fc67a43a59a4e107433a882d1072185a183c3070ce61a4449c893b240e23ec90596c510b6317c21683f107f616dca35851b0afa31843dd88bf02e21dea183cc630e1a13fa00cc307003201b419f8268803301b413483070d121a2c00c433f885e03a439b4019885e03a4b16801904090c1e183828f04d219cc3488939240e5b1449d920b0bb62b246ff892a860f09a4217828f00da03a425884510d124dc42b4954d040a024409d8047060e3ed2189c59f17ed09a62d1828f083a01b419f861d0ce61a4449d893d128a482c4348831106e52042ed831307b2224451d81198d123a5c3e681ab0fe21fcc2b493710e661b7c08c817707720eb40d481c920c20e941344313851e168c036833f0c3a176c20e86730d22251441b9481127621bc8fd814706260f643398691128a20dc49d886f1c1e24f4418920b1272247c3448e9706461f3453a8a6d0fe2045c3de8f9b0a4b072c0bb85fe86471a2474b8787022e0c8c1dc8f9a862719cc348893b10de47ec0a38e0f03da24f4434920b1272247c9318cf314ce0f6428d946b117e1ef429281cb039225ac2ff805d0fa20c4a30ec689126e19d43d7893b128a482c41b861d1542045c7cd92cd154a1e1c74b83432b0a4a0219fc5a3051e01b4345833f0ce61a4449c893b128a481c931886f241620dcb6288d112de2a1c2be8e0f23f65a7c50a885b028e031421a946b2c3e2a6c3de85370f0e072c4b580f902560d0cac281250b3209dc4c288530c82462a19fc9370e1a15f4a6384ff18c501fe22881f305be4efc08b921f1f3601fc19f45f38f0601aa2d1cac900da0a3c2d186730d2224ec90585f3128a20dc2ed8779144623d41e78c068ef319cc348893b08a6579c4818a468be719cc3488945106e25ec49c92072d8a24f4434893b0bb62f2463383d90be5176e20e8aa88b4712c453b85a30afa30e43df8d5c8b47168c33a8a251ab9168e349893b10b610d43bc8c090a73240caf344b195921c34411885a85734f9c11b428f851e01b44a882b914a212c42168a510ce61a4449d920b0d1211443458a8d0ad255346ff857d021e09ac102811f0c7a42ea258c6730d2224ec90592cd0ce61a4449d920b10de24e448f926314e22fbc0f68e391a26383457d852f028e414c54685a30a4a072c2ed85fe839712cc25881ca8a4b05dc2f88f9b01f225aa15cc951051e01b415c806d141e19cc348893b2416290c33986911276482c47d8939240e10b40f88ffb151a146c2be8a1103de43340b78e1307e2149407c90530f0e0b942ce859f068609dc13592cd1a1a1fe43dd8538941f32346878677105f20bc96642b9941e19cc34889391276481c437920b2d0a43340b78e131c960fc407c80ff06ba5b4c4378e0f040233b4062878707fe04ac0928343080a166415c8acc92a3243c4a84a81866e2ae24a8c28f158654ec03688150ce61a4449d920b0d1640b40da89510afa2b140c0817b15012b1681f8a0d20712b0e147806d2a7640b438689370f5e24e449d920710de482c56192d1259a340a561cbd71c1e318a528cd0f0d6a3672521c0ff259a5bcc62c4a0f9842143c687496fa59a2f1a4a8c95114a124de693850f18710f3e4818aca860f24dc097876f0ed61e743c882f2851f0c1ca6483cf051d1dee2ce8538879f10ac03680e9079e1cde9b885691f6a024410243cf80da03a47428a0f159219cc5218ad30d22060449c891f12dd0a3e18394c9158a01b456186730d2224f4434893b08561dec4a08ad503022b742be828f048e4dc456d83c70392071c1e78085028a4df496a87372bca3ad43928f07256e0e2a56dd47905950f3e215877b0d1211440e481c7010a051439b8ddb0f321e4c723929d1d0d0a3e56a83ef15b60f3c0e48085051e0a5256eca4718392b6e5238be095ab291c6064ac39842367433a8ac30f5d2b160368ac51593113c9df82df08560ffca788111002e024c7488e9e958b283c3398ac50d222b0e523893a9573579474349b78afa26da521cd3102de31da507ca43141d29de3c38a76860f0c1c90f82df29e2005a183c06d205a2b0c56486730d2224ec55880e91d0a2b4c2cf920b0ce601b43458307061e1d6c3fd83f107ea433445f851b19110c1e225842b06ba07c49f380e9125e08dc7428aaf082a0b84128830728ba2ae4a1392b326ba09ec36487cb1db12ae6742844b06ee18f41068ab90c9a4cf43cb88109593351c5588ac119192b0e816806d15922b0a569cc8b02de3512566d20b10de51fa564c6730d2224ec48b835d0856) (ReplayFast.packedGroup 6 0x108c7ea4035a9c62cf40f6881307ee2d4ca8d937d29ce4dc43318ba50f9a05dc3068ba70a362ea433c803487ef538c59e8b8707ee2d945d292cf020a21ec4378e0d018a0ae45ca83ef27410fde340881329c62cf4211859b174a146c33e92cf020a21ec90587bf172a16545d0857b1f9e0fdc719877517521ed430e87a48b2b1a04409859501061d6c5d387c50ff91efe34088130b361de62258af7101e08d43ec87df0efe27bc3d4474d9d6a1d1a11fc1cd047e0fc2393c883129508fe11f872729c61de43a68283169e204c9be93712736425a3a6d4e3086a1d34062969f2d9a21dc1eb83cd131a2d2c5b183cf13c91d3621a892f0e9a0f5c1e68b4b10262d8c9be92d50ef71dfc11b474d885607b420e964d246a1abcb66845b0eb61ef406688d5062221bc52382d723f60e3c3a6477996722cd4409834d21091dae1e484568e4f538c21b87270ed60314b4f96cd10da0f5c1419207259e2daa3b5c76b05065a2c15c8a4711a91dae20e82b9148e2354b8388e916c50ae6497842b080e0d744098af708960ae23a6c8bb02660d6c41481528e4f2ce459a834d021a2d0a36bc247245e27144ca8ad6847f08fc40994e30b361b5c0628727169e2ccc21a94012d9a1d6c1e687a50f522d443bf87410e6f08dc57b472781ca166ca8d890706521ab42b486631282047446f863e8daf204c2cd86d7086a10cc5c2951b25a61ab42b882448daf538c36b94650eb6587c91a898b078e20d48fd814513a11b5e2cd8b430ae2431c2bd8b3e847f538c11f8437083a1b5cb4f94012d9a21dc3ad83c7131a1fe43dd89328daf10dc20e8b3916864b3c123887b240e482c46987f90ff6116c3dd875b078e244211fc8132442031421b841d29c6166c36b87270a3619f411f8105259e21ec43f920b1066520c3fd8a610ae908fe14382ed16722e241a880cd0af6091c458823f209d1c9ea718b4328ca48bc3ad840b246a51d411a81188daf10dc20e859b01561654094875b01f2587c4c0898d240e20dc10d97070cf619f45cd92d3177918763b582c087e307344f083f08b2b1654adb42eb85d6130a2d1c3d72c991316151820a87e30734409952b07e24df496a951b26e215a4a7387cd0c1a1dd4331817701f213145d18b7b17162ecc5db8bb5086a0d2c33c859f266217ec49388ac898b204c9b8937d0c1a168c262891a8b472ddc59b8b7d17022dfc0f6851b0cf2588c47a44c58eca121c59e9557174d0fc61f88ba316f62e2c5aa847717650fc6a95859b14520fc45bb84c516a50fc64098435090e2d3459b85a30c3a007c1e6964d075e2dfc79b83f08c3b1a0440992d308962e04407867b16fa1dd428d92cf1f9e2bec43d45a3821a2df22a7c34b069a2d7a262cb3d1c1e21b490392cf17490fc65d48b811bc22e420e6c1cd29920fc2258d4af10890fc60e68bb9170654ec2878b4882b71b640ad41cd97720fc456483f117562e0c20c87650a1e4b340028b49131a20dcb838b9f088e07345ae968b078e456421686eb06ba09bc9838237049a1d0416643f197562e4c21a84c507e22e0c2a78bab083a12c45a4853908560d741e7890311aa2f0422d94ef078e53ca262cbab172610d41f88b83098a153e5d5841d173e0cecb83964d11aa2f04523962d169113165d58b5d086a12c45a48bbf021a4b3c1a68229048e2dc2258cbab01d23a145578bc122b259321f8cbab090e2e4a1d9cfd31c1d0dc63f0837085e74a5c9a4965085d73cd4393928306850a0e5c383d716c104665cd83cd174901fe098884480df0ecc72f403382320064036803300de01fc17984510d120cfc9b88569105a55347508fb51d36070654082ea80ff35ec6cb8f050e9901bea9d80338232006403683f1038201fc1e9818114d624f441888691272247c4608673038e0724019830d0faa17fc3f9839f0f8601ba03fc01902320fc403681c105e629ac49d920b10de19cc6b38c112c3e0f64421846d0506230c03f8cfc85e719cc179841d151e185a0e0cd7b1866365c1e984330382210a1f8c90f00da006408c84b114d624f441888691276482c4378939123e230433981b507e21314b798bd10846344c3fc87d507a6052c3e1839f0bfe1fcc03781c8898b0fc4535893b241621bc63d8c111c7205bc706875b1a6a03149258cfd05ee205481844b19af65bcc4878c9c87f710cc421406f89b20a6403784c487e306040bd8c7a85e72a24643411982320bcc1e2d3710d6615a40d186d682fb1af40be42f385e6046400c891d078a321c20e85b713d50f1600c891d00da0bcc08c83c51bfe43341f884370b6e36521e2c4ff1b2d0dc622588111c7a0f12179d53b0231070633a8db482fb1e0c1794119803201b41fd81c102fa306c5358939240e5b145e8893d106221a433983d910b610d408c8c0282fb05f4036801907f60704535893d106221a449d920b10de19cc2118e390a720dc41ec861708da10d4461811919e10dc6b8280191b2a0c8c1b843a99f3604a40bb961c86e321bc29c8d09241638e43ad93f70f76344c0a28e0d06ba1a24225856926e25534087817703520ea41b88389071a09546698abf07b61f3414281c92cf21fca1b8c37120a90ea69b885690a720d747338dcd066e57ba0bec06d00320fec0e0801914d624ec905886f1272481c33984231c1a38e4062875b02fa1e1c9ee83a9190e))) (q (ReplayFast.packedGroup 6 0x97c5a2834b079a2cdc1e78b3a8a9f10d40a18119030e217c1d4cb43187219cc42d4119886a10741d481188a4b028409743a98cea564c36c822716760f3426642278cea185a08cc6d900da13a420e85932b2610d45a18bf51826046478282d913e6216c1d18e2b186e234c32387bb0eb60e5443295e10e2a0d544af868903e64aac291859308a23a1c8ab8adb0f06039c2a94143886a106c1d4822700661cbc4b8825f0d220f1c49d88550d2224ec43791fb028a482c49c891f083610d412f83c725920d2c01981ed0d12114400f8b810a9e269c5bd85b728d60d7428d8b7f0f761fa43de9053071a16742d28525028525c60fc80330e5e106c21a8bb312e2097c467c69108561c4e1e389c0844f106c21a8593044e19d430b92c904be1a441a5834d079a24ec437920b040247ec06281450e261dc4505946512062d8a389c68b0b6e51acb0f8b7f0f761d6c93287132569089e2c9868908a210d4229868b119e1dc450580ed14c25194481822707de180408c863d108645041a68ce48233114c1ec8118919f106c21a88cf0c2e4b241a58b7c919f10d434586730e5e349c1ec8fbd0d5e38ac1a596cd1b7e1eec3ad89bd018a499495a81450e250ea61d4937d08a21a2446743a980da13a44e883a90f9a1f743ff87d7133d2746ac9843513a1267e036818b0b26564c21a8adf173656e41ec8d7f133e5b3256fc18b0b26106c21a83cd2c6e461a1d4c06d09d2164cac984351d0e1e3c1d489d18cea007e20d861708a64b2412f83cd003d0ea674387752b2610d410783a919fe2e6c1a582d915160f644de88a92d9a00e40a380c700cd0ea6743877500da1a2421a81f3079a5b34062855907524aac24d89d087532a7446b886911a622a421a83cd2d9a031456f8fbd0752349407c834b26612b7eb268bba8ddb164c743878f0d8752ec0974449879a1b0a0ccc44906ba563c1f08199204a1acc3764add86963b32522cb410f5e2d0a361c2470d85124e2c681130d720a84249499f818a154a36ec12f0f3a1e4496a4601803a164c9328a4489d310aca6282e10ee229842c993d501da24bc4d28a0b0d12114430082c10dba512456d86b909d23ba2397c6730e5d12de0d18daa872b1a240f992ab0a4614842d4899f058212dc4ce8ee902e60e5210fc0ed08561dc410f42278d7204a4a6b822695b71b740e286230b621ae256ac2d9069610d41e4825b142e234c46d88a911fe1ee4346426d8b26586a110d2192a92038c06c8220845b09b40b3822c865b164cabf95e8845b09b40cd809f03c1019e196832f045a019a271c7ed0afe138a569c8c32c3d2b363ea922289c712b42714acb89fa30da562c68b0c8243420e0c673086610741e5825e809b01340238124827f07cc09f81c10829277e21b89de958704b4092859301ed279e31489e69563164c075812a95531f7c3ec8aa58316154a550c43d29c12a6e6e78340952b2a2c91a960b2d99173e33485ce951f0b0c1b182a085ff1d9406782ff2599211e04f81d7108d0e660c683991d6d2a360c9960e8e131d6c9e842af84ba0cb438482ae8aa7156495a84990aa52a2600a801103752a1e03c92af02152a06b6d8f6a94db015425242999eea479c14c9132824f004c00881268147004c73c409b8146026c0164a6782764c4a0a1c1430d72089a530c0e51d1d29460b983149487102c171831c90a31c94035410982061982033c06710a204224bbc59f12ee56d2446c0970b3218bc44645c383c6077c0548638843f0c3c188825108160b841208223043e195408989070b8509b6ac693c70d710886120864f0c9a088c110840902261ae41368142946b0c14749812a945316640964a2583be029ca4b4a23822256521b1c36302b253b250ccc35187615ec6164a11869e0d2c6614a0f854225ba500c0a90c6a07a22ecc0a707ce079c2ec81de93d7357c12d8ce693a3148c25b49c583460a824cac58d0c6a3912438c17907a621c2387c4330e1d25ee2c68635092256424b7c5590ab6126c291802c92d319ec33e8dc281f703f407d8d5e92a338641708906924f56d40698eb69237103c1b08e5a918f146c21f46ed821e029c365c90703bd0d4e1a992ce832f0b0444d415787c2249a08bc2df022d037e07486b90d96065c06f409d87da02740ab86ec889b1f541e8818d2b6a231c25d423f88e608fa08bd0c314fa113408b8191032e2a54049891a9293552473f96b52b9a036449bc0970059249e1ae946e813b0b7c04e472988964acca1387291021246e05381249223207ca28490782ae059c01648fb82ee536a04ec09d1401237e04b81e48d8b094c36295ce91a30b0415648b982ae00b2429cd11019e308a118c3cd075d08be117823110c920e6599818d167520be2118421166d208e2cf88b889f7167c27d47bf8cf21ed647a925724491dae1a783d708b110fe33c956c846710fc40a87870466150a01ec6790a3615ec01e461d86ba4f64a3545958d0e28620e6c1151c2a09c43cb8342806b00d40e683f1884a52ca01ac1cd13c200d2114d6172d1500d60e683f1006a08a45d1423f91a608fa114c229176508fe21a834d0ed508a6a718b41171608a45aa81f3171610ac2cd88132a3611449be92d529ce4dc484286630f0618341a6863f0e222da42b88305129108a608692cf069a28d41144035839a0fc411f803487ef) (q (ReplayFast.packedGroup 6 0x164c3dd8fc68c0325e43f9454f970e00646a04015921e04fc08c868b170e350c33a8033030e164c5ff89b50d22351449d83952b26250400a44e98b6e301a24ec68908a219a40fa8cc082ab164c0aa42d18036004404b8113158504fe08c813f121e0b421bfc1ab1f963a1a168d3710ad2043c120809f03221b74228819912824dc42b4810f04821a2404f849d032207cc052837f28563a2416889411e7912762b4868908a23a4c19b91fd1d0d0dfe9b88569021e0904052809f08a20644ac5868908a20b4479882951bb61e7c3c9812f1d0e4a74aef42d188a21a24aa68cb119aa1ad40a18cd2827f0464487813f05a20dfc5d2872f02b62cf424e8903079e282c5d38ba30afa1fba24ec15b167a2ea45d2872f08564dc40bb8569021e1144344954d1f6a06dc5ca83151d621f542498ba7093a2e8c2be96f10f760e1c51c838a893b03b45058771048e1802249d62f295d0dfe09f82d108561144344954d02b600cc0768a0b0ee25314481824704a232fc300885885a313a4036413f921e191c09f8ba916ee2e949b8817708a21a24aa686b51746164c16881a30dda0a843e6854f09250b465d28ba916ee1ad45d186c3167a1cbc9b881770ad2043c22886892a9a07cc34589411f6a2e5418a8eb10faa124c3348cc10a4221cc0fa87bb0f921f1c1bf83752de2550c035857f07a25c6c6ed8b6501560b42249cba72c5e1b7a09fc4510c8e124c2129203205a15a408784510d1255349b88fb5027e0c5475883bc8927191c249803308a21a24aa693710b26127438ac9c50a9d127636180330b2619a42b4810f08a21a24aa6937103e61a2c7da8cc1062a3ac40fa88730f76105c24e89ff0e2912766068c210ff2526c18644938c8e15a408784510d1255349b886c30066164c3dc81a303521bb415087df0fb20eb40c584930ab21274a248a670fb51ee64a087b88d8715a408784510d1255344b8464780da1144344954d26e206941508569021e16542c986470fba1f5c0c586c2940712642f449ff872a24ea42cc8590cea1a4449c893b123e291c60f8c0d129e30824d3c4b70542153a42cc9ff18391c6e67d8a031ad51c5653588590d210e56334886f2416344c70693f71c72051406287bb0eb6156c0fac65b0e35005633485930d1211440f992ab072a148c29086270e2a269c00a801101ce05cc24d8a0f1f8e1db43e381f50582376c3c18730934f07144d347b98066164c4ae89ff0cea1a444da8939127635ac68688a910de482c21c82d91a2638349fb8e39028e052c06387bd0f861d7c46182610f7244624ffd5b91b35257660e8bef12ba307a4d3cf9b1b561ae24a7c59f153122160b990288fe30934b3d471b8cd21c6c2f445078b16141a36fcba72a462dda07fc0ff1acd1a1e3e28be68c2f2ecc9668b7c8a7319a474a849118924992259c6750afe1a3223cd4af17390fcea588b7e8753482c43784231c1a344c3fd80c5028a1d6c7aa4227879a2b320aac0eb22120c54023812e81bf08e4700888502aa194406f41c181da1dc4b4b8a0a823304640e08227075208840cc8c0317fa10cc1e68a4f0ad24dc46048c0501f205dc33987d50afa1a3449c893d128a498c460891f2b8a20c441b896b073e0e74a5287f10fe612cc1f986df129e11621d4c227038200cc5c58b391bfe2e3c5038b8c844f07041138569021e4dc4120809f0322293c0cc86dd07522a7469a850f19d50ea646a88db241623fc5358aa31aad089e0fc806d00662e445c58a6b12762514437883713fe2a7429c8b8483830ea40c382271672107423c8c090ce629ac0e085b712762ff4603920b096e19a4b0f875b0d66164c5074479883a564c5fe84330c2e19d46024227844e11e4509893b128a21bc905883723f62a744d386752c3e23d45c7846d118634e429c8cf488f3164c113841b08a6284c49d886f040203142a78a4708f1153e554937d1d0e1e0c3c785530f8e3faa23cc945106e2a7449d920b10de34ec5c28ceb0ce62b4c2364227ab26089c47a920b0a9d089e2c984792b26106c5c78d39044e356a23cd59308a21a1c0f98669072a4aac31387150a42148c2a7886f241647ec0a2946b0f76499c24d849908f1089e2198226948b24ec236886f24162b4a509c69114d619d46ae49d19b56057c0a084c6934f37445c6454f91aa24ec9078b8d0eee34da23cc2c115b5046608c8a4f04424d5c2b49371128203e408781910482027c36e854f0752269c33a80a513a22fe45f98bed17b615f43ea8af308f1274633a86b518222b545f149a7985e304c5098bf48a9f4dc40c88569021e090404f86dd26ae293c1d4854e8dbb1a24228954d01261b74530454f886a269c33a854e934f10d44cf86731f420d2c1a680a5196d267e69384871b69153e7d0884306960d341e680a5195d0ea69b88569021e090404f81910d121144aa681438b260a840974119886a050c08c854f00661cbc2b4937101f2267c0ad83a916822d1c5228a07127224ec5a2920b079e51acb0f8fb516761eec3ad83150faa2bcc7238b34933f15a4087868908a25534019899f12e30f141358970933f0ea45a086b5166d25c634484512a9a4dc47da8eb10ad210b46ff9647027e4c9a4afc24714151bb634484512a9a4dc40d182a10ad2043c0d486478dda4df22a7c435028604640c383a90cea153c20e85b72592) (ReplayFast.packedGroup 6 0x19dc5328e07099a0d2c08283c71a4e067461c4553887a19dc5498e070d22041449d920b11ea36fa260c0af00ce2b0400f4137907604dc412430193aa1e9a0d3c2d9069254f2057c015003e019c0578685034e4f1c18084c108561dc4a6280ed134a29844978cbf0b260b040cf889b26c60702260c3710b5219a4314841d0cee58f4348933b020a24ec1a583f717e90dc621e86770daa58f4348834b020a24ec7658d24860348440d3c647087a19dcb1e8691020a25140d3885b16f902be033801f0d0a0c046ff83710ee203b44d280af0b2624bc16088110f06154c3e388d086e316d41b881bd096310f433b8e070d22599c082893b183a2b64437842300fd0dc6342843d0cee381c3489667020a24e449d8177174a307468588a910de482cb798e3905b235a44618370860310f40cc80ed0b26275a0ccc43d0cee1f04079cd9b109a342a057c40b08025312033c01f002a019a047c59301da023c0e0406780ce323407984350b2602bc5498bd7083626f422e814511aa236c437920b11fe5a7c0628183192a12cc65140af815e329a079c34d069631444af8c62815f1c3423d40678b0619a42d4830100ce05ac31489af098e1eec52c8199086a57041a58bc718be316c1fb893b0965019e1808dff0b26019c3b880ed28ca03cc932812f025601c40574067886a12c41a5806689632d3442f8c5e80cf107421a84b10982153c46988d503da26f433a88a910de482c0a2808716ae317cb4f87fb0ff2051c0a582d9018a031c3ad87630ebe1eec3de8fc7256a019c24c852111a2154c383883d287d160e2c183010b264f1c376842b0ee2531450580ed125e07049ea82e105c6065c95646ed8e2615243764713886a19d46508add18bd1bb620e84350daa097c1a596408c8f10aca6280ed0b26191a2c1c301086a160c361cb5910be32822c1c4350b061a4433a84fd16ad160e765893a86030c043618bcd0b0616a431486690dbb0fdc49d8a7a8b07108c2c18c8a8d874844180cb5306022f34adc8c8b12ce32142c985b908565314076864785c217ce09594cb025d16e662c8593084628fc64486910afe24ec437920b0ff6230c83b43019bfe322c3e2842d0b26441c51f81450d2216dc49d8421122e0c0462c45a18842160e51f85b68a9f4b247d08a3089d34b3c43d886f11862aca271c9811316481c41a821911f6344a1b8c35d06e113065e986750da912c621a95d908be0f645a6408f8152023a24fc0a72a19067621589c10d2104fe1ae842d02c655240ce8a24800710dc33b89391276481c43791f9043647ecb4f81510292000a00fc01f2b8604fa0ccc5a9278e05ac2158593298a282c3b88669098e0b841288a0f06f203bc46f413f802a007c0cc813f083a19dc21b84ef240e47e40bb821b0b6e07bc00f81bd0d22133449d83c7079a0f5c437920b010e01fca35961f0f761d6c24f84e917fa2f740b5946906ba112ca8589a3049a0efc2028891046e1da4601449f885a058ca858a591a7104fe54b8015003e066433b81bd0d2224ec437920b027e2ffc211820103fe4fdca5787bb1a8a127c21594cd1a6210ecb33807f1c0d127e6a28e390eb605140628423003e33b428782f91a82164c0c18d3f1a8615fc196904e827f296454f813e833331a40cc849f0b421a4224fc4b1179205ac20e893b127e251424f886f241623dc41b842b040251acb0f890d2e0e315406287bb0eb631b46338c6f05ee3a34af6854908be31ac24084e318e512c6216849f14d631cc31483e4893f107449d8945241620dca3597070f7653346334199883a31c449585b7131a19cc41b8c732e0e06621f4c42b086e19dc348871310850e96ac3807f80ca01fc0ff4283831a0e920d7c41904bd06662a48c66831319d4421418389224994b0a8fc6803f005400f81892a76060a0c4c0330b2649443458815205a062414186772de61a4449d819910de482c1ca8669035d0a0e40a80330d1631bcadc867518e21a44334893b10de482c1ca81af9a264fdcaa585a9028a1eec501886283132f24b798bfc83072ce400a8b4f0cee007c21286911276060c4b98b84830700545a786770d2224ec905886f135a10ecb338e070306062425841999a7256e45fe405b87d2544a00fc01500b6007c036803317222d3c5c58673086e1a4449d920b15fa1334b0f92cd0f760f1c141875b12662dca00fc05b0b2606bc5a781990cee10dc54984ef1672481c8fc8177099a007c4af8282803f1a2c2668691003e0f1c49d835d08960efc3f08394835f160c2c981af0d162f24adc8c710b421a4442d8493127610cc62a839518ce579c21580ed125e269438c89db06f223442f94493948a1a420d7c42d220e2a4c0a2858318e224ac20e87c5130e16dc48c952880b71a2c6348b870a9e164c8f796f3127634c443789172416124c5ff94af1c1a38e49fb8d131a8a03143ad87bb028a19a41ca9265256a57b49f5805b0a4212644b785b9035e3facacb84c10aa5124e2c9842d220e2a4c0a28d45027e1f14180c77110064f520cccb4f171e19dc23d413f98d219dc6a296330b6d046618183010ab1005608c813f002a127c0cc856926e2043c0c88241013e1b720cccced033234c41108bff08a21a24527856926e22504aa68d471a86043c0bb81910faa241c12080a51976124c35a83d11a8a3504aa182a10936)))) (q (q (ReplayFast.packedGroup 6 0x19d439385790eb621bc3c392bf0f122f4c1608499163d16e63458445179a28fc348893b0b2616e41ca896719091f06aed844501ea1f0420e86c30fa61b3439385b717aa124c63047d3979656e463f46c39e0a10cc36147c1947e2f344da8c8a84d309bc0bb82688f7319d462f4785981a5ae467d471b8e3630323c0cb99259a2dd23b4cb55259a2d3214fc43708762e5206ec29f05564444a438f7681870b94088852301ba030a0b9c115123501665118a63054200b424d81730142016239ece4b2de62d1a393c6730e19187e396861e8e33523c1a146d585421562234c44f0ffe1f5c36a4441888211a212ac17304aa3d0a0afc6690b5a057c4e885e91bda175c1c447139bda5cfc2f4470789ae4702376c64f29f51b566e78ee08c9702843c24647881e1014afa46278f920dac3be461d8a4e529a30cd67700d5179e1ef8ee4878757d449683c28bb7092caf98ad6891f09cc39e82d288f3189caf1842702be00b2232c2df08563a42040c08106fd111641680f4884f16a493843dd84d608120b7c72715410406082892681eb04048168015003217b40da80f50202109400f8445102a016ca9d846529320f1c1ee8427087a05bc2da8185031a40bc247825b1991109e2f6868b16a22d545ab8b4b0afa096c89b8a0d225d0f7600a801f0b260f7421e816f0b6a08340c243dd8bda1a2c5a88b330faa29acaa1893b0f8a0e545ac4319831a599a106ce4b240e24e4535418593620e9459d416f94d6599c49d8839031a482c23c40f58032040400f801502de40b407a8815030a29ac49d85ed036a00cc345901d158a06042c5839517950616549803281eb00cc535893b122e17b4345863d084a205402d80f506ba0f746e68427230a061421083db00cd03d6535893b122e24e448f85ed0d1618f40198673036a40fc0c08c7f0b6e208c18c8421028a03d4106418586ba31845e3882303e219b40a281851ff50c66339859f2e0a2a645e5420d98c2253c62b4185841a4c9c36780b88203005400f80190bb6179c30c861d083a16d40f784350ce62bf453584cd14ca58f4b3387bb12760f1c1eb834b063204040c2886f010e22ec422835524922cdc7088b348c3b18640f784350ce6107434884cd14ca58f449d83c7069a0d2c18c891724160fcc45d961f28d610ac1aa875b0f760e1c499814510462db230cc673086a107434884cd259224ec1e383cd07ae0d2c9058b51169618745a645e7803e176c00a8b53087a381c0828ba48bb7006400f80150bb605bc0198a6b127624fc437920b11ee179c3b886191916390c5e6842327ee383468987bb018a0514644853928ca57b46428c47090215fc044904c8c3319cc4da88751799179e535893b241621bc0198c592dae10843dd87fb0eb6179c6ff8bcd0a7216e464245e7884219cc2db8c8a8b4f03b43c044c1825a04ac04b82a088e34f1c0b1954901b2038c15180ef012e077a12fc07f043106761a48ab28313027c49b40af8612079a00cd5db0031019e62789091899016e212805a803302bc033801f002a062412f801908e226dc0ce8a9f133d11c621a848718c62a7c5eb835710d6328a00cc01916b626dc5de425f815e007c0c4801504be3232130ca9f14b2343c4268da084bf26dc6ce4189815e019c00f8015193a19dc40284ee815f02bc0c4801f00ce01b412f8261098226dc2a483e98cee1a444a2883707d211c460944c1883a26dc03685490cee1a4499d8945069620dc53a425f815e062400f806704c2097c2604583a4d61862260c06d098216d400f843d0cee06f42779207043647e4967841d185e2c0468e807f246627ca260c01f0982097e215841d087a19dc703869104be041449d83c70e3230ba260c371003d09860368163087a19dc9e3841d2a920a8c12f8097033e0f1c0ef418980ce01b40c480af003e0984260801f136e16d421e81bd183a2b641d244c180da16d421e81bd15a20e9460d448380fa53621d2c4230cee381c1d2966684c32964036418980ce007c05781890cee01b40cc843d0cee07bc0de8e072cce1a44082893b10de30742118483010e01fa0cccd951836065e21185b6831301b454f8198815f005400f8067015e01b4260818904c2065a1abc42b083a24ec4a28a330e31098620e843504c2154c33a83570a172a742a48c7c86af235446d8afb2c7109862a48bcb13522f4a0cbc48700da10742a48c572e0e236c47f8a548313019c0368015003e02bc0c4816b0c5216d42608435278e06f45168bd10a9231ec1e692350d5e5b343ad87bb018a179c1308c5d085629844978311094a0b8c0cb8cbe84c31074b8388d510de344c01c8435079a1abc3de92350dca234c46088a903da0b641a58a950ebe031c1ab815304c2215c1958007103a1f4c1cf4189898210d403681890a15154e46788428313152429f84831942062463f453f97aa281c5e9450b80da326cb2683cd133513060368a5900da058c20e8435278e2a7caa482a3012e067c0ef83c70e26097a0c4c3cd031102be00a8067190e01b405784c10b6a02bc5e681bd084607b46448a3f0a3621ac28588cd127621bc90582010b4e07fa260cbcd190e322ca57898b11fe2252241d4af130e24643e284230c9616dc51594b8815f0f9452c8a9f2a9218bc6458c59018a32142c084830a7d019e0578067003e13042a9819d887a) (q (ReplayFast.packedGroup 6 0x33ec1068d0e81eb0aec1a040038332000c41680090d160984229813f01ea590c14e87270d2206bc4a2883708be0d3c23d8c60853b0664416826108a60024001813f0d1603d4b219549278e0f9423882a303ba045409685790d2a24ec4a2920b106e266422f8675035e0a741a78433032d0bbe63096412c9906161f6842d06ba514c0c295a728b200b2130c5a103330024001813f0cee1a2c07a8261086e0a740cc82ef14d624ec4a2920b106e065caec834f11ea3332177cd830b46333a0ccc4370cee0c6414e869112762514905883711de066214ec00908e20f1c26642618012000c09f81632212551c33b82ef04c21a4449c893b240e482c14e426184c20022177c00900064864326816322125524aa38677278e0f9423882a30c5e0f1c0ee81150d225184096893d106226cc74b879f0f9a37e44ab952d1b1903d6aa480e302c644241f680a708e207a431c87450e86166424784a901ea586a14ece4b01fd066647a8d2a832f23d4680413f87c204fa001c82d0332000c630882d0f7220b40cb8bc6810f1ebc5f940038cee066400495470006021c5fb40038012551c18b81bd0006108c33b85b71a19021e23d8bee800710dc211867703de1a44b1e9667127621bc905808703fe080403f87f90ff6000c0a880b10dca16ec00388bf12b2147428d8766833320b40cc829d17aa10844848bd2853b066441684930f0e143c20f82ef193632842c986750d2224ec4a2886f241620dcb6a87fb153a03143ad8c7f0f120a72177c41f001252c42db898d0ce61c3433a88370a15066600481992a8e108433b82ef0b6e307a177c6770d2224ec90584210ff65b5c49c920703de10dc99d963d099a47e41a782ef01f205dc34388650bce0e442dc41998012551c20f86770d2224ec437920b0ff6230c99d96d5018a383c0de86770d2224ec90587fb0eb61e1c30f81990b6e10ec2c987891ad60a769f587a30ab21bd414e4211842215b42fc44698d0a3a5c4d987871cf61e8c39f84688707241c1c1461f8cee1a4449d81ef084616dc04383a48c2f482c1d487bb07e516e63e28c148b4320b4249c0090926551c51f4493801220b4aa384459916213462c43f3a7ee5b5c5e341af988e31046228433035d0de60c68534858f17ac30f938e84d337543d04267ad1e1d1a0c2c1f714b905ce21d80fe81eb18bc9e28512808b0de402240e197be0f345f0404182621b4c473804081bb1fac8ef406d94763042004c009159203d2033c44f277e10ac0768067080e0252033c42b05be03b40618465062226ec0b9802c806706d480e400980ce00cc06e806d01ea1cbc3c384450d22038449c893b128a0d748169207241620dc3b481852d1651ac8fc963d078e1eec0bb80f907fe3b94a9296811b563ec43238008830b1eb45d140e180da1cbc34889391276481c90587690c2e1e04725826681bb019c036803301ea1cbc3c384450d2224ec90580e101ba061436f963d01f25614532841d2c3e0fcc3b2834f16d1099e0368bb70d6a2e020c2c0dd088a019c070806d00661cbc24940dd80ce01b401980dc81c301b4019872f0d2224ec905876880cf099c33b868b01c2019caed8dff0d2224ec07a87870b6a061436682c7086e2ddc1348b3c858f20bc33b8691128a20dc49d886f03de599c703808701f201fcac28b3d166e1dac59a41858cee019c6ff8691128a20dc49d886f1272481c2da80f5053e061472582c7028a13fc39e89c9074913fe3c386690d0a4afc3eb87dd03161e2416087c90932499a163c82f1a265c1c59e42678d160384033844501ea2d342108b570cea1a4449d8945241620dc3fd875b04ce2d4c6ff970716662d44366826884cf1e1c42e805b150a40b440a86570a861e8474a81c79d6a43ea070c06704ce03d4222872f0d2224ec90584ff01ba1b7cb1e80f9086e251441b8787058e56140e3910901c2292c13541c78d2224ec905841d1342279206ec44501ea1cbc348893b241613fc345863d084a016c8169513102a22241e385430f9a3ad4348893d106224e490381c70fe6392c06e8b6e89ff2d34a918b5884cf019c22280f510ba1b34133867709271a4449d8945241620dc36f82c78cee254c0e3426796a62d644898b56838f2e744268b7480cf019c33b84ff00ce47bc49d920b122e5bccaed80f5038e37fc884814504ce1f1441196d719f61b3468742678f0e10b40f891ef1272481c6b586cd1ff636841728e1304d603e452541c780ce47bc49e88691276482c4378939240e5bccaed80f50d16071c3c382670d9a0b1c236c59307290b1e610817b1c2603e4ac2859317c204b41ed961c84d3482c21087fb0eb65b5c3dd886f118614e4320907884cf33ec60687852dae383471c81450f7603143ad88c305f257b42c990470f4604bc1638dec838f1a2c07a871b0d9a2574adc8e391a1a230c19a4067888a576c1339109028a37fc07a85a1083a0f6422786c309261a4423685b7127a318463f8869069e071c13480668b43111462c85a11915099e34584452bb603d43e085b90ce21e1c249869104ce24ec5e38c5f18ae1b341ca8c630b16190417592df18b5124e33a87270d9a31f2133c3d9088a03d4348846d092624ec1a78bcb24162f14b6b961f04de0f7c3e187bd20c2099c849467187b2107422280f508665c1c1d1885b143a38ac46a87bb0ce2) (ReplayFast.packedGroup 6 0x65e053812882e71f7c0c5415f91e24df2098c6690cc2148c2e740f3ab1a044c08781b1033618a427c85a90add03865488c02819705ac500408795125b4494680f680ff149c99f405da40e22a41fe886480b325d4b6b40298186130408a82a12a3a00b2001c029019601fc001801500b20024014816b0b6a0064339801f037a29ac49d893f128a21bc90588f7106e27cc0708bcd14425a142108e392dae07b41008c870eb61eec06285390b2657b46428c89256a1204256857f0a32139493d905300ba1694422407f8006005402c8009005205ac2da80190ce617b400f81bd178e28542118a6b127224ec931891f10de482c1f987bb01e6316421a80871086153c1f087e90fda310c62f80ff18b615fca5284ad00fe17dc324857281ff029c31a85990e8a13cc9c491ea81e701640018015003229ac00f893911820024014816b084a0fac4cb838718ae0d543ea839b00b63102065ca5900110166014800914b2000c00c86730d22251441b893b10de007c21e96671272381c0828059005216d400481bd019610f400481bd17ea108c0d740cb93e612c202cc00907d610940148003003e10f40b5966702ee289420495b08053000c00c8673002a007c004805900521a444a2883701960384222843513e604fc17740cb97aa21345e340298052000c00f843d00b2006433980090d22599c49d8945031a482c41b80cb02c6442409f80ff13e6065a065c0cb13e62572065cbf711ea2fba014c0090006007c21e8059003219cc2f6868b0d22599c49d8177031a245c014814502c64b044118c1480b3000c00c8673002a007c02c8a6b127625149058837019627cc22280e1ab860022065d4af18c101b632f887280b3000c00f843d003219cc703810500b20dc40794059800600642f68a6b127621bc00f843d2cce05dc004868b0f9e00a61f585c280070164004800302d620b40368a5900522f1c20c8bd30cea25945e8866909fe164c5eb8a6b1276251490588370ff21fecb8387bb0eb62f2c1ae83e12b4e02940af40298012000c01481a1014a0f840658a5900da0164416850f01c21c9c30b92ee81c332746258a6b069e0f5cb594029819601b4004800300b205ac41680e1083604c4640850f14d631ec49d859310de482c63e969f0ff603144618183005231e2098ca9d11b623fc393869081c3000c2d480090c52032c0368059105a03842198a9d079a377446a88db07ee23fc715864d0cd21d6c64c891d1d2e12cc34987dd192215e423440e1801205ac28784ff18f5032e036841b03da00240018a5900b205ac4168a1518be19d4065835d07c202940d08c6314d624e449d926310de482c6e686170ff2101462e87bd0a36414c1ff85a501f2072c4b540cb8cea106cb208c57010e57f41d186290b52236c3dd84c711fe1ebc62e408798c6590462b867307f501b602c8009000605ac416954714b231645e6841f0a1e321c0368c8d14d624ec2c9886f241638343fd8c89018a0bdc0c18c8500530bac014406d8cd2002431485a90db9016600480030196021c02c83e1001205ac33b8437083213bc903821b01f21a4449d920b0ff20ffc3dd8aa680b300240018a590262016406580872a8e10dc33b8a65099a0d3c07040598012000c52c8131019610dc33b84ef240e47e40bb8dab0d22133449d83cd241601b4227878700b1021e09880cb086e00240018a590cee05ac27792070436113c3c380f906860d14207840505ce021c5f683e1014a09e41e183bc810f00240018a590262032c5fa841d0cee13bc90391f902d65c1c0c688db17f223fc27f80868263032c14e8002819700240018a592a8e0c64065835d07c2569c0d0813117de30842108a6b1276482c96687f90ff6306c3dd875b0cd2164c0afc15f141d04c606583190cee04c4348850f0012000caa3842303420d741f095a702d624ec437920b0ff21fec3dd88c30752496c6c98d970c6a4a64a088d888263002400180cb2a8e108c52c831903420f841ae816b1a1e29ac49c893b1a16498c437920b1b9a1fe420287bb07fe0ea492d80f91a1218d418384ad12d5032e004800314b2551c33b816b01962fbc10686911276482c96684ff1835032e004954702e60664287841f0012551c33b80030b6a06f434889391276481c437920b040207fc3fd80c50196031c882875b065a04c20b9c0092a8e19dc001816b0b6a06f431485a908460e94287839102e61a4c2bc82610ff21fec3dd875b0bca131c32683471d2e1f7423442619302262c903883504c105ce21185b502e624e21d2c5b5037a33ec538843b074905ce49d817307cb21bc0d743198012000c52c954702d60fb405380a506323034106843b0c525a240f2431980060024aa38a5907da029418c867707ca1a44287841f2a8e16d40de89391276481c437920b040207fc3fc87fb018a032c06387bb0eb604c4a34832d88760cb46b343e580060024aa383ed014e029433b816b0c5216a40f2817702e61a421c8c43b09fe359a0b9c9391276481c90583f7043219a40b94319801206f467d8bef0876187a14ec677001216d40de8691083a24e449d920710de47e421b8677035e13ba106cc0d041a3082098c21b04320194098815310ae206c55a818d15c9098610c81afa40e07bc10d822f00fd02961f6835d04de514cad380a5005a0444172897c8333))) (q (ReplayFast.packedGroup 6 0x20fc764484387a21a4241ed64f26b120e6247825b0d2120be29f84ef0a5614741188518903b100ca8b481b83a2211a402c7c110071074a7f47ef87ae14d23f5c097014e0a02218c4c3130a10c23edc48f259e00223e9c723069e153a3e7c0ed0ee255ea282c5050096129a07dc8090985000e00180fa8f83000c82847b9800628623d7c00313d51eb60018a108f17000c7fa4035800600d23c2c00310a51e060018e508edb000c6c3433b80060cea1eac00307a91dae00191588ed3000c76b474380064b7239ec0031d7d161e00185868e5f000c563472780062d72391c00317051c6e0018cf88e1b000c63a46df80062e4a36ec0031b6d1b4e0018b128b13000c2c446c38006371235ac0031a791a860018c168d2b000c6be4693800635da348c0031add1a360018dae8d17000c6dd4687800632a233bc003178119d60018d848ce7000c6d1467180063582324c0031a5d191e0018dc28c5f000c6d8461f800632aa30dc003187d185e0018dbc8c03000c6d245f9800629022fbc003192d179e0018bd88bcb000c64f45d98006320a2e7c003191d16ee0018baa8b73000c6cc45b7800636422d3c003178516960018b9e8b47000c5a445a180062ec22c2c0031a0916060018c648aff000c694457d8006348a2b7c0031a2115b60018d2c8aa7000c52f454f80062dc229fc00319d114e60018cc28a6b000c65c452b8006314a28ec00319a114660018cd68a17000c5fd45078006308a27dc003185913e60018c3489e7000c61e44ef80062fa2275c00319c513960018ce0899b000c2c244c9800630ea260c0031b8112fe0018d808967000c67344b18006356224fc0031815125e0018d628927000c6af448f80063522245c003177d11ee0018ca488d3000c6d64465800636a2222c0031aa110e60018d1a882f10dc91a42458d021ab412286aa84c3004c008826102350ff63e4835d07be09343f88389082e28221fdc7dd0f150fce123842b245e254481443e988024bfa1f2c07709910dbe21583ed2c260dbc537873b06c2080a1e1c07d1f950f06b268c28875319ec967851b095a15ec082928a874b166c3534357886e106c975853506ae234a1d1c093025d0ba63ff82e905810e6e0018f1319c10e46342844f1d2e0d0417382c086c7152ca304185950206148e784dd2345061627096a482af06140ab40618c6e018216fc67b03de13ea167d2f7104500266cf800380060022155c59306710a5691b800082df07bc0b742118e460f02089c44328f50386211817b03da167c0a695ab2dda21b4903891f087e08447094073a76a077a038c18b0f49007e0d5937c803303ac2c98ab100e204ba00ac11321fa01cc096400380062b24167800329920a540018015015203842cc801f191228fc00c8955084616dc5358c47191624ec31a85a710aa321c1e383e10afa31dc8a98f6b05560d8a00fc01f0032038416f800286e30904085429580062b24167829486af0f9446a429580065324001829501c2005400f8c8500320b7e21a835714d50a560018ac90006532414a42a98d0a4d8a14ac0e1037a0aa416f8019003e0a540708a6b127a20c449d8673000621541e383ed06e231dc62387d5286d0dc621a855285bf000c070801907c229ac42a893a859f03840de801f052b10f430f419b929a0a52070c003153e000c0cd8599015204bc06d80e501da066407c80e1185e19d4a6486b7183655945e840e180062b24001819b0b3202a409780e501b61adca6480ed033203e466c811b021601f416780e117c230742be89e3003259842958635183d038616f857d01c22f4c5f2867707ae0d3489342dfac9627645e242cf8e8a0b3cb5796ac8337000c0cd82df00ce309216fc0032992066c60c82a9184e15f42948bcf06e2592c16f80f907fd066e001819b0722029c1cc848b17a230bc2bf86951272481c9678ac918050e460cd80032992019c5f18c2f18360f5c33a82a90c362f420cdc00303360e64a6483910006066c1cc8581073619dcb25868d01f224ec90583a3136e11bc00f43a3886e599c0bb80a7000610ac1f68e3507d225b42ec84ea8737000c5e984b31276482c1f682470a7e51ac3dd94688733029c53b856926e21a2422893570226043c0c882411d5a024c124957f2e760b3a0cdc0032992066c00a839195922f3460e84b31272498c5ff810512d612b400c419b80060aa45648581072219dc3468945106e007c474819a87232f145e98bc90966251441b88e885530054001421f87c20aa2033c771011e03b42c98067256a087c095812f0a4653421b8cc01184e2f3c4db8c2483372f940cd8bc486c71f54300886a868f067c098c1310b9d01161288044867f10ec1cc43398cd2283a17fc42105fd0cb633c94a48633111cab140df81be0cfa183c67d1f9d0bbe1f6849e834f10e40d341c18b26070214ec76d0a0d04fe54f813e84ab1f2412a426181ca119210bc67712d105f6363817c841b113c10b4015822e00520ffc1ff1f3e0bdc7ce41ffa21e1a848af40af814e55fcb0d80af03d107de054862f0b32066409780b701c603bc0f08339111a12fc254873f0a29078e1e3939e8397059470b81cb040e125c06c80ee8397059431485a90412081c0f181e10806036404b8846835f064c1b141a1815225ea098c1f70261066e21e81050afe24c20ccc0a91451) (q (ReplayFast.packedGroup 6 0x13e28d88cb1c05002e223804f0f2e288c3ce821f001609dc13782790b32241c1ae83e102ae076c1728333022a07a454692bf0c7229a432b892d2cee1d62172c79703b6288c2c98345080a5a1c092404f843e002c13b826f088e1e1c511890706ba0f8402781db82424a44a4b404f8f0e055c1f084471446002c13b8907043e09bc13c859905d6076c1ae8447144616641a284052b9e1d1c2cc81251586013c02883b50735076e405811587560ee4424400b80161e5c08a83e10631002e223960d0b260f84172840f2b4e289c9f8802d081e569c17382e5080a111c48395f52b9e002cb1d87c703b6211a08ac4470f2e1f7c511834306820454202890707c2002a424c12103be079c0d88638908f1cb438f92470efb1dcc3d043f98b320fe22d8c1890b621df2129c76f04a61f24a5b46278f8e189a422c017108d1d5633e84c88db31e142dc43dd8a0e16e4287856e82b7108c42484588173056c21686d926e2114440d882d1f6a3a8474d83dd01721d5455c4829883a10842b7481ba6e201e42b440ad8b1602b4ab54763905a250203dc3ed248238d403d96908183030420a42fb889e076c54d423d884208f43b182fa8fef1f14aa1477d812e206a383ca2f0e0e1fdc7b145e1a52a4a5a2c4c53509de143c275400b86ba111c81483872b9e58ec00587c70ef914ce2998cdf1f0e16222c7c5e10b1d1bbe37782428bc3178402a920c8b1b1cec4f7447788ee08e2193c58d064d20668218f7b037e402240bcd8f183219ec0bd96ec8fef13547b9470789c21c1a3f1c48f09261c3435a841d0cfa1c3a3dfc3d911d51e0622582370fc51dee1c5835d07dd1dae6ec800d0c451b5e02b83ee8b7b10d402f447f8dae11fc2de89e88e4b406479281bf1fed1c46a2e838b0df62112375c42b04a2221236bc47f0dae13742678f648daf3d6c26b918c8cb337e49fc8a3c8ca3089c2ec444d891e19cc30085cf089a1a42325c769091e10f42e745ef8ad2043c35b4575820a0022084c413021115562fb85b7088a0434234450b8ca243fa006c00d2a8113f64c0898b240e20d473a969f01f226e20c3d55f030e00d212fc67b04bd13c60878568892304842b4447780a60c52233c569021e059c35b44438cb23d1a1facf47229e13648ae433790aa2352189d66d12c1088e21b9286829f142c0a78bc70d0607cc22882232e06205c9628ff11bea1c9419b831301062fdc3e289bf084a55145f690ed2be21054388846717b62fac1b5860d04b644d2189c50b0446205c0a78bc708a20c4c59b958b0d5200f2189c1bd0a16088c40b814f178e0a0e310859b0489088e5f7814f178e11442858683126a2fd43e686212a36088c5fc866302ee1efc5fb414f829e204c285414f86262cdc285814f0c5a534a0a7cbf906262cdc285859b0d5a18cc5fb859f00c22fc40a78bef218e0a0c5f683e1212e0f5c5ed961b014e3ca426b84e121720e4c86c43138a16204c0a78bef086e0fd45fc8bf502f6142c33e89e12a3654e45f5866317e60c4c0b743f58a16527c27e8bf6829f0fd42858819293e053c28543f58a16549c01ec50b007a0fd45e3814f93c2053a1fac50b1032110caa9403d97f22fdc01e8b36829f053c59b955b0a15053e5f58bf70a162064962803d2a721dd45fa8bf917e6146c18385790af648745f8403d8a1600f4a9c8bf2807b2fd433c859f0a163fc43e692c50eea206428d803d117e248454c89bf17d900f628d86790b3e1f1428583f503de2f1cb818df502ee03e42fd8921124a245c9058833104616fc3fe803d0aea053c3c043f3a92a1fda038c59300e10dbe1f9824706de155406d8e1911710cee1eb820d14fa111c1e3833b0d9a1e1c052853f144613bc295835d159219ecad38535120e2a2c903821b043203e40bb83ff284e101420995cf1cbd0cee106815794f2055a106c091006a061c04885bb006a1dac19d83c70b46124439184f10e4e10dc545920708ee1b7c245867d041a1dea23bc76b012216ec1e380350b461244391833b09e21c9c23b848a89e300d4248872306ba522c2c984f106461b7c1a58ecd204619dc3ad84b7067113c621a83230dbd124607686d6864320a41ad4091837a0cec225876b078e124414280910ffe1e4ca13864b034613c2048c3d9037a0cec1ae83c709224eec3008323091e1a241e2876b291607cc2258e87057a1f7c0488eaf0ade1bac2dc859303161e8c004837f0e8a214c32084ad2832470c8e2832105ea17ba375c56f0a1e141a248c1bd0ed60cec22583d906ba0f1c248848f0f0e1baa248c3d90b9e06f419d844b0ed60f1c21e849125a6276c3f080090eea1e3ca1392b30cfa04140bb8259043a21fc455833105ae0b64491856e89230f642e781bd06761dac225860102f600242e786010cf60f1c550887b10fa482c9298857244a0cb42ff86730b6e12ac05587450b3238d4289856f09224b342dc4857878e1f343f4942725664fdc13a8507265a2abc884856f1c0616e23bdc28525a6112c1ae878719b654d46e98abb080a01ba142c32305091bae66d86cd2a6a2aec202841300dd0a169be92d50ef60246344835d29161d041268285059901be1ae878704de336c37586cd00de0d0c04895ce90a70f642db42d38e8a0b4a36ac18b0da9213637a86fb0f51211e21584151d3e0084072881c908b0154254483f867a) (ReplayFast.packedGroup 6 0x18cc95e43cb8cbe39321dfc5cf1c1a4e143ed4309893e0d342834099861206e2029c0a1013200b2026c053077e01321e0c09314d204aa08dc09313e1008e011801d0235040e205810324550efe07292a5014506160c2851700790ee66d38430876b2a9c74f43a9a11e42247db858721150e962d685e8865b4a84a248541255503fe20e814f0b0210dc0de80ff0fde0e9207fc43707da0ed42c28549014a0d7422586490e3615fc6fb92cf10f621f4437920b24a65a7c68993f711ea03140a287ed0fd215b407f803d065a0ea40bb857d077e164c55443b5886e06f41e683a5ac9a4a3c1ab432990f61f6a172c4ad00790ae62238462851f143c6304285a8560fba13bc5af0315099613283db07ae0f445ca42658f7e450a12fc3dd07961a842c2850f0d290226044803c84571454383803c843f144c23f803c83b75a6c01e41b38bfe19142fe41ad885a0a3a070c9851b4e130c3908f3a81bf19a4211886f24160fdc1008e390cb61c2201ec22b01be00f46c780e10b6e1894a7340e18456037c0d680e104ee2e82070c22b01be00f46c781b30b6d00f606f822b0b6e076c2f6803d190a530c132403d81be08ac6c586790b6e076c12f85ed035a00f43408285174203846c6821f1a7e4b3c21e881310f6205c51b886f028a1dfc707873704a6341a10fc0df0456087a142c0df045616dc14280df0456362c33c825f0a5217b42db8681035a00f40f692cf11060b9419441db83b606b401e822b01be108c2db82b917425c6c0598d8d0cc6037c115951b0b6d0ae63ea822b01be16dc34082b9190a3d24194c3a51b190ae611580df1b16037c11585b726e205dc12f81ad007a07b4b9290811b190a164f08d3e84bf037c115825f1b1108ae1f888152b861684142887b084a26fc82281db045617da142d20b10de570c2d081ad007a344c6e38e39028a1a34ae185a1035a20544df81db084a41142fb8179007a0a1442e954b088a1dd4431846909d2094c21c422b84564b42142c1b50c8240fa12fd5390b6d087e4f085b6835b54ac06f953b0b6d055e22e88d303da08bc46a886f240e3f6412f822281bf055c91080de82af06b40ab80df2a5600f4142821f19de143ca9c8d4a843f037ca95803d02ae204c10f8cbd07ae0ae491a964d2d9a1d6c6a780c50f4a1ea449787831f7d0ae60ab80df086e34cc63582b901ca0ca210fc15701be087c1918d32850b10d41a5834d05090c8e40986810ef10a1606f88130d020c8c65983b503b605f457b92d3146e0f7c3ec8d190efe0a142c6806b18b638fc7ec80a716f10ed606f83cd2c9a549c68b432381be54ac01e841d10261a04229821f062e076c1e697072c9a235466e885529420fba18bc8130d020ae40be8af7146e031411a87d90efe5b343d4806b078e2a0a10fc0df2a5600f410f811703b5087e06f952b007a107440983cd2e0e48d446a875b2bce1ea41629096835b166c06f415793c2037a08bc3df0dcd037e0d681db079a10cc08b843901be1074b83964d11a62354346920710de482c96684650b2629fc334803d0d5e48d47068d130f761d6c0628145163e4f6c37684c7093618a431786b702ad06b608b843908a6037c0de841d035a17dc21b821f088a0cecb26845b0d1a235490592cd08ca29fc234803d045319f41ab421f835a045c21c8453062e0d2c2aa41ada6ae037a08bc0df035a111408b8a9f0bee00f4215821f013a1d0c11441ad81be11a420e8435153e10ac0d6803d03b60f34b66964d1bee48d4062868d0bee1d6c34483112812298445941ad81be11a41f08a9f08564d5c1ae803d1b9a17dc43d92ce81bf168420e81ad0bee0ed40d685f7086e037c20e84530d9a08342228df708d106b606f81ad01be0c8c222843508a6083420e845b2c9a2354346816d007a0f3c23684390aee119206fc5a108a6076c21983cb01be00f43bb8fbb246a234c46a96cd0d1a1d6c06283b9078211b4232850f0872240442a43c188a203140ed8a530ad24dc422280f9021e05dc239859509ca092ca32905508710ee62d081db083a0ee206fc5a103b60f2c20e80df077317dc387822b8cfa11a206fc68902aa08ac23284450aee10e407480df11e611dc18743b5a52618ba0d6c2b70c8606b2172cd891b1e439c6c5403d807a30641f884fa85075124b6c403d89f600f427d828303b61a0459f83d905ca1f844ed9593179e10dc1e086251dfa26749f142e584ca13ea141c4fb0b3610cc01e8813167e0f2c1418bcf1fb20f0479b8c2a850713ec01e8813050500f640982e5179e293c9b889352a7230ac0bb87cd184e309433c8c2b0d5230a42cf85fb12421ed43e2920b1832380cb70803c85cb0ed417281da876b2784600881325a630ac613867b29ce18cc614859f076a54e461243b5a59e220c0f7894a85cb204c34094d3294218b46148f491855076e34983b51aca0ee463c82e5172e10fc6ba96c510f621bca8d952b03b6303a21fc6930b360ed46b283b918f20b945cb8437268e4bccb268d72877335c434986210d260ed46b28d750cf2546c9b889350cc605dc3e687b51ae50ed61f886928737238c1a143198a360c1a172c2e52abe1a4a172c6930d02303c409859b2942534c6b9862d11ea35d433d84fc84ef3064adc8d8c83d31294b8684a283b7198c6e38d7282af392c2fb41158b3e26044c39507087d))))) (q (q (q (ReplayFast.packedGroup 6 0x1b7a02dc9c7205a532439181b50eda40c41a4805b0a9d035e20c84372cfa408c46a875b10de383406282f90ab22b3c82340198186442400c80d68a2b4f6c2f940b5816a16e2289ceb52bca1df21f1d37d0f2e3a1a09cc77f02710ae61f1826f0571141640a89f689fb2134b5e44fb88fe3c62272c6550b561f9474b444988921392274c7370efe28da272cf1b1e4611a478e44e187da046a224c449213e11cc8574449893600f484c432f80a2087a195c67f2555080600884a6830f0fb4053957f2c3638540528087016e1b2a0adc477215903566d38f35025902d605a80d50d2a10ac1e68433083a114c22d964d11a6235434588a910de482cb1684f90402587c42a92432bce03143ad84b1048e09441b3831107d213ac1f782d705c20d3412d853d06561b7408285e481ab02d40c384f9089202d40c384f9159212c4270842b03da089c1c7841d0da60f5c02f89831356200c34588d311aa23643dd87c30f7a1d6c454886f113e533401a815b2d9a344c11d80c50296051c18882d710ca0abc1ad8825109620ec06a874901620cba270c34d0893045c2754187844e061c53c8aaf09620d342754227886e10d42f2882d0961061e0748ecd1d0a1a2a05ac57d2a5602d401a814f07b215f44f08cf1086a3eeca938d1e816b15f42cd81bd030e089c05a8cfc844f15f42cd868129ce1a9c3168d1f044e348205ac14f0afa530c62e86810a921a9c69080b51a3d107e0a682ce86471d9420f88a7019d05be0bd816e862f06d455d932d0d350a3e967857e827b0534411408facee0e1c09e8f0080c3138434389e118e2204ca9594bf19160a3c627834d1f8a1a1ca5f8c8b13c231c4a95828f189e0d34409859b22b6328418b8b5900c2023c2678c9a862f1a1ca5f8c8b13c231c421a952b051e2f542cd81bd062e0fba147cbd50d0e0a3c630859b0d0e0c8c2248c7e89c33184147c6872a562f54176828f2a72326a26fc4450fe502d633d843703de1074a5782cf05be167c4c0898b02a213b4903822f106a392410d8e0d016a001c296940e883f107caa744dd8bca16042bb870c859f0b3ca5844db8b7a173a26cc7db0b9d135e33986871bee13020abc56f0c9216040a7841d02ad135641492cd0eca26244c688a5106e0b7424786d92ae5134e2b785850c9216041d7814e89a3112c1ae900a88f708ac2ea821e884318a406f42b18e860ac428c43f1884610840a742c78a320b1c2a743c18ce61a1c4ef86c286a3191c4ef847a858f14fc4ef852a85671c344ef8496834f15bc34885cf091e05ac0048105034e22b44408eb7154218040bb86850c524f1c2d48131139e0782158c743108509762b7848f0ce6173c00486010b761f140f7843d042e04140bd859f043a013c43d85b9122e575c883423d846e1862067c0cf0eca14ea118c7b110a1081e55b880e83af43248568469213904de23b84692339046e0ee94e7012b0f8404a41118546081a04ac3eb0222025c04f80a909a207440eb842b04ba025408d8dab2cd220f4972409583ba0744268809702222a7c12e842b026e134c00b8367047a36ac9e39371012a0ac4118834d04b6446a158c6b50cea0a9e1a6805e8463127c3868231092d0976564827c847b02a42688445013e025c088842b031208f465f80930622074409b84d3153e134412e812b01f2043c3ad83c7054e179c26483090cfa449a153c3c7246909763cd879d21b108f665f8093062229a44c983c0826f025c0888017013e02a426881d103ba075c2158445047a04dc1b38095047602a4222800903a20f1c042848f10720ac444e920726e24b3c2e741378856046c6d59669107a0a32088c0a909a2111409b825d0222077486488e31bd60d0c3c982a6822307444168097013e0f1c07c811d022229a4aa48eb10b6236ac15985d90c3e089c34342b3842e449c1a78585029e08c4324425d826e20b404b809f015213440e881dd0d22173c222823d231e03e40888a691d6216c46d58601124e19ca11ed3df11c60b1c2f583510c0104de05484d103a20f1c04281370d2215bc247883906921114159889d1152069c9b883f0826f074426880a9012e0f1c04284d307ee097411e813684bb1c6c02f8671100636ac3ad8765055612c211ec3f704b6134c20e845911b2227c22282b2826f1cbc2c286b5083a017c16c844508b215dc33a88d311aa236434a8a591b56228c905889f0d420a8411e93f71c720ad415981ed0f7a0be43af825d10ca04dc7c444d3a6e21da2268c1d1012e134490c95490546193cb2e44d183a20fac1e385190a3a10cc9b8852b037a13bcb2683570cfa12ca01ec4df0079133e2bd803c895f137401e44ad89b600f224dc4d9007911fe26b803c88ef135401e447389a600f2234c4d100791196267803c88c712bc01e444789c200f2222c7350079109633d842486a30d448e04443885623e21f3c59b0add0dbe1f3836e87231e1c1c8416f8cfa05ba1e8c50107a110fe26d85328627518418942d381560b4a21cc0e50a490116125804482c300440b044318c2616ca1fdc6f50a0907de34283fa8307162c0c141cb839607da212c1ef12ed102e4098a3c87eb00f422192bd07e90fde3d6871b069a14d20bac0a3004605d21f8c5750b9d0f6e9b085a913990d4681d85f523d50bd617a86e9063e0d4445888af12b62374b9c43d1806a) (q (ReplayFast.packedGroup 6 0x56e433986690fb60efc43d80c52416110206dc06d0f0a0efa00fc0010ade123c16c806d0846564c30080db003e03942c985990f3a002404085b905ca19043b291c281cb12dcac986b30d12039474382bd0f9a1f7caa187bb01de16e40c5833881df0bfc11d937114a20eb41c440e58c021dfc3c1878f0f263f2c004823d067216e417f81170476125200fc06d084615bcac980db096e1acc225817d25aa4df400f800902721f6407285b903160aaa072d2d50c021a24247806d0eca039442680ef043e045c04d810f0449045e26782e50c8246d2077c51b05b21d0439f8519099e0d2419140e58b321e4417286412385036e2dd8601083e19ca000c06d03da00042dd80db0b9e564c48183cf0c02282c33985b9027a2454463800881b700042dd848f087a01b410781172b72146433980db0c0205ec52b887b10fa21bc4348e0d0392031404285c10111036e3f089db077e59dc3bf8783018a24bc035400186ba112c03680010dbe56e433883cf0e1a1f047ec86af2d9a125c3dd80c513b60d94203892f0f063aba000c43500da106c215838f03da000406d85f90e4e593408b923508b65b3435780610a561d6c37288d311aa236406287bd069a0c44454886f2bce227c49782d705c6344c11d8865047a051c1578783104a20ec3a4907e81b7106c4818a048003083c0368435083610ac6fb92eb022e48d4b6686af11aa23643ad80c52bce227c188892f04760b8c17082370002122c25985f30fce0d342cc8089056901b6aed850700da053c20e84c901ce179c564849f01b64b3c90388d3041a56a206dc4c901ce179c036814f1592127c08280db089610acaed8507086e0f841b780e509de0a9c18484f31fae3a940d786eb2cae32fc7fd40e580da053c06d95db0a0e0dbc1eb84ee81b7576c0728507083a1a8426480e70bce19f438785a301b6029c1e6806d029e0274123895507da01ec24f8a0b0f720b54082879f1fb90396aed8507083a1a8426480e70bce19f438785a301b6029c1e6806d029e039424f810507da01ec7f040e5abb6141c20e86a10992039c2f3867d0e1e168c06d806d013a053a06dc4ef2bb601b40a780db15920c2206dc4ef00da053c07795db0a0e039c2f38437083a1a841e6845911a6481c02f84f301b6132433e870f0b4604145798eb70f9a0aa430d40dbabb6141c20e86a10992039c2f3867d02ee1c3c2d1843700da053c08d80a701b6067c0ca8093024a03e410e887b2416039206dc0db2bb6141c20e86a10992039c2f3867d0e1e168c1e6806d029e186c78687d505ca027417783ed264245e208dc06d029e132407385e702ee13bc08d80f9020a11bc24f411babb61a84283841d00da053c11f80ef9592127a072d5db01ce141c20e806d029e1fec3ad842b159209841888023197d036eaed8507083a1a8426480e70bce19f438785a300da053c0548599033204bc07280db15920dc2073d5db0a0e20b424f843500da053c07386a101de13bc15383cf09e503be40d93710346024c2b4810f0352092421c830f046a0f8a073c0ef0c3615a407c937102ee206c416849f2bb6141c20e806d029e0e3c1e687d5047e13bc1cc81b7027610ac12380e72cd103be2b4810f01f24dc40bb8451105a127caed8507083a01b40a786b12b261654350823f049213ba036c06d0d42576c28380ef093e1b34416861b0bce046c7ec85a28237576c283806d0d4203bc24f80a509de0d3c1ae83e12b4e20b42f384370d9a1e1c19d800b0992017c8a2913f09e615940659299227902de053859304da55fcb2b80b705861b2a077c0ef0bce576c283834b021a1322077c06d0d42576c28393570d66168c0488a170aee235427c920b0b26548c4d384f280db576c283841900da179c07785a30eaa1c3a077c0ef0c36576c2838419079a01b42f3867b06f103be07795db0a0e0f34219862909e6270c911834b0f9a258c24f40ef81de0fb407781310b26576c283843309de046c1a7805f025a04bc9e384f3285e0a82098d5db0a0e0f3421984f90eca200c1a783ed09dd03beaed8507079a10cc09884f90eca15dc401849f069e13bc053952f0f0e113c0f38167144603ba098d5db0a0e10cc2c980af09de0d3c02f84f302d616a434293c7116a04c2036d5db0a0e0f34aed8507105a127c1a58433071e1064176857708b213e446988d511ae164c460891f241620c4a9184f308a21a244a0832700da0b44a0482a10ad2547435c406d8992186c33c87d50cd220b424f81f32bb6141c21985a303022a64556830d131e16741aa81b30f7613bc330806d05ca07d41be8024864f1a242c981f3149e4aac9b8881b0a46069419c8479005a057c8d38426862b45f48b4846922e5017621e805c856f141c004851b019d0206040848d06fd07068a5915108e63d2a089d0ab213611a485e405b88e646fa00ac82d0dbe005402d890f0b75016e33b87c5006a114c21a820d13560a9c1a5854f0e4603b419381c0802b4dc401a8593002a1acc38a4015806a05542d18423002a16ec02d85a7041a16947da87d5062a1274073c7bb2dd5016e00a85bb105a1b7c01a85930d1211440f992ab056e148c2d2859526e215a4073817701f204bc11f80a10a9d005601a85930d12016c0898815150a00540d2937d0f060ce43eb818a888317cc71c875b27b5016e40a805b0882) (ReplayFast.packedGroup 6 0x562c9b8856910360644087818903ea10c4af2814303fb02e403f41f58ad2043c9b881910312206c01684512b1602041f19193065e04ba0f5c6730d2218043ea87f683cf19ac98f84c4817308841e280b883930484a3987a2835311cc8e341a3a32e3dac23991b4833f181c26141959e3611fc84c4193895e3c920c5c4530316125c29f88d511d1062e0fc885528ca060e00083ee83031e9c1e1821e826729b42e6801b8d7a04cc00d929682ff3d4c8b884af22fd016e02d817d82fa119423f8f5e82fb3da4257919480b73dc402d909a82f747642578f7882e712b401e8f6e82771f5409d4167a61a022a0a9cf750297469401e91e681830304330413dabd60e24b2787468277111416e83d722dd04e67508fb501ed04ce35f84990a4d04c6103880c823747b422391d6822f46a48eb84af1eed044e85490c708ca42e2078d461163204ba04cc11d0131036e08980db213e119485740db895a11dc84c405d885a03c4410965a802f0fdc247856f06921462006c00126ae0174052801701b60e3c0de800d01db1f04036841b08ba045c469920701da045414740ed896258ac38d401780024d5c02e80a50f82036c0de838f00da032c0068117002e02de287871a802f434c2bf92cf10f602dc57d831b063100360768001014a01b4225835d07c2046c00692b30fbe005a006c3e1089604c43ef827b151a0032098c44b26ba005ca13411b88561b1200bc2350fb20d7422582371d5e1dfc1e5400d88560f841ae84d10502005c00686c905c232fc48386eb264d03b61b78000814b017400080a51592036c036813101da04c408d805d00024d5c36683e115921e1c06d806d0836451422f88d501fe21bc70786dd0bca185c2b582228263046c02e800126ae029456480db00da04c42c4834f0afa1604415968a82371b34000805d26ae02941f08ac90016036c036811b0b120d3c07f413188aa0cea08dd13f01db1fbc19d82270eca098a06dc00101da030c366835d07c2569c483859301b503b6000811b01da164c4d287710f9e282c9f58703046e0f841b78728823700049ab805d0f8214a4036841b037a0e3c08b811b0afe1c6c08692cf10f621bc90580b71a2638349fb87fb05b61d2c01c8f910f8607ac3b3411b80024d5c02e87c1037a112c1c7806d022a2a2c1f08549240e125c2c98e771c9203e40bb94272d021f7c3f58129018a3834b66887707ae263429c88f504ea2a3c3384115822a01b208bc7c10e1a160408ac9f305b202dc46a40ef8a1e15b2065c4b1069602d2063c7411c7d017602e8ac90ade00041f0835d2b4e152403693570b9e112c00587871446241c06389811312262c47e883501b6032a072c98712321e1c3e2859f022a16fc32684811d2e0af40b9855881b700a40d781930b85032e2b7806d084616e436c876503fa002415b956f099e032c33940c79c7252bc966875b0ce616e40d78338803f019c2dc851b1296167c33980cb003d0176000806d018e017400440b7884607b4437920b1176344c70693f7295e00e409981530f7a0c8202ed3570b9e123c2a486010cf60f84211844b03da0414033856f05b2164c05b8519069201744c093f71c7252bc3dd875b0ce651a40b586690e25031e00093570b9e123c2a486010cf60f84036842303da16e400481050a360b7c339816b018e10ac87187bb27ee26049039263119a2a8406585f1099e15ca063c06d084600042a4860126ae173c2dc80090a360b7c339848f020a19ec1f0856f259a26040659263003f133c1728572800746649754001841a000441686cd159201b400180db003e031c2dd80350e4e1c8c2c980d6803f007c3e985ba81b71e1c1ef888704de395ca9985db00dd031e3c3882d00da108c83f80c70b9e18041ee841f0b2619cc0049077072a15ac43d8e12818f0834211888b08be0f0446988d5240e482c4378d131c1a051406280c70c92143c2368616818f5b142c090790a1e19040c185e4803f007c00780bf8a5601c67ec853e803f083403684230b9e18042b783dd083e05ec23a85930ce6481c1ca8e1310ce03e43d581c8801f0d3c003c5811fb21922001c787159205f42a19097210a1f641d583df00e20bec837858905120a4cb13905c8003083403680010846007c0019593000e1c6c32484352c9a116c91a86af0ada235446b875b0f7620c423680b515f6003c1f18599010215fc3e6864109be0b942c483df22e9003e22d88d510de003c3e691870e66251a007c35d23262afc8aa83fd07ed001e03680150d66003cadc850f0ce2001c258400f80da0054ac9838f03da10d486982d90696285c46988d5123e08bc432886f1a26383401c8147018e02fc30b95c1246a1f0c3de875f1142209435d800f0fa212d40bf81b2817f01b450b88d50696564c2c983950669001e2c989a6800701b4211801f0f82116c46a886f1c1a01b40008423003e1f0406280030e1a1374b2692350b26135c3ad85f3025602fc95a4003818a01b40008423003e1f0422d88d710d2235443788d3240e0e3c06d80f90006049409580850b2600d468986d11f76052c0a381c90426019422d88d511a607b491a86af045e1b943de8007104e003c4ac835b117a219445f874b05e214bc3b340db86ba112c73a82150cfa4a3c10b817709264d4c3f08e6a803f000403685bb003e173c06d85b90b26))) (q (ReplayFast.packedGroup 6 0x18f481981e30419013e3ad800500ae0164aed804f06aa100c204840f06d20d741b3836b016605bc07295492422486409680791d46375432693c500fa038c10f40e5878e01fc02c814100da05543c38341068a057c12c80f90c020cfc348404f878e1d6c02b805900fe054402780b307da039403681eb02bf1da491a40e5885a068a059c05900fe057a038c6730c023d24348404f80ae20a41e3805900fe003409f83df030a003c2e786730c0215bc00481ef042e167c3e2804f0ffa16e407580e4801f18f405984371006003c03840b380c202cc2c0861f0a56587c1f9834f05fa167c8a9843f09d9054602b8829078e1d6c002805900fe05440c7800d027e0f7c0c8842d0c7a061412e8e9307ee3f6c1a882c707820acc08284da831f0f1c3ad805702aa10b40c783ed0347484496d81b6831f10b403f80590282192c02b8829028609720aac3c700ae016403f815507da057e31e815e82ab20bc22683f71009054602b83c70eb6001402c807f0d9e1afc3a887cb0322192c0c783ed034606dc417815502a211320dbd54902c63baa0aac1410c9620a441781550899068e216806d246a07aa0c7c18f07dd06467fd842d0019063e02c863d00fe0f7c0af41858b4e19dc01a8699059d05be053809480f307540e781d100ae0164aa4921907da193403c859906c63c340ed879f0f2a20f476a966b101d01e690c864d2a92036421681cf221207540e8805900fe2a2409680791d620a8c0b78eb51d2e008a0b7c3ed00ae016412b84a907160614b2795910e8d03f6226851881c73d0cb358485026101f602b80592bca3ad4b3195492422058c21684e107da036407181e104ae0a5c254863911ca16640cc8f0700fa087a02bc0fd00b218f403f805702bf06d43b69016828301842e786510c3d03f603f805729922b243258a9f00da016407e814102920ac44aa863921a1050603f80572992016454f8ac90c9601b407e821702920f1c158814112aa18e20a4c42303d6050e0aa815082835324325885510f6235426c968b0562029c71a824709c61e648ff95191f61015e02b94c9017304fc006405780ae5324006405780ae02e4176805900fe54ec2178a79220e173c33986010b76002424780b50b3e05ba02bc057205a003202bc0590c7a02e403f953b14f2015c2e78673041a002424781050f8a3fa41bd8fde81730164229800d153e083453c807f047205143e0841d02a2116c0a488d51bee245c03088230c3d015e53c8a8714f203a421781f1089640ac02b892f27ce0b8466c878080cb1f04366876880b3576c032806d0282016405c807f0f82054420e8143016605566fb814882a359343384149ac9a13020a1c07f2bb60194036805901721f0420e81411fda116a05cc0592bb601940368141085a1a1403f85cf0ce6123c3e2843d017203a449787db10fe21f443c88ab10621d6ca32831107d2146416b82e3058220443fa87750012155c0828293066102e6aed882900b219cc03f85cf0fb6540443d4059abb6019403681410d0a2b2474b87cd017219cc2b787c500b102e6aed8ac910521b34032806d028201fc3b4845b11a62354903920b0286018433a856d259a1a2c90880b90ced050e3b4964d02830f1c238820c80cb576c03f81f9084600340a080fd00ca02440a187691f75050e438869081332b241f680a700f6091c71a961b0f2a1e6c3cf8a5b101d01960a095db03f2003403f80fd00ca083404c85ba81fb173c059878b0ed21aba032d3c7084601943e280fd29ca21ea07ec0090cfa07e4006869108761f6c10d8ac90f0e113c51180f9031252bc1ee898b0b2620d480a812880cb07e400685ed0ed21f1447a8509272a260439784bf02920544903867d0436086403280fd031d0506aed81f9001a108c03f80610ce619d41e695fd11a6481c0a083570cfa13020a0c06101734c2426040b38f8a018204dc7692c99026614f964c80ff01fc0c8801480ff15a4087809926fa4dc4218881b25aa1dfc3c1882d121e1a240f981bd017201b4006807f0b26026c0d281c50fae050c02586d48137108c106863d01361cf4b269161230a5b3491a82f707de03143ad94650ad9026e33986910166180204cc0b9028215a404d811d023e043c9b881f30cde02640e2805102aa464c7438185043e1d4ca214155813615a40879371038a014408e811f099618342888103834606542578f20813319bc487800d0ad2043c40d937103220054344845103e618f40db81391982026408185270e9e248c36b41418136031440d9371121e0644106882d02aa0a84036800d034a07ac39e96cc81374dc40bb890f0322083400a81ff010a124404d815500da00340a085590eb638e4aac8986828312442b4810f26e2206c106882d0d1211440f9804b07f600b42ca81410c7a07ac1d0873d0f461abc3ff8294813707fc2b4810f26e21a240f982072326057c743877f0392083c58c809b028207f20e4c569021e4dc40e4868f0101083e1038e870efe464c0ff84910ad2043c9b8868903e602e403f81410136036a103c1ff092215a40879371121e1a240f984310ffe02e4006807f0cde1afc36395e5143e06943a7805301361d1c3d141ff8ad24dc40c8882d025e164c2cc83e30abe1e743cf86432642076c1fa84a10626512437f84a31e5a093c0ff853483231a2422881f326ae) (q (ReplayFast.packedGroup 6 0x13c039803900fa036421580090b9e04142c985990d0a18a490a9655011a047c05f830a81b3166c01c834d00be164c2cc804f02d6094c06c8aab0f361e7cb738a61094a070206cc6850c522aac87d83da817f008c05182e1197e042c24140918b3602ca03ec59b299200e4039805f004e01f425f80090f5e0d3482f407d8b36009ca64803900e601f441c85990b36293c2ef860105ca419203ec0390ad2043c35b8a6104a21e6c795403980be166c039853900fa532428c81bd0b2613ac25985990af2013cb16800d0072119c228856907c6206c08787430f9a10ac42286b72dd6103c1288ee6807301b40f6851b0aa614ac33e8105060e4b3c43d887f10de22fc4198d131c1a15cc01c81350192118c40f891111263c5c9b28f1480fb166c02f84b300e614e403e87950f3e4b54295804f299258b400683d5017d01f62c980350b36017c039853900fa013c40a8519086a58b428c841d012201b4006845b1d860cda03ec5930b36017c25980730a72166402794c92c5a00341ea80bf0a564b542b485df0f22047c03e40bf8a3210d420e8df680e71e1c192405fa992017c3ca859b0b3201cc059804f0f0e1e0c00680bf00f203641238ede81b316a4342805f0f0e1e543cb87910b26519449181231486042476182530ba6160a05fc49112823b02059d62d009d01ce2cd8073009d00ce3b6803280bf166c027962d00bd026e320903280bf2b2402f407d861e4a84224405f80fa53242cd800d105a4b54248894100bd01f62cd94c9001a192c036804f0b32091c039820d00f201f43ee87d70406519406296cd077d01f640494f70f3a296a03cc1b50eda190480b4073814e0fb40b58e350f36268a037c1790b9d017e3cf8ec0804f009c027816d0019017631d84a703b5016626193f92dce09a202bc787089e288c5348ac2809f003c2cc859300b201fc31c805f009e00d402b812301661664816800d07be10b4102820b00de0ddc736864d051a1e7c3ca8a3680af003c2c9804f006a016402f85990c7201fc02b835d205a00341ef805d00de02247a380e103b61e7c7bb406f817e146202bc0b3009f017c02c800f0b3218e42c9805700fe0f841f683eb02de050404d806f07ea0fdc3c38073089e013c0ed40739bda128441086bd0dfe59ac7a18ee080df017c0b783eb07c2016400785990c720bac786806f02c6078202fc059001e166431c859300fe4e7cb4a8073017201f406c80e300be076c175807881c701cc00780590b3218e403e806d00fe4e7c05c8141042e164c04d843701b2138c02b88292d2a1e54b73804f07ea113c06594b101dd036603f8059273e01cc05c800f0b26166431c807d2d2a04846d380a703ae01e43ca839a80fb552409196b480e7003c2cc85932d2a4e7c02c8639041a45ac8c2879f230211a401e91751b4e3d3a038c6c10fca202a02fc0a70772076a027c5990f3e5b9c4058eb50e3e1d1c05391a903523dda007c00f009e02cc02f8401080a10b403e8787144653c41a083450f46241c071960080bf017c027805700b201fc03880b32a92058c0b080d901c60ef4207835f1d620624a7880730259038e027805f0166003c02c807f2c3602bc053863903be39ec9da409b83de19cc30080090d2216e43ea818d2e4901c6007807d0f0e1e8c2278a2300da016403f805f273e013c0a0821700ae20a4038809b10de482c6e68d130ff2103c20881450f7653c41a0834507120ed4125960081371da43c3939f10f6235410d821925d603e43b682b107fe0d0c20782bb04e20e0a03ec06d00fe016402f939f009e050402b882900f2026c03e886f10ee23544c6970711ea19d203ec05f273e015c03f8059009e0504325809b00fa0834053800f1a2638340a280c5032e4ed40f286390e8a0b4c87687a2813719cc30080090d220404247407d9052050a03cc64b00da0504158814880bf576c02f406f80fe192c03683c700b205240a0405f80be01b41e3804f00b201fc0a080b3042e06f40f5809b06ad017e027842d00be02cc0b7921902c201e4096864f2cba29a202fd53b009e015c02c807f01660fb40b7812d01f203f41fb83c72a76016403f8141042e449a027c00f00ae016403f902d10520034216813f041a061402783df00fa09743e0806f058e017c1e0407d8f0e1e8c4e5842d03e20d7422593070f0e288c1ef813f205a09ac03e829b1d2d01f611b90a30dee1dea027c059205a003409f863d041a10b41ae844b00ae01fc8a0804f00de1e1c5119525062e09acb60406f87ee0972027d02d001a04fc10680590c7a45ec21681f106ba003c02b807f28b201bc12e804f050602ac3a282d30bba08aa027d18322823e548b585310195003e02b875b000a013c03e835d205a064400684050ea204fc007945900de28d2007c07f00b201f4816800d00ae20a409f8185041a1d6c0028191080a0d74225804f2b92003c96d825d01d619b43c38a232a4a06b203ec07d2b8601f4027875b00ae016403f814101ca054431c80a901c60554036815f0ce6180434884e7124d0556aa4921102c6286c96d838882a3039403e804f0eb6015c02c807f02a2484496d894882a30504036815f0ce618040048691124e10942b0917a81cb016403e804f0562038c31c80ae81c701f40538059009e1d1416985dd043e3a8cabf407d809e016403f876d036a) (ReplayFast.packedGroup 6 0x6ac0c4822b242a376c027402189e2009c487868908a201c414282b100ae01fc001882d03e6294440d9071002e10ac422825100420ed447682e302321872038c05700fe37fc2288003004e091c12585ef09e2206c9b8859506fe19043a280ab0ae23b6c09c405788a2009c41689410d1201fc02b802500e201d4320942b28d101d641689410ad24dc408781c50c1a464c4e94071804e20b44a08057004a1144344807f03e61f1ca5385d10b9201c41f6837506d6190420a80c10d621d5a038c451004e20b44a08689121e0b341658ddb2326029c3f2820d00a1015e03f8dff00da11440138689121e0ac414280570f761f1c3e495430f9a2af4743405780fe29441c440538142002a028c82d12820b4c001856926e2422c2ef810f034a422402984fa809f15a40879371149e09040e881cf253a5a8c09740438df627f201cc62d0c52013a019c74721f60842005c051025d000e02b859b007216642c980332bb6002c00180270b0a0f9c38d84350afa15e46ff80e7008600d412f8777246a5b3446988d50eba1d8406680c9118221bc689814726e20f8c0bb87cd073e0d641ce4043804e16142be857f0a3603cc324867905ca1f5402181070ae5010e48292530a8e06ca001c71b0afe15f41f385790b0219f40828dff00da003402183cd0005015e2cd95db0066164c2bc80570b724b344c488fd1bfe0ada02bc00b0066166c2c9857900ae124c258851b259a262447e80cf00b9015e243834b00ae166c2c986dd021a179202bc00b0b3600cc2c9803900ae12c405b805d9bfe01b202bc599069642143cf907b0922177c78b849b20e9010e25f85850a365242019c59b009d002e2cd804f0f0e002c01982b92b0a221c052811f149900ce0058787089e166c027882d0072164c2cc803305ce010c3cf873b0b1a0edc40584e50f6201e42278787101e1934202804f0412017c2f492a11e85010e2c9844f0f0e288c01982e70a4e1014209840f0016166c027882d0072166402e879d039a015c02183ed00f1010e22781f70d0a2924313824d0716010c38240578b3600cc202804f00160b9c20780570fe2292202bc033080a166c027800b0b32164c01c882d089e1e1c511932300ba07340f382eb00f2029c0d881df010e015a02ec787089e0edc289880a8067002c3c3844f0072164c1a08033102a11ac58482bf0d821e82019c787089e002c2cd804f068220b402e879f057e0aec1db880b16121ec4a34803280bb002c2278787068209cc01c859300ba1e841db807080bb166c01c844f0f0e288c02794f12aba10a41f8806d0b3217841ff812101f220b42c9805700ba0f742248769246a116c9508f8b11a61604903928f1ce901761e389e70419015e41680390b36015c1f38585079a134a02bc79d0b26166422492a12121002e22787871446166c02785b5105a00e42c9859900160ffca78834100ba047c396827903ee10a4282808d009a0f72005c7870b36013c202932300160294335815d08c1002e3c3844f00fa002c3cf9502801700e42cd85990b2620b4202932300fa07dc227808d009e1e1c511800b081e082402f809102de0bac02c809529da015c3d0807510021cc4199812500a2112203ac8110e5a01d204ac6bd151206ec4c884a50b5a076c2f1864d1bb5024601c809115120ef2048c1df29da0622046c2b10eda06d41f7809a80fb164c3c3859b009e00e42cc807d012237fc2029323011902460908718811b0f5401a83ef1e3202242c4407d8b3610140058787089e013c01c8599041201649c78343024201d43d083b70e9a202a03ac0390b36164c3cf8aab0b11016600e801100b1017e2278787144606c40ac816900b3025c02b400b8f0e113c2cd804f0072164c6ea86c10f3a0edc407880b0caa193402e8dcf0df21bec2f4805900163ad202ec44f0f0e288c2cd804f07fe53c4770811f0852017202cc59b0b2600e46ea8787089e013c02c840507fe3b84539805d8466029202cc5990b26480422787870f3a203c32686550072166c1db805910161e6c02e83430242112202ec75b000a37543c3844f00ba0ec4770405d809e0b9c32095a0809b0ac403681bd01fe143c36e82290bc900e6564803900be1664026812300ea01742178a9f2762081202ec03900be166c2cc859329920034046404d8b3616642c9805f00725324046804d2dca0494074800c809b166c2cc859300be00e4a64807d011a003494181f101d210bcb168e01040a0494327864d009a542466c80bd153e26ec3b5805c811b4a0ca4e827d04fe3a6400886bd094a112203ec0390b36009c3b14039a99201f4248803880fb00e4091892f01220484039805f0b36164c2cc807d012a027c25282ed001a192c05a82b120e241847db8f8f210e0c7c29b8e2b091d01f62cd809100da00e40918121010a01cc02f8593000201f424785190012173c41c81051f6501f601a807d011a27e43f1408d806a24bc3c887970efe0fa418e8fd9031501f629585d90e1a0d3474e40398b3602cca64859b007201f402f8183033501f601c80730b3606f4a64807d091e124c54f806d009e00342da86b5079205ac114870d0ad211441f1881b2812043c3e686b9108a5bac12887bb1e8501f62cd80b30b36532406c800900fa173c0828599001a1a44046860105ca06343ea8eb701a606ca046c59b2992)))) (q (q (ReplayFast.packedGroup 6 0x5c0b581a70092146200bc0670006003c0038001002a069c1f68518801b0004ae185b9000e1a44001800f02d607e40f6800d1592002424780170c021a149e385a90c5222d404c858307461464158816f0152096c2679120802f00542e78009020a19f40c687d51d6e21fc43e88831066231400f83c707da12ec28c400d8002570c2dc80070d2200542e780030ade4b344c08987240e20c400686010faa3adc07c961b0332146415884de801b570c000856f000e1a4400a85cf087616e4001800f02d61a149e385a90c5222d4a97851909aa113c3c381f714463b849c7802d04aa0e42003d02d00ae0032000c4530002001c54f800d0002001c00b80a70006586c04e807a802f00040de800700062a7c229800f0b6a0ac400b80150ed201b420e96cd246a116c062875b11a6235420383e9115200642ec8ac910aa3a2c386816f05ae0d3412d944b025100660038453056200040018a9f00da00543b492350eb65b3406283e9080e107422d88d5001e006425f83af0c8e1a143148ac910aa3a2c05f816f025100660038453056200040018a9f00da003c2da81bd0451005e0368015096608a42954007804e0a1c003845300020114001800f0b6a005c00a801900990116001800f001a06bc104816502221014a784027800e005c0008027003216240018015030d009e001800f002e0004013806d039623840058e16804f000c0078001002e07e42c4862902d654ba00bc0070002114c0018015001e29fc0068769009e019400b80450c5201bc013874280df16a44d588030f761d6c3c488b7149101160008003001e29fc00b8453001a00540224065809e005422980010006003c53f800d0ed201b40038287056226ac40187bb0eb6265407f80d70bb205ac27f813b0c3d013e00a84530002000c0078a7f001a1da403282870562013a032c4530002000c0078a7f001a001c00a801702d613fc022c82f004f000c00780ad014e05ac27f82eb00421f1c23d87990f121632010c3ed0006003c0b580ad014e19a43c3844f01860e34a348aa729e20d0401682bb074a1e8c9c8812e802f114c0068787089e000c0078001002a26cc2a187a7105e0fb438f87e502d61ec4a348aa701e9001e00a87c1000206f42298003001e16d4003801900da008400b80cb008a143c2c283cd246a08a401340178002114c010801707da000c007816b000e0122027c06d083a114c00a96cd246a116c17b88d50842134a010c01900da000c000800f000e16d400a81bd00421c3435a83cd0452124a010c021009e00543e084dd10060434013404f804200640008015037a0f3407640218002000c007816b0032001c2da80150f8206f401083c70e86029c02786850b5218a49e3834703c9013e00a845302ae0f3408a4049814e000c00a80af03be09b431493b4804301b400a87c1083a01240108456809318a431a80d520ee41c483a816f08fe3c5a00cc00300022964007400788a602e2000c04f083a000c229800f041a0054032844f0f0e006401a80010cd601bc024815d00e2001c966898d106e117cad4834f0a5650144434007802a001a038c0150bca1b4430b4049883a00543b4845b11a62354903920b009101be335927314e61b82000c065009e114c1068003002a01b400080790ed21db40da923520221d6c73d83ee8033013c20e800308a6003c1068015003201b400083950ed2516a00cc065000600640074065809e10740018453001e083400a87c108b62354032839500e90196229820d083a00543e0845b11aa00d403284dd0bca58b4036800115f61db44474065802a1f0422d88d3240e085c3688e750c8e041424b404f883a000c229800f041a005434280650b52116c46988d5240e482c037807103e219ac039807d01964b34b0f946b0eb61eec03f8017009e0f7c0c88171154d01fe074842f02120c4203ec0031526003a039c6850006003c36681f71d2e1f5c1d3804901d62a92024c04f259a005401a80490bca4c2436e407188a60054001820d083a019422d88d510de01b470680c5025601bc91a88c30eb600044699207009e01c43c385f3017a10ac188407187d2000c0978685002a1e943d188e300e627742f982e91021013e027857e80df01c40374075952601b2038c4530006003c2d48685001a01c44ed406f88a64214106841d002a019422d88d5241601bc3ff879300ea01b477193f680eb01bc001800f0b521a14038c1f10cd6198474280eb017501be001801500ca015c229820d083a116c46a886f00da41c48118e0d07de1d6c06287a3059204ba02bc0031bfe003a029c0030f521e9c096812f078606041158ea30c6a4e42028c72105e5013e00a87230b024c242c2404b802a01bc34840498b0a4b3434a4045802a1e2c26e40278afe1d9436e4025a246002e025800a8043037c46a4015804e013c278802108a220b44a0807f121e000c40d80570b2a00541f780450142274c029802524aa040a00ac451004e013c27880570b2a01fc5288015121e0834010882d037201448388049002d015e027890f041a00848468081009e00844878003004e0fbc02b82c9015642ec0ad90c880af009c48783ef26e23ed4040881b00fe29442788dff08a21a24001812f0456376c8c982c5253a3d0c24e884501ed013e01084510d1201fc0018027045a15a40fa9409021e) (q (ReplayFast.packedGroup 6 0x16643d487a50e7e27ea009c04b007200c4024803b00b2000c03780f1013e029c04b81d903a6077400980710c9e194cb2e808b004a20f40468032804b0054553803f004a100c2048130807f1ea43d3803f00e6218437e878300d602dc3db8386811b20f4380926101ba02da045c003071204f43d492db012620741dd407380661fa405c403180de00e4001804b00b203c401880b500db012402d4067a37e4734256919480bf108c23e405d9ebe111c8d64055abea023a029c01d0c7d0136037803480830134062804108fe3dea026d1df237e126c7b8404188ee0312019c033062900ee03b803a8067013423284ad22ed0076001801c804b0e1c1c4842b1bd5004e001804b00720164009803300a6009402080a7038e02943c990a88083012c020405380b2012c00180550072012c00180c901b500ce019807d0c9a009c0004033806600e401886bd0066000c025805900720f94029805580de03c2029c00301b501368b6847722cd00ce026804b00a607640e980a72bd600ca029c04b000600e405a8059004a004c0ca404d80960774020c059000601bc0788039006202d4024817c806301240294013809600e406484ad08ca42bc018804b08ca00e4064801303a6404c0ec81bd009a1bcc7f980412169013602580a70e8e43ec38e80a48063012c01c80310192119429890b08077000c42793ff0f4d00c60258049095a12bc2408039000600c47bd80b502f900c602580490072000c01880d5095a11948e640318096012405386f10f1a43ec04640298006007c0164013895e3c72007c00f00263c9423f90be801f003c858402180de02a200ec04d00e1006e009800f00363d9c7b784771ef1006e00d844708fe472200dd1d9093646e2009d0cb0052437a007c00f0902004c0a9801b00523e0401e802923e5006e009800f02e605ea009c00f0026064c85f40138f3e000cb73806d00ca17b4a18925525061c84007802f005a37e4039801f21ba50b47c084af225a40dc8008397107e0a1c14587470dee413a007c013001e007494190a1003644e4010829122c5008694191391cd2005cb898df9208243741cb80631126225c94f934b004217b4032860300ba3b242a89449200e3ea4889894300621b6c1214021802e37e486e928322725c4c82080631132210402f85d7067a401a00dd0a1002639a4b7392550022448c056854100cd004e73490a10b2e019400d80a10026004494b8b270d7a12842e5809c803b003c7ae8f790dea1c8400e865d0949007600c87210dea39a4b73925525064d2403280111e7e3c2c253805d015a15042a28f6f00563c0c3c9938d01623df41438e2c801f003c7ae8017003a182c01d943d0e4a008201dc01d00ba512479786e30c163c4430490dd0c0601943998e690aa23c0c941803b1e7e07ec067401d80be175404a8f7e801f111c065800f219601542cb8e69003a017c2eb9001037e5c4c81b4055801e111c734860b00aa007485f4055a87a1c9200dc1331041003e2238733019a47440078985053226148998f0d2982165c79a903d21ba152c7f3806302ce3e9a007c447019a47447348065065a443c152800f009a16a43308541003612940098011164d003e2ae928322660d8c7d380650bda39a400c85410cc2183c30890dd207a0e5c031889711324d2c4208ec9011640147f38055001e4d22066c4471cd2008400e80cd00ba1824305944921ba40dc82796df25061b8c152912d019f2cb403140cd9cd2008400e805f0baa478404acdf92e39017e94c84c30d7a0802010c03500b200e42a6401d8042017c2a080950cc2180c94c84c3003a597a065c4470e66052c8cd8029235d032600180d4818b47342238f6881870f641e98d688183475c7bb847f238d02fe001802e812b013402f85c680af00bc02c805700f6025205ec84d09490116022802f005a013431f40bb810a27d42238818817302e405d84ad08ca472a05dd19108ee46aa05cd1db026e46ea05bd1bd23ba11a48cf40b5909e0e4c09640b3a2520a447af40af809200ba000c4e9000102b6195800081530f4400040a588160002050c1e9000102762c780008137196400040998a16000204ac245000102463108000811b28f40004087aa560002041c083000101fe49a800080fb546c000407b9e6e000203ccef9000101d657b800080e73aec0004071a75a0002037d539000101b6a4f800080cf4d1c00040658cfe000202fc69700010176312800080b318cc00040578c620002027c62b000101363318000809718dc000404990260002022c683000100be3568000805b1aac000402b8d4a0002014c6a30001009e34f800080431a74000401f8cce000200cc6650001005ea738000802b1a04000400b800216449a38665005e497c2ad800b2a09003e35e84a6801b27840004009a8ea0002003c3891c0a0dca000d5db00ae01b40068003001e001c00080150b9e1a442dd843b0096005c1ee8669001219f410c96ed10f60514437920b072a383471c84ff018a1d6c28a40178002003402b806d000e00542e78ac9148e0ca2006c003001e0174001800f001a005c01485ad03f2019c02f80590002570c00480070d2200542e784ff1b5618040d081770faa0b940d989211252482c44193f71d6e1eec07c802b098e00849eb812c802f003403380012b86001c001800f002a) (ReplayFast.packedGroup 5 0x40098035002e0124001801d0c7e366c96980c3029a1f14a57870b130e24642e284ad22fe478c1bd9002800f18fc00b40058006015a000c0230092005404185990062013c00292d500fe1144040878d2792001c00086fb0dfa087c0048389075a4dba004c451010e004c02392d726dd001e00380490046001403f92d50efe00c40278eb50085001e02480150106008c002807f27924b543c687830062013c040845103e6576c00685990ee210ac101823502620d8418283030e22110c10f80ab0509001601895db0046012400a8083001a166400980050e8a02ac3d38007004a00a4761926b21da0022014c031000a02ac3a280490b32008c00a804f010600540248029001a00b403780390095009605587450046012400a8083001a166427a83010013087c75183f8800f012400a800107be031a002c031009e576c011800d009200542cc80130052001435e873f053a1be442686fd0ede012cafb80091d6a001c1e380130092576c01180050df21bf400487cd001a1664018804f002a00a439f829d109a1dbc02580850f4e1dd401a8083004a017c01f8054801301d400483ef2d6d009600a804900521d6c0068025028a00ea02acc1d17c2053c5e6819d17fd012e3d3821f00c25b447e540058046005402480290062013caed8083001a1664009800107de012c3bf87830f1a01ac1b080590012100402a87b300e204b43ad8005014606041d084a880e3004caed83ef04ca16649af84f700e204747c7908f211610fc84340718026576c1f782650b320ea202cc04b0efe1e0c03583610046012400a80010026576c1f78031009e1d6c002880704620164215804280c306040944059802a04c4acf8efe8097004caed8049002a00041f780290062008c041800d0b32029440787a70812100428692612c760e140ba8a1b0251010e0378772807f0f64911403b8ac6307c6188c07090e053a01cc043254e3a8c093402580c24b6c00980350eb6003401280391a1a0f6420b4039807236546a283b31b3500e61ec80390a1e355201cc0d106a636ca012c00d183e301c61b814f06a6012400a83c707b20f4c1c48c0d0dfa0002011c0490a06008c01c8599097200c2011c0130092005401c873f00021d1413283ef0052020c006802500124df4204840102ea028c01195c700621d1400985010a1a0ef43e7851f006900962cc80490f4a00e439c8025002a1cfc000800d00261f5c403803b1f6a4dbc051403b80721ce401280490b321e94403873f0d9e3c1c118801500521d14041800d002659d496b936f02e900e602485990f5100ce00f80708063166405740138006004c05740258092))) (q (q (ReplayFast.packedGroup 4 0x66015800f1ef6001c7b880111ed2182407d4011895600a40be807b2579001e0078f7b005637947b88019002205f437a80070052181403286610a420b02008c02b003200b2007c02b001e477c00888c913ea0082003c0070052019403d8277004a188a008c013009a00ac02d8df923ca4a0c89791a1006e407404481c313ea018c0bf889306ee4a7c377904e801f00ac80e801b0022016c0098721033e12bc7678009099e4a0c92a96e71bf24d2489485ed00f6180c8d98fe3072e15ac8d8878d001e452c059883f05ea3ff4881942d06ee0e0400f842d06da0ab4133959d0b190046015901d08fe2324009806f002100b60cf802c8023407c95e8035002201ec0df897f1ffd006e257802b0026017400d8035287a02ea00dc4af00ba0104015901d01363bd4020806500f618243018551289247d41d08fab222a4a0c018801a8057000c06081170056046c7bb402badce019403d802b00324af2018d13b0dd20be42444007a4aa5b9c008807b2245001600280068053004c00e8006804b4ef437640238026014a00ac00101220112004d5db00de000c019801d001200540068c05086a004c5658034802b004c01a95b9002a143c00e8db2802b00240008013006a56e420d80170092005400e863f25a6291c30a8d7e802b00746924009983a) (ReplayFast.packedGroup 3 0x2e0018057023a004c31f809900162c6408940118006120405f850d0225001e003801100ee4f8c00192170f4d00460018113000e003e001800f00ca01ec03c8b18801f004c0024007800600ac00387330082003c00d8f71095a3d7c39980410026006431f86091f0a4a5c9b68010803700f422391a11bf247943f3840d23c5006603d84c2801f001c399804100561cac00c803d088e46848f2800f13d9006639980410e563dc47c284ad1ebe003c008c7e71f05003e35e86c90baa1f2a003c00f1ee23dec003872100de05f400e92bc800f003c7bd8f71000e00447b496e7001e3dec0038f7100223da400c94730259)) (q (ReplayFast.packedGroup 2 0x24096821f28e61824052400980920012003c06f0026000c024800d000a13f405e8015024d0016001802f0002001c00280090902000c00c84650022019a004c00f000e001400c8009001646547f180690ace133448592e7005217b430684bd0e2e46ca004c019099e0022002c0130c16001200cc003218d) (ReplayFast.packedGroup 1 0x1002e000c002802700f9000e0048003000e01b2004c00300a2005c01180070006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41271 : (runProg 6 (evenMask 217) (s41271,get4 s41271 0) p41271).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3899 := (m.poolC true [11] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [14] [16, 32] 1 0 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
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
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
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
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  intro h16 h44 h46 h60 h62 h64 h72 h80 h88 h90 h103 h120 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u26 := (R u90 Z1307 90)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u126 := (R u62 Z3158 62)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s41271 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 Z3243 127),Z7267,(R u1 Z3 1)⟩,⟨(R (R Z695 u16 16) u46 46),Z4163,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R u93 Z1484 93),Z5105,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2215,Z6082,Z2215,Z2215⟩⟩,⟨⟨(R u65 Z129 65),Z3465,(R (R (R Z7431 u16 16) u80 80) u88 88),(R u65 Z129 65)⟩,⟨Z985,Z4336,Z985,Z985⟩,⟨Z1712,Z5252,Z1712,Z1712⟩,⟨(R u127 (R u109 Z2411 109) 127),(R Z6374 u44 44),(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨Z317,Z3680,Z7525,Z317⟩,⟨Z1127,(R Z4589 u103 103),Z1127,Z1127⟩,⟨Z1858,Z5447,Z1858,Z1858⟩,⟨(R u113 Z2557 113),Z6694,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z522,Z3873,(R Z7712 u44 44),Z522⟩,⟨(R u90 Z1353 90),Z4960,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2041,(R Z5682 u103 103),Z2041,Z2041⟩,⟨(R u120 Z2817 120),(R Z6877 u64 64),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3320,(R Z7308 u88 88),(R u65 Z27 65)⟩,⟨(R Z772 u80 80),Z4209,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5142,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨Z2240,Z6154,Z2240,Z2240⟩⟩,⟨⟨(R u72 Z179 72),Z3519,(R (R Z7448 u16 16) u80 80),(R u72 Z179 72)⟩,⟨Z1003,Z4384,Z1003,Z1003⟩,⟨Z1759,(R Z5285 u103 103),Z1759,Z1759⟩,⟨Z2475,Z6438,Z2475,Z2475⟩⟩,⟨⟨(R u72 Z386 72),Z3718,Z7580,(R u72 Z386 72)⟩,⟨Z1155,(R Z4627 u103 103),Z1155,Z1155⟩,⟨(R u109 Z1905 109),Z5475,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2604 113),(R (R (R Z6786 u16 16) u44 44) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z548,Z4054,(R Z7747 u64 64),Z548⟩,⟨Z1385,Z5002,Z1385,Z1385⟩,⟨(R u45 Z2090 45),Z5732,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u120 (R Z2888 u88 88) 120),(R Z6994 u44 44),(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3357,Z7383,(R u1 Z44 1)⟩,⟨Z906,Z4233,Z906,Z906⟩,⟨(R u93 Z1581 93),Z5193,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2293 u124 124),Z6242,(R Z2293 u124 124),(R Z2293 u124 124)⟩⟩,⟨⟨(R u65 Z239 65),Z3572,(R (R Z7464 u16 16) u80 80),(R u65 Z239 65)⟩,⟨Z1025,Z4486,Z1025,Z1025⟩,⟨Z1811,(R Z5332 u103 103),Z1811,Z1811⟩,⟨(R u113 Z2508 113),Z6534,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3762,(R (R Z7636 u44 44) u88 88),(R u65 Z447 65)⟩,⟨(R Z1196 u88 88),Z4912,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1951,Z5533,Z1951,Z1951⟩,⟨(R u120 Z2667 120),(R Z6817 u64 64),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z568,(R Z4091 u103 103),(R Z7776 u44 44),Z568⟩,⟨Z1410,Z5037,Z1410,Z1410⟩,⟨(R (R Z2158 u44 44) u46 46),(R Z5818 u103 103),(R (R Z2158 u44 44) u46 46),(R (R Z2158 u44 44) u46 46)⟩,⟨(R u62 Z2952 62),(R (R Z7080 u16 16) u80 80),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3422,(R (R Z7412 u16 16) u80 80),(R u1 Z91 1)⟩,⟨Z953,Z4294,Z953,Z953⟩,⟨(R (R Z1632 u16 16) u64 64),Z5215,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R (R u109 Z2328 109) u125 125),(R (R Z6318 u16 16) u80 80),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨Z282,Z3632,(R (R Z7484 u16 16) u80 80),Z282⟩,⟨(R u93 Z1076 93),Z4527,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1837,Z5377,Z1837,Z1837⟩,⟨(R u49 Z2525 49),(R Z6602 u44 44),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z496,Z3817,(R (R (R Z7672 u44 44) u64 64) u88 88),Z496⟩,⟨(R u93 (R u90 Z1287 90) 93),Z4938,(R u93 (R u90 Z1287 90) 93),(R u93 (R u90 Z1287 90) 93)⟩,⟨Z1981,Z5567,Z1981,Z1981⟩,⟨(R u62 Z2751 62),Z6848,(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨(R Z613 u80 80),Z4134,Z7809,(R Z613 u80 80)⟩,⟨(R u90 Z1442 90),Z5077,(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨Z2183,Z6014,Z2183,Z2183⟩,⟨(R u127 Z3044 127),(R Z7127 u64 64),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u127 (R Z3258 u125 125) 127),(R Z7282 u64 64),(R u1 Z8 1)⟩,⟨(R Z720 u80 80),Z4168,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1489 93),Z5109,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2223,(R Z6098 u64 64),Z2223,Z2223⟩⟩,⟨⟨Z161,Z3491,(R (R Z7435 u16 16) u80 80),Z161⟩,⟨Z990,Z4343,Z990,Z990⟩,⟨Z1733,(R Z5260 u103 103),Z1733,Z1733⟩,⟨(R u127 (R u109 Z2424 109) 127),Z6390,(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩⟩,⟨⟨(R Z322 u8 8),Z3688,Z7537,(R Z322 u8 8)⟩,⟨Z1140,Z4594,Z1140,Z1140⟩,⟨Z1862,Z5455,Z1862,Z1862⟩,⟨(R u49 Z2576 49),(R Z6736 u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z529,Z3877,Z7733,Z529⟩,⟨(R u90 Z1357 90),Z4969,(R u90 Z1357 90),(R u90 Z1357 90)⟩,⟨(R (R Z2056 u8 8) u56 56),Z5708,(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨(R u127 Z2828 127),(R Z6920 u88 88),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3326,Z7314,(R u65 Z31 65)⟩,⟨Z830,Z4214,Z830,Z830⟩,⟨(R u93 Z1529 93),Z5150,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2272,Z6178,Z2272,Z2272⟩⟩,⟨⟨(R u72 Z185 72),Z3536,(R (R (R Z7452 u16 16) u64 64) u80 80),(R u72 Z185 72)⟩,⟨Z1007,(R Z4392 u103 103),Z1007,Z1007⟩,⟨Z1763,Z5293,Z1763,Z1763⟩,⟨(R Z2484 u80 80),(R Z6458 u88 88),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z3724,(R Z7596 u64 64),(R (R u72 Z402 72) u88 88)⟩,⟨Z1167,Z4651,Z1167,Z1167⟩,⟨Z1924,(R Z5483 u103 103),Z1924,Z1924⟩,⟨(R u113 Z2614 113),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z555,Z4062,(R (R Z7753 u44 44) u64 64),Z555⟩,⟨Z1394,Z5006,Z1394,Z1394⟩,⟨(R u109 Z2110 109),Z5756,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u120 (R Z2892 u88 88) 120),Z7022,(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3375,(R (R Z7400 u16 16) u80 80),(R u65 Z64 65)⟩,⟨Z921,Z4256,Z921,Z921⟩,⟨(R u93 Z1591 93),Z5198,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2306 45),Z6262,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z256,Z3589,(R (R (R Z7468 u16 16) u44 44) u80 80),Z256⟩,⟨Z1035,Z4495,Z1035,Z1035⟩,⟨Z1815,Z5354,Z1815,Z1815⟩,⟨(R u113 Z2512 113),Z6550,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z466,Z3767,(R (R Z7645 u44 44) u88 88),Z466⟩,⟨Z1202,Z4916,Z1202,Z1202⟩,⟨Z1962,Z5537,Z1962,Z1962⟩,⟨(R u49 Z2682 49),(R Z6823 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4097,Z7782,(R (R Z590 u16 16) u44 44)⟩,⟨Z1418,Z5059,Z1418,Z1418⟩,⟨Z2165,Z5958,Z2165,Z2165⟩,⟨(R u90 Z2992 90),Z7085,(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3434,(R (R Z7417 u16 16) u80 80),(R u1 Z101 1)⟩,⟨Z959,Z4314,Z959,Z959⟩,⟨(R (R Z1656 u80 80) u88 88),Z5224,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u109 Z2360 109),(R (R Z6330 u16 16) u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u72 Z287 72),Z3639,(R (R (R Z7488 u16 16) u64 64) u80 80),(R u72 Z287 72)⟩,⟨(R u93 Z1088 93),Z4531,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1846,Z5403,Z1846,Z1846⟩,⟨(R u49 Z2529 49),(R Z6626 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z500,Z3823,Z7689,Z500⟩,⟨(R u90 Z1336 90),Z4943,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z1986,(R Z5655 u103 103),Z1986,Z1986⟩,⟨(R u120 Z2763 120),(R Z6855 u64 64),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R Z617 u80 80),Z4144,(R Z7819 u44 44),(R Z617 u80 80)⟩,⟨(R u90 Z1450 90),Z5083,(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨Z2187,Z6034,Z2187,Z2187⟩,⟨(R u60 Z3056 60),(R Z7155 u44 44),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u127 (R Z3263 u125 125) 127),(R (R Z7296 u16 16) u80 80),(R u65 Z19 65)⟩,⟨Z741,Z4190,Z741,Z741⟩,⟨(R u93 Z1494 93),Z5129,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2230,Z6118,Z2230,Z2230⟩⟩,⟨⟨Z165,Z3498,(R (R Z7439 u16 16) u80 80),Z165⟩,⟨Z995,Z4351,Z995,Z995⟩,⟨Z1749,Z5268,Z1749,Z1749⟩,⟨(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),Z6406,(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u72 Z329 72),Z3703,(R (R Z7551 u44 44) u64 64),(R u72 Z329 72)⟩,⟨(R Z1145 u88 88),Z4600,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1866,Z5459,Z1866,Z1866⟩,⟨(R u49 Z2586 49),Z6774,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z539,Z3899,Z7738,Z539⟩,⟨Z1363,Z4973,Z1363,Z1363⟩,⟨(R u72 Z2071 72),Z5712,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R u120 Z2869 120),(R (R Z6936 u16 16) u80 80),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3333,(R (R Z7342 u64 64) u88 88),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4219,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1553,Z5158,Z1553,Z1553⟩,⟨Z2279,Z6198,Z2279,Z2279⟩⟩,⟨⟨(R u1 Z195 1),Z3546,(R (R Z7456 u16 16) u80 80),(R u1 Z195 1)⟩,⟨Z1013,Z4403,Z1013,Z1013⟩,⟨Z1782,Z5316,Z1782,Z1782⟩,⟨(R u49 Z2490 49),(R Z6474 u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3738,(R Z7612 u44 44),(R u1 Z408 1)⟩,⟨Z1174,Z4676,Z1174,Z1174⟩,⟨Z1936,Z5521,Z1936,Z1936⟩,⟨Z2626,(R Z6806 u88 88),Z2626,Z2626⟩⟩,⟨⟨Z559,Z4073,(R Z7765 u64 64),Z559⟩,⟨Z1401,Z5016,Z1401,Z1401⟩,⟨(R u109 Z2122 109),Z5774,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2921 113),(R (R Z7068 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3384,(R (R (R Z7404 u16 16) u44 44) u80 80),(R u65 Z68 65)⟩,⟨(R u90 Z926 90),Z4270,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5202,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u109 Z2315 109),(R (R Z6294 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R Z268 u8 8),Z3613,(R (R (R (R Z7473 u16 16) u44 44) u64 64) u80 80),(R Z268 u8 8)⟩,⟨Z1039,Z4517,Z1039,Z1039⟩,⟨Z1821,Z5358,Z1821,Z1821⟩,⟨(R u113 Z2516 113),Z6570,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z477,Z3793,(R (R Z7659 u64 64) u88 88),Z477⟩,⟨(R (R Z1224 u8 8) u56 56),Z4925,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z1968,Z5546,Z1968,Z1968⟩,⟨(R u113 Z2714 113),Z6833,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z599,Z4104,(R Z7798 u44 44),Z599⟩,⟨(R u60 Z1422 60),Z5064,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2174,Z5978,Z2174,Z2174⟩,⟨(R u60 Z3007 60),Z7092,(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3454,(R (R (R Z7423 u16 16) u80 80) u88 88),(R u65 Z115 65)⟩,⟨Z968,Z4325,Z968,Z968⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5228,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2382,(R (R Z6342 u16 16) u80 80),Z2382,Z2382⟩⟩,⟨⟨Z291,Z3645,Z7496,Z291⟩,⟨Z1105,Z4536,Z1105,Z1105⟩,⟨Z1850,Z5422,Z1850,Z1850⟩,⟨(R u113 Z2549 113),Z6658,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u90 Z504 90),Z3854,(R Z7696 u64 64),(R u90 Z504 90)⟩,⟨(R u90 Z1344 90),Z4947,(R u90 Z1344 90),(R u90 Z1344 90)⟩,⟨Z1998,(R Z5664 u103 103),Z1998,Z1998⟩,⟨(R u120 Z2776 120),(R Z6862 u64 64),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4151,(R (R Z7829 u44 44) u64 64),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1468 29),Z5092,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2204,Z6050,Z2204,Z2204⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R Z7192 u16 16) u80 80),(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u120 Z3310 120),(R (R Z7302 u16 16) u80 80),(R u65 Z23 65)⟩,⟨(R Z747 u16 16),Z4195,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1502 29),Z5138,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2236,Z6138,Z2236,Z2236⟩⟩,⟨⟨(R u72 Z173 72),Z3505,(R (R Z7444 u16 16) u80 80),(R u72 Z173 72)⟩,⟨Z999,Z4378,Z999,Z999⟩,⟨Z1755,(R Z5277 u103 103),Z1755,Z1755⟩,⟨Z2467,(R Z6422 u44 44),Z2467,Z2467⟩⟩,⟨⟨Z340,Z3710,(R Z7570 u88 88),Z340⟩,⟨Z1151,Z4604,Z1151,Z1151⟩,⟨Z1871,Z5467,Z1871,Z1871⟩,⟨(R u49 Z2590 49),(R (R Z6782 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z544,Z3954,Z7742,Z544⟩,⟨Z1381,Z4993,Z1381,Z1381⟩,⟨(R u120 (R u72 Z2075 72) 120),Z5720,(R u120 (R u72 Z2075 72) 120),(R u120 (R u72 Z2075 72) 120)⟩,⟨(R u120 Z2877 120),(R (R Z6944 u16 16) u80 80),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3351,(R Z7376 u64 64),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4226,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1564 29),(R Z5166 u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R Z2289 u124 124),Z6214,(R Z2289 u124 124),(R Z2289 u124 124)⟩⟩,⟨⟨(R u65 Z226 65),Z3555,(R (R (R Z7460 u16 16) u64 64) u80 80),(R u65 Z226 65)⟩,⟨Z1018,Z4472,Z1018,Z1018⟩,⟨Z1788,Z5322,Z1788,Z1788⟩,⟨(R u49 Z2498 49),Z6498,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨(R u1 Z421 1),Z3758,Z7618,(R u1 Z421 1)⟩,⟨Z1191,Z4907,Z1191,Z1191⟩,⟨(R Z1946 u46 46),Z5525,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u120 Z2660 120),Z6810,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z563,Z4080,Z7771,Z563⟩,⟨Z1406,Z5024,Z1406,Z1406⟩,⟨Z2145,Z5796,Z2145,Z2145⟩,⟨(R Z2942 u125 125),(R (R Z7072 u16 16) u80 80),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩,⟨⟨⟨Z87,Z3413,(R (R Z7408 u16 16) u80 80),Z87⟩,⟨Z936,(R Z4282 u103 103),Z936,Z936⟩,⟨(R Z1628 u64 64),Z5211,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u109 Z2321 109),(R (R Z6309 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R u72 Z275 72),Z3617,(R (R (R Z7478 u16 16) u64 64) u80 80),(R u72 Z275 72)⟩,⟨(R u29 Z1044 29),(R Z4521 u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1828,Z5373,Z1828,Z1828⟩,⟨(R u113 Z2521 113),Z6586,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z489,Z3810,(R Z7665 u88 88),Z489⟩,⟨(R u29 Z1267 29),Z4930,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1973,Z5554,Z1973,Z1973⟩,⟨(R Z2731 u125 125),(R Z6841 u44 44),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z606,Z4126,Z7803,Z606⟩,⟨(R u60 Z1432 60),Z5068,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2178,Z5994,Z2178,Z2178⟩,⟨(R u127 Z3038 127),(R Z7108 u88 88),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3460,(R (R (R (R Z7427 u16 16) u44 44) u80 80) u88 88),(R u65 Z125 65)⟩,⟨Z980,Z4330,Z980,Z980⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5248,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u45 Z2393 45),Z6358,(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨Z300,Z3671,(R (R Z7511 u64 64) u88 88),Z300⟩,⟨Z1114,(R Z4560 u103 103),Z1114,Z1114⟩,⟨Z1854,Z5426,Z1854,Z1854⟩,⟨(R u113 Z2553 113),Z6678,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z518,Z3863,Z7703,Z518⟩,⟨(R u90 Z1348 90),Z4956,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2030,(R Z5672 u103 103),Z2030,Z2030⟩,⟨(R (R Z2808 u56 56) u63 63),Z6869,(R (R Z2808 u56 56) u63 63),(R (R Z2808 u56 56) u63 63)⟩⟩,⟨⟨Z671,(R Z4158 u103 103),Z671,Z671⟩,⟨(R u29 Z1474 29),Z5096,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R Z2211 u44 44),Z6066,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R Z7200 u16 16) u80 80),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 Z3244 127),(R Z7271 u64 64),(R u1 Z4 1)⟩,⟨Z714,Z4164,Z714,Z714⟩,⟨(R u93 Z1485 93),Z5106,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2217,Z6086,Z2217,Z2217⟩⟩,⟨⟨(R u65 Z130 65),Z3467,(R (R (R Z7432 u16 16) u80 80) u88 88),(R u65 Z130 65)⟩,⟨Z986,(R Z4338 u103 103),Z986,Z986⟩,⟨Z1723,Z5253,Z1723,Z1723⟩,⟨(R u109 Z2412 109),Z6378,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z319,Z3682,(R Z7530 u64 64),Z319⟩,⟨Z1128,(R Z4590 u103 103),Z1128,Z1128⟩,⟨Z1859,Z5448,Z1859,Z1859⟩,⟨(R u113 Z2558 113),Z6726,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z524,Z3874,(R Z7713 u44 44),Z524⟩,⟨(R u90 Z1354 90),Z4961,(R u90 Z1354 90),(R u90 Z1354 90)⟩,⟨(R (R Z2053 u8 8) u56 56),Z5687,(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨(R u127 (R u120 Z2818 120) 127),(R Z6882 u64 64),(R u127 (R u120 Z2818 120) 127),(R u127 (R u120 Z2818 120) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3321,Z7310,(R u65 Z28 65)⟩,⟨(R Z773 u80 80),Z4210,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5143,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨Z2241,(R Z6166 u64 64),Z2241,Z2241⟩⟩,⟨⟨(R u72 Z180 72),Z3528,(R (R Z7449 u16 16) u80 80),(R u72 Z180 72)⟩,⟨Z1004,Z4386,Z1004,Z1004⟩,⟨Z1760,(R Z5286 u103 103),Z1760,Z1760⟩,⟨Z2478,Z6442,Z2478,Z2478⟩⟩,⟨⟨(R u72 Z392 72),Z3719,Z7582,(R u72 Z392 72)⟩,⟨Z1158,(R Z4628 u103 103),Z1158,Z1158⟩,⟨(R u109 Z1906 109),Z5476,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2605 113),(R (R Z6787 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z550,Z4055,(R Z7748 u44 44),Z550⟩,⟨Z1388,Z5003,Z1388,Z1388⟩,⟨(R u45 Z2095 45),Z5733,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u120 (R Z2889 u88 88) 120),(R Z7009 u44 44),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3359,(R Z7387 u64 64),(R u1 Z45 1)⟩,⟨(R Z907 u26 26),Z4235,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R u93 Z1582 93),Z5194,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2294 u124 124),(R Z6246 u88 88),(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨Z244,Z3574,(R (R Z7465 u16 16) u80 80),Z244⟩,⟨Z1029,Z4487,Z1029,Z1029⟩,⟨(R Z1812 u103 103),Z5335,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2509 113),Z6538,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z455,Z3763,(R Z7637 u88 88),Z455⟩,⟨(R Z1197 u88 88),(R Z4913 u103 103),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1956,(R Z5534 u103 103),Z1956,Z1956⟩,⟨Z2670,(R Z6818 u88 88),Z2670,Z2670⟩⟩,⟨⟨Z573,(R Z4092 u103 103),(R Z7777 u44 44),Z573⟩,⟨Z1411,Z5042,Z1411,Z1411⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z5823 u103 103),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R u62 (R u60 Z2957 60) 62),Z7082,(R u62 (R u60 Z2957 60) 62),(R u62 (R u60 Z2957 60) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3424,(R (R Z7413 u16 16) u80 80),(R u1 Z92 1)⟩,⟨Z954,Z4295,Z954,Z954⟩,⟨(R (R Z1653 u80 80) u88 88),Z5216,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u109 Z2356 109),(R (R (R Z6321 u16 16) u44 44) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u72 Z284 72),Z3633,(R (R (R Z7485 u16 16) u64 64) u80 80),(R u72 Z284 72)⟩,⟨(R u93 Z1077 93),Z4528,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1839 u44 44),Z5385,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u49 Z2526 49),Z6606,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u90 Z497 90),Z3818,(R Z7673 u88 88),(R u90 Z497 90)⟩,⟨(R u93 Z1292 93),Z4940,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1982,Z5572,Z1982,Z1982⟩,⟨(R u62 Z2752 62),(R Z6849 u44 44),(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨(R Z614 u80 80),Z4136,(R Z7816 u64 64),(R Z614 u80 80)⟩,⟨Z1444,Z5079,Z1444,Z1444⟩,⟨Z2184,Z6022,Z2184,Z2184⟩,⟨Z3045,(R Z7136 u64 64),Z3045,Z3045⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u127 (R Z3259 u125 125) 127),(R (R Z7293 u16 16) u80 80),(R u1 Z11 1)⟩,⟨(R Z721 u80 80),Z4170,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1490 93),Z5110,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2224,Z6106,Z2224,Z2224⟩⟩,⟨⟨(R Z162 u8 8),Z3493,(R (R Z7436 u16 16) u80 80),(R Z162 u8 8)⟩,⟨Z992,Z4344,Z992,Z992⟩,⟨Z1735,Z5261,Z1735,Z1735⟩,⟨Z2435,Z6394,Z2435,Z2435⟩⟩,⟨⟨(R Z323 u8 8),Z3689,(R Z7538 u64 64),(R Z323 u8 8)⟩,⟨(R Z1142 u88 88),Z4595,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1863,(R Z5456 u103 103),Z1863,Z1863⟩,⟨(R u49 Z2577 49),Z6743,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z530,Z3878,(R Z7734 u44 44),Z530⟩,⟨(R u90 Z1358 90),Z4970,(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨(R u120 Z2068 120),(R Z5709 u103 103),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u127 Z2831 127),(R (R Z6932 u16 16) u80 80),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3327,Z7316,(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4216,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 (R u90 Z1531 90) 93),Z5151,(R u93 (R u90 Z1531 90) 93),(R u93 (R u90 Z1531 90) 93)⟩,⟨Z2273,Z6182,Z2273,Z2273⟩⟩,⟨⟨(R u72 Z186 72),Z3540,(R (R Z7453 u16 16) u80 80),(R u72 Z186 72)⟩,⟨Z1008,Z4396,Z1008,Z1008⟩,⟨Z1765,Z5298,Z1765,Z1765⟩,⟨(R Z2485 u80 80),(R Z6462 u88 88),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),Z3733,(R Z7598 u44 44),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨Z1169,Z4655,Z1169,Z1169⟩,⟨Z1930,Z5488,Z1930,Z1930⟩,⟨(R u113 Z2615 113),(R Z6794 u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z556,Z4064,Z7756,Z556⟩,⟨Z1395,Z5007,Z1395,Z1395⟩,⟨(R u109 Z2115 109),(R Z5762 u103 103),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2893,(R Z7026 u64 64),Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3378,(R (R Z7401 u16 16) u80 80),(R u65 Z65 65)⟩,⟨(R u90 Z923 90),Z4258,(R u90 Z923 90),(R u90 Z923 90)⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5199,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R (R (R u45 Z2312 45) u46 46) u61 61),Z6270,(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R (R u45 Z2312 45) u46 46) u61 61)⟩⟩,⟨⟨Z264,Z3591,(R (R (R Z7469 u16 16) u44 44) u80 80),Z264⟩,⟨(R Z1036 u88 88),Z4496,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R Z1817 u103 103),(R Z5355 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2513 113),Z6554,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z470,Z3771,(R (R Z7651 u64 64) u88 88),Z470⟩,⟨Z1203,Z4921,Z1203,Z1203⟩,⟨Z1963,Z5542,Z1963,Z1963⟩,⟨(R u49 Z2688 49),(R (R Z6828 u64 64) u88 88),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4098,Z7784,(R (R Z591 u16 16) u44 44)⟩,⟨Z1419,Z5061,Z1419,Z1419⟩,⟨Z2170,Z5966,Z2170,Z2170⟩,⟨(R (R Z2993 u124 124) u126 126),Z7086,(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3439,(R (R Z7419 u16 16) u80 80),(R u1 Z102 1)⟩,⟨Z960,Z4316,Z960,Z960⟩,⟨(R (R Z1657 u80 80) u88 88),Z5225,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u109 Z2362 109),(R (R Z6334 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R u72 Z288 72),Z3641,(R Z7489 u88 88),(R u72 Z288 72)⟩,⟨Z1091,Z4532,Z1091,Z1091⟩,⟨Z1847,Z5419,Z1847,Z1847⟩,⟨(R u49 Z2530 49),(R Z6630 u44 44),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u90 Z501 90),Z3824,(R Z7690 u44 44),(R u90 Z501 90)⟩,⟨(R u90 Z1337 90),(R Z4944 u103 103),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z1987,Z5656,Z1987,Z1987⟩,⟨(R u120 Z2764 120),(R Z6856 u44 44),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z618,Z4146,(R Z7821 u44 44),Z618⟩,⟨(R u90 Z1451 90),Z5088,(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨Z2188,Z6038,Z2188,Z2188⟩,⟨(R u60 Z3061 60),(R (R Z7188 u16 16) u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u127 (R u120 Z3298 120) 127),(R (R Z7298 u16 16) u80 80),(R u65 Z20 65)⟩,⟨Z742,Z4192,Z742,Z742⟩,⟨(R u93 Z1496 93),(R Z5130 u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2231,(R Z6122 u88 88),Z2231,Z2231⟩⟩,⟨⟨(R Z166 u8 8),Z3500,(R (R Z7440 u16 16) u80 80),(R Z166 u8 8)⟩,⟨Z996,Z4352,Z996,Z996⟩,⟨Z1751,(R Z5269 u103 103),Z1751,Z1751⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),Z6410,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩⟩,⟨⟨(R u72 Z331 72),Z3706,Z7552,(R u72 Z331 72)⟩,⟨Z1146,Z4601,Z1146,Z1146⟩,⟨Z1867,Z5464,Z1867,Z1867⟩,⟨(R u49 Z2587 49),(R (R Z6779 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z541,Z3907,Z7739,Z541⟩,⟨Z1368,Z4974,Z1368,Z1368⟩,⟨(R u120 (R u72 Z2072 72) 120),(R Z5717 u103 103),(R u120 (R u72 Z2072 72) 120),(R u120 (R u72 Z2072 72) 120)⟩,⟨(R u120 Z2871 120),(R (R Z6937 u16 16) u80 80),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3335,(R Z7346 u44 44),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4220,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1554 29),Z5159,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2281,Z6202,Z2281,Z2281⟩⟩,⟨⟨(R u1 Z201 1),Z3547,(R (R Z7457 u16 16) u80 80),(R u1 Z201 1)⟩,⟨Z1014,Z4404,Z1014,Z1014⟩,⟨Z1783,Z5317,Z1783,Z1783⟩,⟨(R u49 Z2491 49),(R Z6478 u88 88),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3739,(R Z7613 u44 44),(R u1 Z414 1)⟩,⟨Z1186,Z4904,Z1186,Z1186⟩,⟨Z1937,Z5522,Z1937,Z1937⟩,⟨Z2628,Z6807,Z2628,Z2628⟩⟩,⟨⟨Z560,Z4074,(R Z7768 u64 64),Z560⟩,⟨Z1402,(R Z5021 u103 103),Z1402,Z1402⟩,⟨Z2133,(R Z5789 u103 103),Z2133,Z2133⟩,⟨(R u113 Z2927 113),(R (R Z7069 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3385,(R (R Z7405 u16 16) u80 80),(R u65 Z69 65)⟩,⟨(R u90 Z927 90),Z4276,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1606,Z5203,Z1606,Z1606⟩,⟨(R u109 Z2317 109),(R (R Z6298 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R Z269 u8 8),Z3614,(R (R Z7474 u16 16) u80 80),(R Z269 u8 8)⟩,⟨(R Z1040 u88 88),Z4518,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1822,Z5364,Z1822,Z1822⟩,⟨(R u113 Z2517 113),(R Z6574 u44 44),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z483 u26 26),Z3794,(R (R Z7660 u44 44) u88 88),(R Z483 u26 26)⟩,⟨(R (R Z1225 u8 8) u56 56),Z4926,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z1969,(R Z5551 u103 103),Z1969,Z1969⟩,⟨(R u113 Z2719 113),(R Z6838 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z600,Z4122,(R Z7799 u44 44),Z600⟩,⟨(R u60 Z1423 60),(R Z5065 u103 103),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2175,(R Z5982 u88 88),Z2175,Z2175⟩,⟨(R u60 Z3008 60),Z7093,(R u60 Z3008 60),(R u60 Z3008 60)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3455,(R (R (R Z7424 u16 16) u80 80) u88 88),(R u65 Z116 65)⟩,⟨Z969,Z4326,Z969,Z969⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5229,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2383 45),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z292,Z3649,(R Z7500 u64 64),Z292⟩,⟨Z1107,Z4554,Z1107,Z1107⟩,⟨Z1851,(R Z5423 u103 103),Z1851,Z1851⟩,⟨(R u113 Z2550 113),Z6666,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u90 Z505 90),Z3859,Z7697,(R u90 Z505 90)⟩,⟨(R u90 Z1345 90),Z4952,(R u90 Z1345 90),(R u90 Z1345 90)⟩,⟨Z1999,Z5665,Z1999,Z1999⟩,⟨(R Z2785 u126 126),(R Z6863 u44 44),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4152,(R Z7836 u64 64),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1469 29),Z5093,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2205,(R Z6054 u88 88),Z2205,Z2205⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R Z7193 u16 16) u80 80),(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3317,(R (R Z7305 u16 16) u80 80),(R u65 Z24 65)⟩,⟨(R Z748 u16 16),Z4196,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1503 29),Z5139,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2237,(R Z6142 u44 44),Z2237,Z2237⟩⟩,⟨⟨(R u72 Z174 72),Z3506,(R (R Z7445 u16 16) u80 80),(R u72 Z174 72)⟩,⟨Z1000,Z4379,Z1000,Z1000⟩,⟨Z1756,Z5278,Z1756,Z1756⟩,⟨Z2469,Z6426,Z2469,Z2469⟩⟩,⟨⟨(R Z352 u103 103),Z3712,(R (R Z7571 u44 44) u88 88),(R Z352 u103 103)⟩,⟨Z1152,(R Z4623 u103 103),Z1152,Z1152⟩,⟨(R u45 Z1873 45),Z5468,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u49 Z2591 49),(R (R Z6783 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z545,Z4050,Z7743,Z545⟩,⟨Z1382,(R Z4994 u103 103),Z1382,Z1382⟩,⟨(R u120 (R u72 Z2076 72) 120),(R Z5725 u103 103),(R u120 (R u72 Z2076 72) 120),(R u120 (R u72 Z2076 72) 120)⟩,⟨(R u120 Z2878 120),Z6950,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3352,(R Z7377 u44 44),(R u1 Z41 1)⟩,⟨Z883,Z4227,Z883,Z883⟩,⟨(R u29 Z1565 29),(R Z5167 u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2290,Z6218,Z2290,Z2290⟩⟩,⟨⟨(R u65 Z227 65),Z3559,(R (R (R Z7461 u16 16) u44 44) u80 80),(R u65 Z227 65)⟩,⟨Z1019,Z4480,Z1019,Z1019⟩,⟨Z1789,Z5329,Z1789,Z1789⟩,⟨(R u49 Z2505 49),Z6510,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3759,(R Z7622 u64 64),(R u65 Z434 65)⟩,⟨Z1192,Z4909,Z1192,Z1192⟩,⟨(R Z1948 u46 46),Z5526,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u120 Z2661 120),(R Z6811 u44 44),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z564,Z4084,Z7773,Z564⟩,⟨Z1407,(R Z5029 u103 103),Z1407,Z1407⟩,⟨Z2146,Z5797,Z2146,Z2146⟩,⟨Z2946,(R (R Z7073 u16 16) u80 80),Z2946,Z2946⟩⟩⟩,⟨⟨⟨Z88,Z3417,(R (R Z7409 u16 16) u80 80),Z88⟩,⟨Z941,(R Z4284 u103 103),Z941,Z941⟩,⟨(R (R Z1629 u16 16) u64 64),Z5212,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u109 Z2322 109),(R (R Z6310 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u72 Z276 72),Z3618,(R (R Z7480 u16 16) u80 80),(R u72 Z276 72)⟩,⟨(R u29 Z1056 29),(R Z4522 u103 103),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1830,(R Z5374 u103 103),Z1830,Z1830⟩,⟨Z2522,Z6590,Z2522,Z2522⟩⟩,⟨⟨(R u90 Z491 90),Z3811,(R (R Z7666 u64 64) u88 88),(R u90 Z491 90)⟩,⟨(R Z1278 u26 26),Z4931,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z1974,(R Z5559 u103 103),Z1974,Z1974⟩,⟨Z2734,Z6842,Z2734,Z2734⟩⟩,⟨⟨Z607,Z4130,Z7805,Z607⟩,⟨(R u60 Z1433 60),Z5073,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2179,Z5998,Z2179,Z2179⟩,⟨Z3041,(R (R Z7111 u44 44) u88 88),Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3462,(R (R (R Z7428 u16 16) u80 80) u88 88),(R u65 Z126 65)⟩,⟨Z982,Z4332,Z982,Z982⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5249,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u45 Z2395 45),Z6362,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z314,Z3672,Z7513,Z314⟩,⟨Z1117,Z4564,Z1117,Z1117⟩,⟨Z1855,Z5443,Z1855,Z1855⟩,⟨(R u113 Z2554 113),Z6682,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z519,Z3864,(R Z7705 u44 44),Z519⟩,⟨(R u90 Z1349 90),Z4957,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2031,Z5674,Z2031,Z2031⟩,⟨(R Z2810 u56 56),(R Z6873 u64 64),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z688,(R Z4159 u103 103),Z688,Z688⟩,⟨(R u29 Z1475 29),Z5097,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R Z2212 u44 44),Z6070,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),Z7206,(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 Z3246 127),(R Z7273 u44 44),(R u1 Z5 1)⟩,⟨(R Z718 u80 80),Z4166,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1486 93),(R Z5107 u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2218,Z6090,Z2218,Z2218⟩⟩,⟨⟨Z141,Z3488,(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),Z141⟩,⟨Z988,(R Z4340 u103 103),Z988,Z988⟩,⟨Z1725,Z5258,Z1725,Z1725⟩,⟨(R u127 (R u109 Z2420 109) 127),Z6382,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨Z320,Z3683,(R Z7532 u44 44),Z320⟩,⟨Z1131,(R Z4591 u103 103),Z1131,Z1131⟩,⟨Z1860,Z5449,Z1860,Z1860⟩,⟨Z2574,Z6734,Z2574,Z2574⟩⟩,⟨⟨Z525,Z3875,(R (R Z7717 u44 44) u64 64),Z525⟩,⟨(R u90 Z1355 90),Z4967,(R u90 Z1355 90),(R u90 Z1355 90)⟩,⟨(R (R Z2054 u8 8) u56 56),Z5688,(R (R Z2054 u8 8) u56 56),(R (R Z2054 u8 8) u56 56)⟩,⟨(R u120 Z2820 120),(R Z6883 u64 64),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3323,Z7311,(R u65 Z29 65)⟩,⟨(R Z774 u80 80),Z4211,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 (R u90 Z1527 90) 93),Z5148,(R u93 (R u90 Z1527 90) 93),(R u93 (R u90 Z1527 90) 93)⟩,⟨Z2269,Z6170,Z2269,Z2269⟩⟩,⟨⟨Z181,Z3531,(R (R Z7450 u16 16) u80 80),Z181⟩,⟨Z1005,Z4388,Z1005,Z1005⟩,⟨Z1761,(R Z5287 u103 103),Z1761,Z1761⟩,⟨Z2482,(R Z6450 u88 88),Z2482,Z2482⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z3721,(R Z7587 u64 64),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨Z1160,(R Z4631 u103 103),Z1160,Z1160⟩,⟨(R u109 Z1917 109),(R Z5481 u103 103),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2612 113),(R (R Z6788 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z551,Z4058,(R Z7749 u44 44),Z551⟩,⟨Z1389,(R Z5004 u103 103),Z1389,Z1389⟩,⟨(R u45 Z2096 45),Z5738,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u120 (R Z2890 u88 88) 120),(R Z7015 u64 64),(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3372,(R (R Z7398 u16 16) u80 80),(R u65 Z62 65)⟩,⟨(R Z908 u26 26),Z4236,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5196,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u45 Z2302 45),Z6254,(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z247,Z3575,(R (R Z7466 u16 16) u80 80),Z247⟩,⟨Z1030,Z4488,Z1030,Z1030⟩,⟨(R Z1813 u103 103),Z5352,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2510 113),(R Z6542 u44 44),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z459,Z3764,(R Z7639 u88 88),Z459⟩,⟨(R Z1198 u88 88),Z4914,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1957,Z5535,Z1957,Z1957⟩,⟨(R u120 Z2673 120),(R Z6821 u88 88),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z579,Z4095,(R Z7778 u44 44),Z579⟩,⟨Z1412,Z5057,Z1412,Z1412⟩,⟨(R (R Z2162 u44 44) u46 46),Z5838,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R u62 (R u60 Z2958 60) 62),(R Z7083 u88 88),(R u62 (R u60 Z2958 60) 62),(R u62 (R u60 Z2958 60) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3427,(R (R Z7414 u16 16) u80 80),(R u1 Z99 1)⟩,⟨Z957,Z4296,Z957,Z957⟩,⟨(R Z1654 u88 88),Z5217,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u109 Z2357 109),(R (R (R Z6322 u16 16) u44 44) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u72 Z285 72),Z3635,(R (R Z7486 u16 16) u80 80),(R u72 Z285 72)⟩,⟨(R u93 Z1082 93),Z4529,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1840 u44 44),(R Z5391 u103 103),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u49 Z2527 49),Z6610,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z498,Z3820,(R (R Z7677 u64 64) u88 88),Z498⟩,⟨(R u93 Z1293 93),Z4941,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1983,Z5653,Z1983,Z1983⟩,⟨(R u62 Z2754 62),Z6850,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z615,Z4142,(R Z7817 u64 64),Z615⟩,⟨Z1445,(R Z5080 u103 103),Z1445,Z1445⟩,⟨Z2185,(R Z6026 u64 64),Z2185,Z2185⟩,⟨(R Z3049 u124 124),(R Z7152 u44 44),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u127 (R Z3260 u125 125) 127),(R (R Z7294 u16 16) u80 80),(R u1 Z12 1)⟩,⟨Z722,Z4171,Z722,Z722⟩,⟨(R u93 Z1491 93),Z5127,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2225,(R (R Z6110 u16 16) u80 80),Z2225,Z2225⟩⟩,⟨⟨(R Z163 u8 8),Z3495,(R (R (R Z7437 u16 16) u44 44) u80 80),(R Z163 u8 8)⟩,⟨Z993,Z4347,Z993,Z993⟩,⟨Z1736,Z5262,Z1736,Z1736⟩,⟨(R (R (R Z2456 u44 44) u46 46) u64 64),(R Z6398 u64 64),(R (R (R Z2456 u44 44) u46 46) u64 64),(R (R (R Z2456 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R Z325 u8 8),Z3690,(R Z7546 u44 44),(R Z325 u8 8)⟩,⟨(R Z1143 u88 88),Z4596,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1864,Z5457,Z1864,Z1864⟩,⟨(R u49 Z2578 49),Z6766,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z531,Z3879,Z7735,Z531⟩,⟨(R u90 Z1359 90),(R Z4971 u103 103),(R u90 Z1359 90),(R u90 Z1359 90)⟩,⟨(R u72 Z2069 72),Z5710,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R u120 Z2867 120),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3328,Z7323,(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4217,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 (R u90 Z1532 90) 93),Z5152,(R u93 (R u90 Z1532 90) 93),(R u93 (R u90 Z1532 90) 93)⟩,⟨Z2275,(R Z6186 u88 88),Z2275,Z2275⟩⟩,⟨⟨Z187,Z3542,(R (R (R Z7454 u16 16) u44 44) u80 80),Z187⟩,⟨Z1009,Z4398,Z1009,Z1009⟩,⟨Z1770,Z5313,Z1770,Z1770⟩,⟨(R Z2486 u80 80),(R (R Z6466 u44 44) u88 88),(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),Z3735,Z7607,(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨Z1170,Z4656,Z1170,Z1170⟩,⟨Z1931,Z5489,Z1931,Z1931⟩,⟨(R u113 Z2616 113),(R Z6799 u44 44),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z557,Z4065,(R Z7758 u64 64),Z557⟩,⟨Z1396,Z5012,Z1396,Z1396⟩,⟨(R u109 Z2116 109),(R Z5763 u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u49 Z2895 49),(R (R Z7053 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3380,(R (R Z7402 u16 16) u80 80),(R u65 Z66 65)⟩,⟨(R u90 Z924 90),Z4260,(R u90 Z924 90),(R u90 Z924 90)⟩,⟨(R u93 Z1593 93),(R Z5200 u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2313 109),Z6278,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z265,Z3595,(R (R (R Z7471 u16 16) u44 44) u80 80),Z265⟩,⟨(R Z1037 u88 88),Z4514,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1818,Z5356,Z1818,Z1818⟩,⟨(R u113 Z2514 113),Z6558,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z472,Z3773,(R Z7652 u88 88),Z472⟩,⟨Z1206,Z4922,Z1206,Z1206⟩,⟨Z1966,(R Z5543 u103 103),Z1966,Z1966⟩,⟨(R u113 Z2708 113),Z6831,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z593,Z4099,(R Z7786 u64 64),Z593⟩,⟨(R u60 Z1420 60),Z5062,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2171,(R (R Z5970 u16 16) u80 80),Z2171,Z2171⟩,⟨Z2999,Z7089,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3451,(R (R Z7421 u16 16) u80 80),(R u1 Z103 1)⟩,⟨Z962,Z4321,Z962,Z962⟩,⟨(R (R Z1658 u80 80) u88 88),Z5226,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u109 Z2364 109),(R (R Z6338 u16 16) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R u72 Z289 72),Z3642,Z7492,(R u72 Z289 72)⟩,⟨Z1095,Z4534,Z1095,Z1095⟩,⟨Z1848,Z5420,Z1848,Z1848⟩,⟨(R u49 Z2531 49),(R Z6638 u44 44),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u90 Z502 90),Z3825,Z7691,(R u90 Z502 90)⟩,⟨(R u90 Z1341 90),Z4945,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z1990,Z5657,Z1990,Z1990⟩,⟨(R u120 Z2772 120),Z6857,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4147,(R (R Z7822 u44 44) u64 64),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u90 Z1453 90),Z5090,(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨Z2189,(R (R Z6042 u16 16) u80 80),Z2189,Z2189⟩,⟨(R u60 Z3067 60),(R (R (R Z7190 u16 16) u80 80) u88 88),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 (R u120 Z3299 120) 127),(R (R Z7299 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R Z745 u16 16),Z4193,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5131,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2232,Z6130,Z2232,Z2232⟩⟩,⟨⟨(R Z167 u8 8),Z3501,(R (R Z7442 u16 16) u80 80),(R Z167 u8 8)⟩,⟨Z997,Z4374,Z997,Z997⟩,⟨Z1752,Z5271,Z1752,Z1752⟩,⟨(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),Z6414,(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u72 Z332 72),Z3707,(R Z7556 u64 64),(R u72 Z332 72)⟩,⟨(R Z1147 u88 88),Z4602,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1869,(R Z5465 u103 103),Z1869,Z1869⟩,⟨(R u49 Z2588 49),(R (R Z6780 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z542,Z3934,(R Z7740 u64 64),Z542⟩,⟨Z1370,Z4991,Z1370,Z1370⟩,⟨(R u120 Z2073 120),Z5718,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u120 Z2872 120),(R (R Z6940 u16 16) u80 80),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3337,(R Z7361 u64 64),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4223 u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1555 29),Z5160,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2283,(R Z6206 u44 44),Z2283,Z2283⟩⟩,⟨⟨(R u1 Z207 1),Z3550,(R (R Z7458 u16 16) u80 80),(R u1 Z207 1)⟩,⟨Z1015,Z4469,Z1015,Z1015⟩,⟨Z1785,Z5318,Z1785,Z1785⟩,⟨(R u49 Z2494 49),(R Z6486 u88 88),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u1 Z415 1),Z3741,(R Z7615 u44 44),(R u1 Z415 1)⟩,⟨Z1187,Z4905,Z1187,Z1187⟩,⟨Z1940,Z5523,Z1940,Z1940⟩,⟨(R u60 Z2648 60),Z6808,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z561,Z4075,(R Z7769 u44 44),Z561⟩,⟨Z1403,Z5022,Z1403,Z1403⟩,⟨Z2136,(R Z5790 u103 103),Z2136,Z2136⟩,⟨(R u113 Z2933 113),(R (R (R Z7070 u16 16) u80 80) u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3390,(R (R Z7406 u16 16) u80 80),(R u65 Z70 65)⟩,⟨(R u90 Z929 90),Z4278,(R u90 Z929 90),(R u90 Z929 90)⟩,⟨Z1611,Z5208,Z1611,Z1611⟩,⟨(R u109 Z2318 109),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R Z270 u8 8),Z3615,(R (R Z7475 u16 16) u80 80),(R Z270 u8 8)⟩,⟨(R Z1041 u88 88),Z4519,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1824,(R Z5365 u103 103),Z1824,Z1824⟩,⟨(R u113 Z2518 113),Z6578,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z486,Z3799,(R Z7661 u88 88),Z486⟩,⟨Z1254,Z4928,Z1254,Z1254⟩,⟨Z1971,Z5552,Z1971,Z1971⟩,⟨(R u113 Z2720 113),Z6839,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z601,Z4123,(R Z7800 u44 44),Z601⟩,⟨Z1430,Z5066,Z1430,Z1430⟩,⟨Z2176,Z5986,Z2176,Z2176⟩,⟨(R u60 Z3009 60),(R Z7095 u88 88),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3456,(R (R (R Z7425 u16 16) u80 80) u88 88),(R u65 Z117 65)⟩,⟨Z970,Z4327,Z970,Z970⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5230,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2384 45),Z6350,(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨Z293,Z3651,(R (R Z7505 u44 44) u88 88),Z293⟩,⟨Z1108,Z4556,Z1108,Z1108⟩,⟨Z1852,Z5424,Z1852,Z1852⟩,⟨(R u113 Z2551 113),(R Z6670 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z507,Z3860,(R Z7698 u44 44),Z507⟩,⟨(R u90 Z1346 90),Z4954,(R u90 Z1346 90),(R u90 Z1346 90)⟩,⟨Z2001,Z5666,Z2001,Z2001⟩,⟨Z2787,(R Z6864 u44 44),Z2787,Z2787⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4155,(R Z7842 u64 64),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1471 29),(R Z5094 u103 103),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2209,Z6058,Z2209,Z2209⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R (R Z7195 u16 16) u44 44) u80 80),(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3318,(R (R (R Z7306 u16 16) u64 64) u80 80),(R u65 Z25 65)⟩,⟨Z750,Z4198,Z750,Z750⟩,⟨(R u62 (R u29 Z1504 29) 62),(R Z5140 u103 103),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨Z2238,Z6146,Z2238,Z2238⟩⟩,⟨⟨Z175,Z3508,(R (R (R Z7446 u16 16) u44 44) u80 80),Z175⟩,⟨Z1001,Z4380,Z1001,Z1001⟩,⟨Z1757,Z5279,Z1757,Z1757⟩,⟨Z2472,Z6430,Z2472,Z2472⟩⟩,⟨⟨(R u72 Z380 72),Z3715,(R Z7572 u88 88),(R u72 Z380 72)⟩,⟨Z1153,(R Z4624 u103 103),Z1153,Z1153⟩,⟨(R u45 Z1885 45),(R Z5473 u103 103),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u113 Z2602 113),(R (R Z6784 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z546,Z4051,Z7745,Z546⟩,⟨Z1383,Z4995,Z1383,Z1383⟩,⟨Z2083,(R Z5726 u103 103),Z2083,Z2083⟩,⟨(R u120 Z2880 120),(R Z6952 u44 44),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3353,(R Z7378 u44 44),(R u1 Z42 1)⟩,⟨Z896,Z4228,Z896,Z896⟩,⟨(R u29 Z1567 29),Z5173,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R Z2291 u124 124),(R (R Z6234 u16 16) u80 80),(R Z2291 u124 124),(R Z2291 u124 124)⟩⟩,⟨⟨(R u65 Z232 65),Z3560,(R (R Z7462 u16 16) u80 80),(R u65 Z232 65)⟩,⟨Z1023,(R Z4483 u103 103),Z1023,Z1023⟩,⟨Z1791,Z5330,Z1791,Z1791⟩,⟨(R u113 Z2506 113),Z6514,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3760,(R Z7634 u88 88),(R u65 Z441 65)⟩,⟨Z1193,Z4910,Z1193,Z1193⟩,⟨(R Z1949 u46 46),Z5527,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2664,Z6812,Z2664,Z2664⟩⟩,⟨⟨Z565,Z4086,Z7774,Z565⟩,⟨Z1408,(R Z5030 u103 103),Z1408,Z1408⟩,⟨Z2156,Z5802,Z2156,Z2156⟩,⟨(R u62 (R u60 Z2947 60) 62),(R (R Z7076 u16 16) u80 80),(R u62 (R u60 Z2947 60) 62),(R u62 (R u60 Z2947 60) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3418,(R (R (R Z7410 u16 16) u64 64) u80 80),(R u1 Z89 1)⟩,⟨Z943,Z4286,Z943,Z943⟩,⟨(R (R Z1630 u16 16) u64 64),Z5213,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u109 Z2324 109),(R (R Z6313 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u72 Z277 72),Z3619,(R (R Z7481 u16 16) u80 80),(R u72 Z277 72)⟩,⟨Z1065,(R Z4523 u103 103),Z1065,Z1065⟩,⟨Z1831,Z5375,Z1831,Z1831⟩,⟨(R u49 Z2523 49),Z6594,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z492,Z3813,(R (R Z7667 u44 44) u88 88),Z492⟩,⟨(R u93 (R u90 Z1281 90) 93),Z4932,(R u93 (R u90 Z1281 90) 93),(R u93 (R u90 Z1281 90) 93)⟩,⟨Z1975,(R Z5560 u103 103),Z1975,Z1975⟩,⟨(R u62 Z2742 62),Z6843,(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z611,Z4131,Z7806,Z611⟩,⟨(R u90 Z1440 90),Z5074,(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨Z2180,Z6006,Z2180,Z2180⟩,⟨(R u127 Z3042 127),Z7120,(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3463,(R (R (R Z7429 u16 16) u80 80) u88 88),(R u65 Z127 65)⟩,⟨Z983,Z4333,Z983,Z983⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5250 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u45 Z2397 45),Z6365,(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨Z315,Z3675,Z7522,Z315⟩,⟨Z1119,Z4568,Z1119,Z1119⟩,⟨Z1856,Z5445,Z1856,Z1856⟩,⟨(R u113 Z2555 113),(R Z6686 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z520,Z3866,Z7706,Z520⟩,⟨(R u90 Z1350 90),(R Z4958 u103 103),(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨Z2032,Z5675,Z2032,Z2032⟩,⟨(R (R Z2812 u56 56) u63 63),Z6874,(R (R Z2812 u56 56) u63 63),(R (R Z2812 u56 56) u63 63)⟩⟩,⟨⟨(R Z692 u16 16),(R Z4160 u103 103),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1477 29),Z5103,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R Z2213 u44 44),(R Z6074 u44 44),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u62 (R (R Z3183 u46 46) u61 61) 62),(R Z7256 u64 64),(R u62 (R (R Z3183 u46 46) u61 61) 62),(R u62 (R (R Z3183 u46 46) u61 61) 62)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u127 Z3255 127),Z7278,(R u1 Z6 1)⟩,⟨(R Z719 u80 80),Z4167,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1487 93),Z5108,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2220,Z6094,Z2220,Z2220⟩⟩,⟨⟨Z149,Z3489,(R (R Z7434 u16 16) u80 80),Z149⟩,⟨Z989,Z4342,Z989,Z989⟩,⟨Z1730,Z5259,Z1730,Z1730⟩,⟨(R u109 Z2421 109),Z6386,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R Z321 u8 8),Z3684,Z7533,(R Z321 u8 8)⟩,⟨Z1139,(R Z4592 u103 103),Z1139,Z1139⟩,⟨Z1861,Z5454,Z1861,Z1861⟩,⟨Z2575,Z6735,Z2575,Z2575⟩⟩,⟨⟨Z528,Z3876,Z7724,Z528⟩,⟨(R u90 Z1356 90),Z4968,(R u90 Z1356 90),(R u90 Z1356 90)⟩,⟨(R (R Z2055 u8 8) u56 56),Z5693,(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨(R u127 (R u120 Z2822 120) 127),Z6887,(R u127 (R u120 Z2822 120) 127),(R u127 (R u120 Z2822 120) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3325,(R Z7313 u44 44),(R u65 Z30 65)⟩,⟨Z776,Z4212,Z776,Z776⟩,⟨(R u93 Z1528 93),(R Z5149 u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2270,(R (R Z6173 u16 16) u80 80),Z2270,Z2270⟩⟩,⟨⟨(R u72 Z184 72),Z3533,(R (R Z7451 u16 16) u80 80),(R u72 Z184 72)⟩,⟨Z1006,(R Z4390 u103 103),Z1006,Z1006⟩,⟨Z1762,Z5292,Z1762,Z1762⟩,⟨(R Z2483 u80 80),(R Z6454 u88 88),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z3722,(R Z7590 u44 44),(R (R u72 Z401 72) u80 80)⟩,⟨Z1165,(R Z4632 u103 103),Z1165,Z1165⟩,⟨(R Z1920 u103 103),(R Z5482 u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2613 113),(R (R Z6791 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z554,Z4061,(R Z7750 u44 44),Z554⟩,⟨Z1391,Z5005,Z1391,Z1391⟩,⟨Z2107,(R Z5753 u103 103),Z2107,Z2107⟩,⟨(R u120 (R Z2891 u88 88) 120),(R Z7017 u44 44),(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3373,(R (R (R Z7399 u16 16) u80 80) u88 88),(R u65 Z63 65)⟩,⟨(R u90 Z920 90),Z4254,(R u90 Z920 90),(R u90 Z920 90)⟩,⟨(R u93 Z1590 93),Z5197,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2305 45),Z6258,(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨Z255,Z3578,(R (R (R Z7467 u16 16) u64 64) u80 80),Z255⟩,⟨Z1031,Z4493,Z1031,Z1031⟩,⟨(R Z1814 u103 103),Z5353,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2511 113),Z6546,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z460,Z3765,(R (R Z7642 u64 64) u88 88),Z460⟩,⟨(R Z1199 u88 88),Z4915,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1961,Z5536,Z1961,Z1961⟩,⟨(R Z2678 u124 124),(R (R Z6822 u44 44) u88 88),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4096,(R (R Z7781 u44 44) u64 64),(R (R Z588 u16 16) u44 44)⟩,⟨Z1413,Z5058,Z1413,Z1413⟩,⟨Z2164,Z5954,Z2164,Z2164⟩,⟨(R u90 Z2982 90),Z7084,(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3433,(R (R Z7415 u16 16) u80 80),(R u1 Z100 1)⟩,⟨Z958,Z4313,Z958,Z958⟩,⟨(R Z1655 u80 80),Z5223,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u109 Z2359 109),(R (R Z6326 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u72 Z286 72),Z3637,(R (R (R Z7487 u16 16) u64 64) u80 80),(R u72 Z286 72)⟩,⟨(R u93 Z1083 93),Z4530,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1845,(R Z5392 u103 103),Z1845,Z1845⟩,⟨(R u49 Z2528 49),Z6614,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u90 Z499 90),Z3821,Z7688,(R u90 Z499 90)⟩,⟨(R u90 Z1335 90),Z4942,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z1984,Z5654,Z1984,Z1984⟩,⟨(R Z2757 u56 56),Z6851,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R Z616 u80 80),Z4143,(R Z7818 u44 44),(R Z616 u80 80)⟩,⟨Z1447,Z5081,Z1447,Z1447⟩,⟨Z2186,Z6030,Z2186,Z2186⟩,⟨(R u60 Z3054 60),(R Z7153 u44 44),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u127 (R Z3261 u125 125) 127),(R (R (R Z7295 u16 16) u80 80) u88 88),(R u1 Z18 1)⟩,⟨Z724,Z4172,Z724,Z724⟩,⟨(R u93 Z1493 93),Z5128,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2229,Z6114,Z2229,Z2229⟩⟩,⟨⟨(R Z164 u8 8),Z3496,(R (R Z7438 u16 16) u80 80),(R Z164 u8 8)⟩,⟨Z994,Z4350,Z994,Z994⟩,⟨Z1737,Z5263,Z1737,Z1737⟩,⟨(R (R (R Z2457 u16 16) u44 44) u46 46),(R Z6402 u88 88),(R (R (R Z2457 u16 16) u44 44) u46 46),(R (R (R Z2457 u16 16) u44 44) u46 46)⟩⟩,⟨⟨(R u72 Z328 72),Z3691,(R Z7547 u44 44),(R u72 Z328 72)⟩,⟨(R Z1144 u88 88),Z4599,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1865,Z5458,Z1865,Z1865⟩,⟨(R u49 Z2579 49),Z6770,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z536,Z3881,Z7737,Z536⟩,⟨Z1360,Z4972,Z1360,Z1360⟩,⟨(R u120 Z2070 120),Z5711,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u120 Z2868 120),(R (R Z6935 u16 16) u80 80),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩⟩,⟨⟨⟨Z35,Z3331,(R Z7331 u64 64),Z35⟩,⟨(R u49 (R u1 Z849 1) 49),Z4218,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1534 93),(R Z5157 u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2277,Z6194,Z2277,Z2277⟩⟩,⟨⟨Z191,Z3545,(R (R Z7455 u16 16) u80 80),Z191⟩,⟨Z1011,Z4402,Z1011,Z1011⟩,⟨Z1772,Z5315,Z1772,Z1772⟩,⟨(R Z2487 u80 80),(R Z6470 u88 88),(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u88 88),Z3737,(R Z7611 u64 64),(R (R (R u72 Z405 72) u80 80) u88 88)⟩,⟨Z1172,Z4675,Z1172,Z1172⟩,⟨Z1934,Z5494,Z1934,Z1934⟩,⟨(R u113 Z2617 113),Z6801,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z558,Z4066,(R Z7762 u64 64),Z558⟩,⟨Z1400,(R Z5013 u103 103),Z1400,Z1400⟩,⟨(R u109 Z2121 109),Z5769,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u49 Z2901 49),Z7054,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3382,(R (R Z7403 u16 16) u80 80),(R u65 Z67 65)⟩,⟨Z925,Z4268,Z925,Z925⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5201,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u109 Z2314 109),Z6282,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z267,Z3596,(R (R (R Z7472 u16 16) u44 44) u80 80),Z267⟩,⟨(R Z1038 u88 88),Z4516,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1819,Z5357,Z1819,Z1819⟩,⟨(R u113 Z2515 113),(R Z6566 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z474,Z3774,(R (R Z7653 u44 44) u88 88),Z474⟩,⟨Z1212,Z4923,Z1212,Z1212⟩,⟨Z1967,Z5544,Z1967,Z1967⟩,⟨(R u113 Z2713 113),(R Z6832 u44 44),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z594,Z4103,(R Z7797 u44 44),Z594⟩,⟨Z1421,Z5063,Z1421,Z1421⟩,⟨Z2173,Z5974,Z2173,Z2173⟩,⟨(R u60 Z3003 60),Z7091,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3452,(R (R (R Z7422 u16 16) u64 64) u80 80),(R u1 Z104 1)⟩,⟨Z967,Z4322,Z967,Z967⟩,⟨Z1659,(R Z5227 u103 103),Z1659,Z1659⟩,⟨(R Z2381 u126 126),(R (R Z6341 u16 16) u80 80),(R Z2381 u126 126),(R Z2381 u126 126)⟩⟩,⟨⟨Z290,Z3644,(R Z7494 u44 44),Z290⟩,⟨Z1099,Z4535,Z1099,Z1099⟩,⟨Z1849,Z5421,Z1849,Z1849⟩,⟨(R u49 Z2532 49),Z6654,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z503,Z3830,Z7695,Z503⟩,⟨(R u90 Z1342 90),Z4946,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z1996,Z5658,Z1996,Z1996⟩,⟨(R u120 Z2773 120),Z6858,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4148,(R (R Z7826 u44 44) u64 64),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1464 u124 124),Z5091,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨Z2203,Z6046,Z2203,Z2203⟩,⟨(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R Z7191 u16 16) u80 80),(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u127 Z3300 127),(R (R (R Z7300 u16 16) u44 44) u80 80),(R u65 Z22 65)⟩,⟨(R Z746 u16 16),Z4194,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1500,Z5133,Z1500,Z1500⟩,⟨Z2235,Z6134,Z2235,Z2235⟩⟩,⟨⟨(R u72 Z172 72),Z3503,(R (R (R Z7443 u16 16) u64 64) u80 80),(R u72 Z172 72)⟩,⟨Z998,Z4377,Z998,Z998⟩,⟨Z1753,Z5272,Z1753,Z1753⟩,⟨Z2466,Z6418,Z2466,Z2466⟩⟩,⟨⟨(R u72 Z334 72),Z3708,(R Z7567 u88 88),(R u72 Z334 72)⟩,⟨Z1148,Z4603,Z1148,Z1148⟩,⟨Z1870,Z5466,Z1870,Z1870⟩,⟨(R u49 Z2589 49),(R (R (R Z6781 u16 16) u80 80) u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z543,Z3938,(R Z7741 u44 44),Z543⟩,⟨Z1380,Z4992,Z1380,Z1380⟩,⟨(R u72 Z2074 72),Z5719,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R u120 Z2874 120),(R (R Z6941 u16 16) u80 80),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3339,Z7372,(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4224 u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1556 29),(R Z5165 u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2286,Z6210,Z2286,Z2286⟩⟩,⟨⟨(R u65 Z221 65),Z3551,(R (R Z7459 u16 16) u80 80),(R u65 Z221 65)⟩,⟨Z1017,Z4470,Z1017,Z1017⟩,⟨Z1787,(R Z5319 u103 103),Z1787,Z1787⟩,⟨(R u49 Z2495 49),Z6494,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u1 Z420 1),Z3756,(R (R Z7617 u44 44) u64 64),(R u1 Z420 1)⟩,⟨Z1190,Z4906,Z1190,Z1190⟩,⟨Z1943,(R Z5524 u103 103),Z1943,Z1943⟩,⟨(R Z2651 u56 56),Z6809,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z562,Z4079,Z7770,Z562⟩,⟨Z1404,Z5023,Z1404,Z1404⟩,⟨Z2144,(R Z5791 u103 103),Z2144,Z2144⟩,⟨(R u113 Z2934 113),(R (R Z7071 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3412,(R (R Z7407 u16 16) u80 80),(R u65 Z71 65)⟩,⟨Z932,Z4280,Z932,Z932⟩,⟨(R Z1627 u16 16),Z5210,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u109 Z2319 109),(R (R Z6306 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R Z273 u8 8),Z3616,(R (R Z7477 u16 16) u80 80),(R Z273 u8 8)⟩,⟨Z1042,Z4520,Z1042,Z1042⟩,⟨Z1825,Z5368,Z1825,Z1825⟩,⟨(R u113 Z2519 113),Z6582,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u90 Z488 90),Z3800,(R Z7664 u88 88),(R u90 Z488 90)⟩,⟨(R u29 Z1266 29),(R Z4929 u103 103),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1972,Z5553,Z1972,Z1972⟩,⟨(R u113 Z2726 113),Z6840,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z605,Z4124,(R (R Z7802 u44 44) u64 64),Z605⟩,⟨(R u60 Z1431 60),Z5067,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2177,Z5990,Z2177,Z2177⟩,⟨(R u127 Z3037 127),(R Z7107 u88 88),(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3458,(R (R (R Z7426 u16 16) u80 80) u88 88),(R u65 Z118 65)⟩,⟨Z979,Z4328,Z979,Z979⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5247,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 Z2386 45),(R Z6354 u88 88),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z298,Z3656,(R Z7506 u88 88),Z298⟩,⟨Z1111,(R Z4558 u103 103),Z1111,Z1111⟩,⟨Z1853,Z5425,Z1853,Z1853⟩,⟨(R u113 Z2552 113),Z6674,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z512,Z3861,Z7699,Z512⟩,⟨(R u90 Z1347 90),Z4955,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2003,Z5667,Z2003,Z2003⟩,⟨Z2806,(R (R Z6868 u44 44) u64 64),Z2806,Z2806⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4156,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1473 29),Z5095,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R Z2210 u44 44),Z6062,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),(R (R Z7197 u16 16) u80 80),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3319,Z7307,(R u65 Z26 65)⟩,⟨(R Z771 u80 80),Z4208,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1508 29),Z5141,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2239,Z6150,Z2239,Z2239⟩⟩,⟨⟨(R u72 Z178 72),Z3512,(R (R Z7447 u16 16) u80 80),(R u72 Z178 72)⟩,⟨Z1002,Z4382,Z1002,Z1002⟩,⟨Z1758,Z5280,Z1758,Z1758⟩,⟨Z2473,Z6434,Z2473,Z2473⟩⟩,⟨⟨(R u72 Z383 72),Z3716,(R (R Z7577 u64 64) u88 88),(R u72 Z383 72)⟩,⟨Z1154,(R Z4626 u103 103),Z1154,Z1154⟩,⟨(R u45 Z1886 45),Z5474,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u113 Z2603 113),(R (R Z6785 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z547,Z4052,Z7746,Z547⟩,⟨Z1384,Z4997,Z1384,Z1384⟩,⟨(R u45 Z2084 45),(R Z5727 u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u120 Z2883 120),(R (R Z6975 u44 44) u88 88),(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3355,(R (R Z7382 u44 44) u64 64),(R u1 Z43 1)⟩,⟨(R Z904 u26 26),Z4231,(R Z904 u26 26),(R Z904 u26 26)⟩,⟨(R u93 Z1580 93),Z5178,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2292 u124 124),Z6238,(R Z2292 u124 124),(R Z2292 u124 124)⟩⟩,⟨⟨(R u65 Z233 65),Z3561,(R (R Z7463 u16 16) u80 80),(R u65 Z233 65)⟩,⟨Z1024,(R Z4484 u103 103),Z1024,Z1024⟩,⟨Z1800,Z5331,Z1800,Z1800⟩,⟨(R u113 Z2507 113),Z6518,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3761,(R Z7635 u88 88),(R u65 Z446 65)⟩,⟨(R Z1195 u88 88),Z4911,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z1950 u46 46),Z5532,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u120 Z2666 120),Z6813,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z567,Z4088,(R Z7775 u64 64),Z567⟩,⟨Z1409,(R Z5031 u103 103),Z1409,Z1409⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z5817 u103 103),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R u60 Z2949 60),(R (R Z7078 u16 16) u80 80),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3420,(R (R (R Z7411 u16 16) u80 80) u88 88),(R u1 Z90 1)⟩,⟨Z946,Z4293,Z946,Z946⟩,⟨(R (R Z1631 u16 16) u64 64),(R Z5214 u103 103),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u109 Z2326 109),(R (R Z6314 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z281,Z3620,(R (R (R Z7482 u16 16) u64 64) u80 80),Z281⟩,⟨(R u93 Z1070 93),(R Z4524 u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1834,Z5376,Z1834,Z1834⟩,⟨(R u49 Z2524 49),(R Z6598 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u90 Z495 90),Z3816,(R (R Z7668 u44 44) u88 88),(R u90 Z495 90)⟩,⟨(R u93 (R u90 Z1286 90) 93),Z4937,(R u93 (R u90 Z1286 90) 93),(R u93 (R u90 Z1286 90) 93)⟩,⟨Z1976,(R Z5561 u103 103),Z1976,Z1976⟩,⟨(R u62 Z2743 62),(R Z6847 u64 64),(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨(R Z612 u80 80),Z4132,(R Z7807 u64 64),(R Z612 u80 80)⟩,⟨(R u90 Z1441 90),Z5076,(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨Z2182,Z6010,Z2182,Z2182⟩,⟨(R u127 Z3043 127),(R Z7121 u44 44),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3464,(R (R (R Z7430 u16 16) u80 80) u88 88),(R u65 Z128 65)⟩,⟨Z984,Z4334,Z984,Z984⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5251,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 Z2409 109),Z6366,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z316,Z3677,(R Z7524 u44 44),Z316⟩,⟨Z1120,Z4572,Z1120,Z1120⟩,⟨Z1857,(R Z5446 u103 103),Z1857,Z1857⟩,⟨(R u113 Z2556 113),Z6690,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z521,Z3868,(R Z7711 u64 64),Z521⟩,⟨(R u90 Z1351 90),Z4959,(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨Z2035,(R Z5680 u103 103),Z2035,Z2035⟩,⟨(R u127 (R u120 Z2815 120) 127),Z6875,(R u127 (R u120 Z2815 120) 127),(R u127 (R u120 Z2815 120) 127)⟩⟩,⟨⟨(R (R Z694 u16 16) u46 46),Z4162,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5104,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R Z2214 u44 44),Z6078,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3242 127),(R Z7264 u64 64),(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41271 ok41271)
